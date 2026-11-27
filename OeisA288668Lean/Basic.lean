inductive Bit where
  | zero
  | one
deriving Repr, DecidableEq

abbrev Word := List Bit

open Bit

inductive ScanState where
  | none
  | zero
  | one
deriving Repr, DecidableEq

open ScanState

/--
A one-pass, non-overlapping scanner for the string replacement used in the
OEIS Mathematica program for A288665.  The state records the first bit of a
possible two-bit input pattern.  When the next input bit is zero, the pending
pair is `00 -> 0110` or `10 -> 000`; when it is one, the pending bit is emitted
unchanged and the new one becomes pending.
-/
def scanFrom (state : ScanState) : Word → Word × ScanState
  | [] => ([], state)
  | x :: rest =>
      match state with
      | ScanState.none => scanFrom (if x = Bit.zero then ScanState.zero else ScanState.one) rest
      | ScanState.zero =>
          match x with
          | Bit.zero =>
              let r := scanFrom ScanState.none rest
              ([Bit.zero, Bit.one, Bit.one, Bit.zero] ++ r.1, r.2)
          | Bit.one =>
              let r := scanFrom ScanState.one rest
              ([Bit.zero] ++ r.1, r.2)
      | ScanState.one =>
          match x with
          | Bit.zero =>
              let r := scanFrom ScanState.none rest
              ([Bit.zero, Bit.zero, Bit.zero] ++ r.1, r.2)
          | Bit.one =>
              let r := scanFrom ScanState.one rest
              ([Bit.one] ++ r.1, r.2)

def finishState : ScanState → Word
  | ScanState.none => []
  | ScanState.zero => [Bit.zero]
  | ScanState.one => [Bit.one]

def step (w : Word) : Word :=
  let r := scanFrom ScanState.none w
  r.1 ++ finishState r.2

def iterateStep : Nat → Word
  | 0 => [Bit.zero, Bit.zero]
  | n + 1 => step (iterateStep n)

inductive Tok where
  | A  -- 00
  | B  -- 0110
  | C  -- 01000
  | D  -- 00000110
deriving Repr, DecidableEq

open Tok

def encodeTok : Tok → Word
  | A => [Bit.zero, Bit.zero]
  | B => [Bit.zero, Bit.one, Bit.one, Bit.zero]
  | C => [Bit.zero, Bit.one, Bit.zero, Bit.zero, Bit.zero]
  | D => [Bit.zero, Bit.zero, Bit.zero, Bit.zero, Bit.zero, Bit.one, Bit.one, Bit.zero]

def encode : List Tok → Word
  | [] => []
  | t :: ts => encodeTok t ++ encode ts

def substTok : Tok → List Tok
  | A => [B]
  | B => [C]
  | C => [D]
  | D => [B, B, C]

def subst : List Tok → List Tok
  | [] => []
  | t :: ts => substTok t ++ subst ts

def tokenIter : Nat → List Tok
  | 0 => [A]
  | n + 1 => subst (tokenIter n)

theorem scanFrom_append (p : ScanState) (xs ys : Word) :
    scanFrom p (xs ++ ys) =
      let r1 := scanFrom p xs
      let r2 := scanFrom r1.2 ys
      (r1.1 ++ r2.1, r2.2) := by
  induction xs generalizing p with
  | nil =>
      simp [scanFrom]
  | cons x xs ih =>
      cases x <;> cases p <;> simp [scanFrom, ih]

theorem scan_encodeTok (t : Tok) :
    scanFrom ScanState.none (encodeTok t) = (encode (substTok t), ScanState.none) := by
  cases t <;> rfl

theorem encode_append (xs ys : List Tok) :
    encode (xs ++ ys) = encode xs ++ encode ys := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
      simp [encode, ih, List.append_assoc]

theorem subst_append (xs ys : List Tok) :
    subst (xs ++ ys) = subst xs ++ subst ys := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
      simp [subst, ih, List.append_assoc]

theorem scan_encode (ts : List Tok) :
    scanFrom ScanState.none (encode ts) = (encode (subst ts), ScanState.none) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      simp [encode, subst, scanFrom_append, scan_encodeTok, ih, encode_append]

theorem step_encode (ts : List Tok) :
    step (encode ts) = encode (subst ts) := by
  simp [step, scan_encode, finishState]

theorem iterateStep_eq_encode_tokenIter (n : Nat) :
    iterateStep n = encode (tokenIter n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [iterateStep, tokenIter, ih, step_encode]

def countTok (needle : Tok) : List Tok → Nat
  | [] => 0
  | x :: xs => (if x = needle then 1 else 0) + countTok needle xs

theorem countTok_append (needle : Tok) (xs ys : List Tok) :
    countTok needle (xs ++ ys) = countTok needle xs + countTok needle ys := by
  induction xs with
  | nil => simp [countTok]
  | cons x xs ih =>
      simp [countTok, ih, Nat.add_assoc]

theorem countA_subst (ts : List Tok) :
    countTok A (subst ts) = 0 := by
  induction ts with
  | nil => simp [subst, countTok]
  | cons t ts ih =>
      cases t <;> simp [subst, substTok, countTok, ih]

theorem countB_subst (ts : List Tok) :
    countTok B (subst ts) = countTok A ts + 2 * countTok D ts := by
  induction ts with
  | nil => simp [subst, countTok]
  | cons t ts ih =>
      cases t <;> simp [subst, substTok, countTok, ih] <;> omega

theorem countC_subst (ts : List Tok) :
    countTok C (subst ts) = countTok B ts + countTok D ts := by
  induction ts with
  | nil => simp [subst, countTok]
  | cons t ts ih =>
      cases t <;> simp [subst, substTok, countTok, ih] <;> omega

theorem countD_subst (ts : List Tok) :
    countTok D (subst ts) = countTok C ts := by
  induction ts with
  | nil => simp [subst, countTok]
  | cons t ts ih =>
      cases t <;> simp [subst, substTok, countTok, ih] <;> omega

def countsA (n : Nat) : Nat := countTok A (tokenIter n)
def countsB (n : Nat) : Nat := countTok B (tokenIter n)
def countsC (n : Nat) : Nat := countTok C (tokenIter n)
def countsD (n : Nat) : Nat := countTok D (tokenIter n)

theorem countsA_succ (n : Nat) :
    countsA (n + 1) = 0 := by
  simp [countsA, tokenIter, countA_subst]

theorem countsB_succ (n : Nat) :
    countsB (n + 1) = countsA n + 2 * countsD n := by
  simp [countsA, countsB, countsD, tokenIter, countB_subst]

theorem countsC_succ (n : Nat) :
    countsC (n + 1) = countsB n + countsD n := by
  simp [countsB, countsC, countsD, tokenIter, countC_subst]

theorem countsD_succ (n : Nat) :
    countsD (n + 1) = countsC n := by
  simp [countsC, countsD, tokenIter, countD_subst]

theorem encode_length (ts : List Tok) :
    (encode ts).length =
      2 * countTok A ts + 4 * countTok B ts + 5 * countTok C ts + 8 * countTok D ts := by
  induction ts with
  | nil => simp [encode, countTok]
  | cons t ts ih =>
      cases t <;> simp [encode, encodeTok, countTok, ih] <;> omega

theorem iterate_length (n : Nat) :
    (iterateStep n).length =
      2 * countsA n + 4 * countsB n + 5 * countsC n + 8 * countsD n := by
  rw [iterateStep_eq_encode_tokenIter]
  exact encode_length (tokenIter n)

/-- The OEIS A288668 length conjecture, in subtraction-free forward form:
the length sequence of the iterates of `00 -> 0110`, `10 -> 000` starting
from `00` obeys `L(n+3) = L(n+1) + 2*L(n)`. -/
theorem oeis_A288668_conjecture_additive (n : Nat) :
    (iterateStep (n + 3)).length =
      (iterateStep (n + 1)).length + 2 * (iterateStep n).length := by
  simp only [iterate_length, countsA_succ, countsB_succ, countsC_succ, countsD_succ]
  omega

theorem initial_length_zero : (iterateStep 0).length = 2 := rfl
theorem initial_length_one : (iterateStep 1).length = 4 := rfl
theorem initial_length_two : (iterateStep 2).length = 5 := rfl

/-- The complete conjectured characterization: the length sequence has the
three initial values of A288668 and thereafter obeys its conjectured recurrence. -/
theorem oeis_A288668_length_characterization :
    (iterateStep 0).length = 2 ∧
    (iterateStep 1).length = 4 ∧
    (iterateStep 2).length = 5 ∧
    ∀ n : Nat,
      (iterateStep (n + 3)).length =
        (iterateStep (n + 1)).length + 2 * (iterateStep n).length :=
  ⟨rfl, rfl, rfl, oeis_A288668_conjecture_additive⟩
