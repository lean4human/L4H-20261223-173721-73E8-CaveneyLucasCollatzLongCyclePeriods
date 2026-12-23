import Target
import Mathlib.Order.Monotone.Basic

private theorem lucas_recur (i : ℕ) :
    caveneyLucas (i + 2) = caveneyLucas i + caveneyLucas (i + 1) := by
  unfold caveneyLucas
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem lucas_monotone_after_one :
    Monotone (fun i : ℕ => caveneyLucas (i + 1)) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := lucas_recur i
  change caveneyLucas (i + 1) ≤ caveneyLucas (i + 2)
  omega

private theorem lucas_large {i : ℕ} (hi : 31 ≤ i) : 2000000 < caveneyLucas i := by
  have h : caveneyLucas 31 ≤ caveneyLucas ((i - 1) + 1) :=
    lucas_monotone_after_one (show 30 ≤ i - 1 by omega)
  rw [show i - 1 + 1 = i by omega] at h
  exact lt_of_lt_of_le (by decide +kernel) h

private theorem greatest_with_cap {x : ℕ} (hx : x ≤ 2000000) :
    Nat.findGreatest (fun j => caveneyLucas j ≤ x) x =
      Nat.findGreatest (fun j => caveneyLucas j ≤ x) (min x 30) := by
  let P := fun j => caveneyLucas j ≤ x
  obtain ⟨lo, holds, excludes⟩ :=
    (Nat.findGreatest_eq_iff (P := P)).mp (rfl :
      Nat.findGreatest P (min x 30) = Nat.findGreatest P (min x 30))
  refine (Nat.findGreatest_eq_iff (P := P)).mpr ⟨Nat.le_trans lo (Nat.min_le_left _ _), holds, ?_⟩
  intro i hlt hix hPi
  by_cases hi : i ≤ 30
  · exact excludes hlt (le_min hix hi) hPi
  · exact (lucas_large (i := i) (by omega)).not_ge (Nat.le_trans hPi hx)

private def boundedGreedy : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => [1]
  | _ + 1, 2 => [0]
  | fuel + 1, m + 3 =>
    let x := m + 3
    let i := Nat.findGreatest (fun j => caveneyLucas j ≤ x) (min x 30)
    i :: boundedGreedy fuel (x - caveneyLucas i)

private theorem boundedGreedy_eq (fuel x : ℕ) (hx : x ≤ 2000000) :
    boundedGreedy fuel x = caveneyGreedy fuel x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    obtain _ | _ | _ | m := x
    · rfl
    · rfl
    · rfl
    · simp only [boundedGreedy, caveneyGreedy, greatest_with_cap hx]
      rw [ih _ (le_trans (Nat.sub_le _ _) hx)]

private def fastDigits (x : ℕ) : List ℕ :=
  if x ≤ 2000000 then boundedGreedy x x else caveneyDigits x

private theorem fastDigits_eq (x : ℕ) : fastDigits x = caveneyDigits x := by
  unfold fastDigits caveneyDigits
  split
  · exact boundedGreedy_eq x x (by assumption)
  · rfl

def caveneyFastStep (x : ℕ) : ℕ :=
  let digits := fastDigits x
  (if 0 ∈ digits then none
  else
    let moved := digits.map (fun j => j - 1)
    let y := (moved.map caveneyLucas).sum
    if fastDigits y = moved then some y else none).getD (2 * x)

theorem caveneyFastStep_eq : caveneyFastStep = caveneyStep := by
  funext x
  simp only [caveneyFastStep, caveneyStep, caveneyShift, fastDigits_eq]

def caveneyNoReturn (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, y => (y != x) && caveneyNoReturn x n (caveneyFastStep y)

private theorem noReturn_sound {x y n k : ℕ}
    (hk : k < n) (h : caveneyNoReturn x n y = true) :
    caveneyFastStep^[k] y ≠ x := by
  induction n generalizing y k with
  | zero => omega
  | succ n ih =>
    simp only [caveneyNoReturn, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact ih (by omega) h.2

theorem firstReturn_of_checks {x p : ℕ} (pos : 0 < p)
    (closed : caveneyFastStep^[p] x = x)
    (early : caveneyNoReturn x (p - 1) (caveneyFastStep x) = true) :
    caveneyFirstReturn x p := by
  unfold caveneyFirstReturn
  rw [← caveneyFastStep_eq]
  refine ⟨pos, closed, ?_⟩
  intro j hj hlt
  cases j with
  | zero => omega
  | succ j =>
    rw [Function.iterate_succ_apply]
    exact noReturn_sound (by omega) early
