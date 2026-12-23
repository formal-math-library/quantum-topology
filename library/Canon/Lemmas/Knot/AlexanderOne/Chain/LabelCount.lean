/-
The counts of the branches of two walks, sheet by sheet.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Walk
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Counting branches of walks by sheets

Each step of a walk has two branches, a leaving one on the sheet of its end and an entering one on
the sheet of its start, shifted to opposite sides by the amount `ε` of the step.  Counted with
the linking number that the order of the shifts selects, the pairs of branches of two walks give
the intersection form of the chains.

## Main definitions

* `Knot.AlexanderOne.Chain.branchSign`, `Knot.AlexanderOne.Chain.branchLabel`,
  `Knot.AlexanderOne.Chain.branchShift`, `Knot.AlexanderOne.Chain.orderedEntry`

## Main results

* `Knot.AlexanderOne.Chain.sum_branch_pairs`, `Knot.AlexanderOne.Chain.sum_branch_single`
* `Knot.AlexanderOne.Chain.sum_branch_pairs_sheet`,
  `Knot.AlexanderOne.Chain.sum_branch_single_sheet`
-/

open LaurentPolynomial Finset

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- The leaving branch counts `1`, the entering branch `-1`. -/
def branchSign (d : Bool) : ℤ := if d then 1 else -1

/-- The sheet of a branch: the level after the step for the leaving one, before it for the
entering one. -/
def branchLabel {n : ℕ} (L : Fin (n + 1) → ℤ) (z : Fin n × Bool) : ℤ :=
  if z.2 then L z.1.succ else L z.1.castSucc

/-- The shift of a branch along the normal. -/
def branchShift {n : ℕ} (e : Fin n → ℤ) (ε : Fin n → ℝ) (z : Fin n × Bool) : ℝ :=
  branchSign z.2 * e z.1 * ε z.1

/-- The linking number of two shifted curves: the entry in the order of the shifts. -/
def orderedEntry {k : Type*} (W : Matrix k k ℤ) (s s' : ℝ) (u v : k) : ℤ :=
  if s < s' then W u v else W v u

/-- The coefficient of a monomial. -/
theorem coeff_C_mul_T (c m k : ℤ) :
    (C c * T m : ℤ[T;T⁻¹]).coeff k = if m = k then c else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The two branches of a step with their signs: the branch above the step minus the branch
below, times the sign of the step. -/
theorem sum_step_branches {M : Type*} [AddCommGroup M] {n : ℕ} {e : Fin n → ℤ}
    {L : Fin (n + 1) → ℤ} (ε : Fin n → ℝ) (p : Fin n) (he : e p = 1 ∨ e p = -1)
    (hL : L p.succ = L p.castSucc + e p) (f : ℤ → ℝ → M) :
    ∑ d : Bool, branchSign d • f (branchLabel L (p, d)) (branchShift e ε (p, d)) =
      e p • (f (min (L p.castSucc) (L p.succ) + 1) (ε p) -
        f (min (L p.castSucc) (L p.succ)) (-ε p)) := by
  rcases he with h | h
  · rw [h] at hL
    simp [branchSign, branchLabel, branchShift, h, hL, sub_eq_add_neg]
  · rw [h] at hL
    simp [branchSign, branchLabel, branchShift, h, hL]
    abel

variable {ι : Type*} (W : Matrix ι ι ℤ) {n n' : ℕ} {x : Fin n → Option ι} {e : Fin n → ℤ}
  {L : Fin (n + 1) → ℤ} {ε : Fin n → ℝ} {x' : Fin n' → Option ι} {e' : Fin n' → ℤ}
  {L' : Fin (n' + 1) → ℤ} {ε' : Fin n' → ℝ}

/-- **The pairs of branches of two walks** give the intersection form of the chains. -/
theorem sum_branch_pairs (he : ∀ p, e p = 1 ∨ e p = -1)
    (hL : ∀ p, L p.succ = L p.castSucc + e p) (hε : ∀ p, 0 < ε p)
    (he' : ∀ q, e' q = 1 ∨ e' q = -1) (hL' : ∀ q, L' q.succ = L' q.castSucc + e' q)
    (hε' : ∀ q, 0 < ε' q) (hx : ∀ p q, ε p = ε' q → x p = x' q) :
    ∑ z : Fin n × Bool, ∑ z' : Fin n' × Bool,
        C (-(branchSign z.2 * branchSign z'.2) *
            orderedEntry (dummyExtend W) (branchShift e ε z) (branchShift e' ε' z') (x z.1)
              (x' z'.1)) * T (branchLabel L z - branchLabel L' z') =
      ∑ p, ∑ q, C (e p * e' q) *
        T (min (L p.castSucc) (L p.succ) - min (L' q.castSucc) (L' q.succ)) *
          chainForm W (x p) (x' q) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  -- one pair of steps
  let g : ℤ → ℝ → ℤ → ℝ → ℤ[T;T⁻¹] := fun a s a' s' =>
    C (orderedEntry (dummyExtend W) s s' (x p) (x' q)) * T (a - a')
  calc _ = -∑ d : Bool, branchSign d • ∑ d' : Bool, branchSign d' •
        g (branchLabel L (p, d)) (branchShift e ε (p, d)) (branchLabel L' (q, d'))
          (branchShift e' ε' (q, d')) := by
        simp only [g, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
        simp only [map_mul, map_neg, zsmul_eq_mul, Int.cast_mul, eq_intCast]
        ring
    _ = _ := by
        rw [sum_step_branches ε p (he p) (hL p) fun a s => ∑ d' : Bool, branchSign d' •
            g a s (branchLabel L' (q, d')) (branchShift e' ε' (q, d')),
          sum_step_branches ε' q (he' q) (hL' q) (g _ (ε p)),
          sum_step_branches ε' q (he' q) (hL' q) (g _ (-ε p))]
        have h1 := hε p
        have h2 := hε' q
        set l := min (L p.castSucc) (L p.succ)
        set l' := min (L' q.castSucc) (L' q.succ)
        set A := dummyExtend W (x p) (x' q) with hA
        set B := dummyExtend W (x' q) (x p) with hB
        rw [show chainForm W (x p) (x' q) = -((1 - T (-1)) * C A + (1 - T 1) * C B) by
          simp [chainForm, A, B, Matrix.transpose_apply]]
        have hmA : orderedEntry (dummyExtend W) (-ε p) (ε' q) (x p) (x' q) = A :=
          if_pos (by linarith)
        have hmB : orderedEntry (dummyExtend W) (ε p) (-ε' q) (x p) (x' q) = B :=
          if_neg (by linarith)
        have hsame : orderedEntry (dummyExtend W) (ε p) (ε' q) (x p) (x' q) +
            orderedEntry (dummyExtend W) (-ε p) (-ε' q) (x p) (x' q) = A + B := by
          rcases lt_trichotomy (ε p) (ε' q) with h | h | h
          · simp [orderedEntry, h, h.le, A, B]
          · simp [orderedEntry, h, A, B, hx p q h]
          · simp [orderedEntry, h, h.le, A, B, add_comm]
        have hsame' := congrArg (fun a : ℤ => (C a : ℤ[T;T⁻¹])) hsame
        simp only [map_add] at hsame'
        have e1 : (T (l + 1 - l') : ℤ[T;T⁻¹]) = T 1 * T (l - l') := by
          rw [← T_add]; congr 1; ring
        have e2 : (T (l - (l' + 1)) : ℤ[T;T⁻¹]) = T (-1) * T (l - l') := by
          rw [← T_add]; congr 1; ring
        simp only [g, hmA, hmB, add_sub_add_right_eq_sub, e1, e2, zsmul_eq_mul, map_mul,
          eq_intCast] at hsame' ⊢
        linear_combination (-((e p : ℤ[T;T⁻¹]) * (e' q : ℤ[T;T⁻¹]) * T (l - l'))) * hsame'

/-- **The branches of a walk against a curve with label `j`.** -/
theorem sum_branch_single (he : ∀ q, e q = 1 ∨ e q = -1)
    (hL : ∀ q, L q.succ = L q.castSucc + e q) (hε : ∀ q, 0 < ε q) (j : Option ι) :
    ∑ z : Fin n × Bool,
        C (-branchSign z.2 * orderedEntry (dummyExtend W) 0 (branchShift e ε z) j (x z.1)) *
          T (-branchLabel L z) =
      -∑ q, invert (stepTerm e L q) *
        (T (-1) * C (dummyExtend W j (x q)) - C (dummyExtend W (x q) j)) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  let g : ℤ → ℝ → ℤ[T;T⁻¹] := fun a s =>
    C (orderedEntry (dummyExtend W) 0 s j (x q)) * T (-a)
  calc _ = -∑ d : Bool, branchSign d • g (branchLabel L (q, d)) (branchShift e ε (q, d)) := by
        simp only [g, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [map_mul, map_neg, zsmul_eq_mul, eq_intCast]
        ring
    _ = _ := by
        rw [sum_step_branches ε q (he q) (hL q) g]
        have h1 := hε q
        set l := min (L q.castSucc) (L q.succ)
        have hp : orderedEntry (dummyExtend W) 0 (ε q) j (x q) = dummyExtend W j (x q) :=
          if_pos h1
        have hn : orderedEntry (dummyExtend W) 0 (-ε q) j (x q) = dummyExtend W (x q) j :=
          if_neg (by linarith)
        have e1 : (T (-(l + 1)) : ℤ[T;T⁻¹]) = T (-1) * T (-l) := by
          rw [← T_add]; congr 1; ring
        simp only [g, hp, hn, e1, zsmul_eq_mul, stepTerm, map_mul, invert_T, eq_intCast,
          map_intCast]
        ring

/-- The pairs of branches on sheets differing by `k`. -/
theorem sum_branch_pairs_sheet (he : ∀ p, e p = 1 ∨ e p = -1)
    (hL : ∀ p, L p.succ = L p.castSucc + e p) (hε : ∀ p, 0 < ε p)
    (he' : ∀ q, e' q = 1 ∨ e' q = -1) (hL' : ∀ q, L' q.succ = L' q.castSucc + e' q)
    (hε' : ∀ q, 0 < ε' q) (hx : ∀ p q, ε p = ε' q → x p = x' q) (k : ℤ) :
    (∑ z : Fin n × Bool, ∑ z' : Fin n' × Bool,
      if branchLabel L z - branchLabel L' z' = k then
        -(branchSign z.2 * branchSign z'.2) *
          orderedEntry (dummyExtend W) (branchShift e ε z) (branchShift e' ε' z') (x z.1) (x' z'.1)
      else 0) =
      (∑ p, ∑ q, C (e p * e' q) *
        T (min (L p.castSucc) (L p.succ) - min (L' q.castSucc) (L' q.succ)) *
          chainForm W (x p) (x' q)).coeff k := by
  rw [← sum_branch_pairs W he hL hε he' hL' hε' hx]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', coeff_C_mul_T]

/-- The branches of a walk against a curve with label `j` on the sheet `-k`. -/
theorem sum_branch_single_sheet (he : ∀ q, e q = 1 ∨ e q = -1)
    (hL : ∀ q, L q.succ = L q.castSucc + e q) (hε : ∀ q, 0 < ε q) (j : Option ι) (k : ℤ) :
    (∑ z : Fin n × Bool,
      if -branchLabel L z = k then
        -branchSign z.2 * orderedEntry (dummyExtend W) 0 (branchShift e ε z) j (x z.1)
      else 0) =
      -(∑ q, invert (stepTerm e L q) *
        (T (-1) * C (dummyExtend W j (x q)) - C (dummyExtend W (x q) j))).coeff k := by
  rw [← Finsupp.neg_apply, ← AddMonoidAlgebra.coeff_neg, ← sum_branch_single W he hL hε j]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', coeff_C_mul_T]

end Knot.AlexanderOne.Chain
