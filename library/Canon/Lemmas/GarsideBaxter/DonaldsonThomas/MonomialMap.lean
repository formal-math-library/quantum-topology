import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.RunMap
import Mathlib.Data.Matrix.Mul

/-!
# Monomial maps of the torus

An integral matrix `A` gives the map `x ↦ (∏ j, x j ^ A i j)` of the torus.  When `A` is
invertible the map is onto the positive points, so what holds generically holds generically after
it.  At the zero exchange matrix every run of mutations is such a map.

## Main statements

* `GarsideBaxter.DonaldsonThomas.prod_zpow_prod_zpow`: monomial maps compose as matrices do.
* `GarsideBaxter.DonaldsonThomas.HoldsGenerically.comp_monomial`: a generic statement after one.
* `GarsideBaxter.DonaldsonThomas.exists_xMutationRun_zero`: runs at the zero matrix.
-/

open Cluster

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [Fintype I]

/-- Monomial maps compose as their matrices do. -/
theorem prod_zpow_prod_zpow {K : Type*} [Field K] {x : I → K} (hx : ∀ i, x i ≠ 0)
    (A B : Matrix I I ℤ) (i : I) :
    ∏ j, (∏ l, x l ^ B j l) ^ A i j = ∏ l, x l ^ (A * B) i l := by
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, prod_zpow_eq (hx l)]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)

/-- The coordinates of a monomial map are positive rational. -/
theorem isPositiveRational_prod_zpow (a : I → ℤ) :
    IsPositiveRational fun K _ _ (x : I → K) => ∏ j, x j ^ a j := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using IsPositiveRational.one
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact ((IsPositiveRational.coord j).zpow _).mul ih

/-- **A statement that holds generically holds generically after an invertible monomial map.** -/
theorem HoldsGenerically.comp_monomial [DecidableEq I]
    {P : ∀ (K : Type) [Field K] [CharZero K], (I → K) → Prop} (h : HoldsGenerically P)
    {A B : Matrix I I ℤ} (hAB : A * B = 1) :
    HoldsGenerically fun K _ _ x =>
      (∀ i, ∏ j, x j ^ A i j ≠ 0) ∧ P K fun i => ∏ j, x j ^ A i j :=
  h.comp_positiveRational (fun i => isPositiveRational_prod_zpow (A i)) fun y hy =>
    ⟨fun j => ∏ l, y l ^ B j l, fun j => Finset.prod_pos fun l _ => zpow_pos (hy l) _,
      fun i => by
        rw [prod_zpow_prod_zpow (fun l => (hy l).ne'), hAB]
        simp [Matrix.one_apply, Finset.prod_ite_eq]⟩

omit [Fintype I] in
/-- **At the zero matrix a run is a monomial map** with exponents `1` and `-1`. -/
theorem exists_xMutationRun_zero [DecidableEq I] (ks : List I) :
    ∃ s : I → ℤ, (∀ i, s i * s i = 1) ∧ ∀ (K : Type) [Field K] (x : I → K) (i : I),
      xMutationRun (0 : Matrix I I ℤ) ks x i = x i ^ s i := by
  induction ks with
  | nil => exact ⟨1, fun i => by simp, fun K _ x i => by simp [xMutationRun]⟩
  | cons k ks ih =>
    obtain ⟨s, hs, hrun⟩ := ih
    refine ⟨fun i => if i = k then -s i else s i, fun i => by by_cases h : i = k <;> simp [h, hs],
      fun K _ x i => ?_⟩
    rw [xMutationRun, show matrixMutation id (0 : Matrix I I ℤ) k = 0 from
      Matrix.ext fun a b => by simp [matrixMutation], hrun]
    by_cases hi : i = k
    · subst hi
      simp [xMutationValue, inv_zpow']
    · simp [xMutationValue, hi]

end GarsideBaxter.DonaldsonThomas
