/-
The indices of inertia of an orthogonal sum of finitely many quadratic forms.
-/
import Canon.Lemmas.Inertia.CommonPullback
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Inertia of finite orthogonal sums

After diagonalising each summand, the orthogonal sum of a finite family of real quadratic forms is
a weighted sum of squares over the disjoint union of the index types, so both indices of inertia
are additive.

## Main results

* `QuadraticForm.sigPos_pi`, `QuadraticForm.sigNeg_pi`.
* `QuadraticForm.sigPos_sub_sigNeg_eq_sum`: a form whose pull-back along a surjection is that of an
  orthogonal sum along jointly surjective maps has the sum of the signatures.
-/

open QuadraticMap Module

namespace QuadraticForm

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

/-- An orthogonal sum of weighted sums of squares is one weighted sum of squares. -/
theorem equivalent_pi_weightedSumSquares {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (w : ∀ i, κ i → ℝ) :
    Equivalent (QuadraticMap.pi fun i => weightedSumSquares ℝ (w i))
      (weightedSumSquares ℝ fun p : Σ i, κ i => w p.1 p.2) :=
  ⟨{ toLinearEquiv := (LinearEquiv.piCurry ℝ fun i (_ : κ i) => ℝ).symm
     map_app' := fun x => by
      simp [QuadraticMap.pi_apply, weightedSumSquares_apply, Fintype.sum_sigma,
        LinearEquiv.piCurry, Sigma.uncurry] }⟩

variable [∀ i, FiniteDimensional ℝ (V i)] (Q : ∀ i, QuadraticForm ℝ (V i))

/-- The positive index of inertia of an orthogonal sum is the sum of those of the summands. -/
theorem sigPos_pi : sigPos (QuadraticMap.pi Q) = ∑ i, sigPos (Q i) := by
  classical
  choose w hw using fun i => (Q i).equivalent_weightedSumSquares
  have h := (Equivalent.pi hw).trans (equivalent_pi_weightedSumSquares w)
  rw [sigPos_of_equiv_weightedSumSquares h]
  simp only [sigPos_of_equiv_weightedSumSquares (hw _), Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]
  rw [← Finset.univ_sigma_univ, ← Finset.card_sigma]
  congr 1
  ext ⟨i, j⟩
  simp

/-- The negative index of inertia of an orthogonal sum is the sum of those of the summands. -/
theorem sigNeg_pi : sigNeg (QuadraticMap.pi Q) = ∑ i, sigNeg (Q i) := by
  rw [← sigPos_neg, show -QuadraticMap.pi Q = QuadraticMap.pi fun i => -Q i by
    ext x; simp [QuadraticMap.pi_apply], sigPos_pi]
  simp

/-- If the pull-back of a form along a surjection is the sum of the pull-backs of the forms `Q i`
along jointly surjective maps, its signature is the sum of those of the `Q i`. -/
theorem sigPos_sub_sigNeg_eq_sum {M W : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] {q : QuadraticForm ℝ W} {p : M →ₗ[ℝ] W}
    {r : ∀ i, M →ₗ[ℝ] V i} (hp : Function.Surjective p)
    (hr : Function.Surjective fun x i => r i x) (h : ∀ x, q (p x) = ∑ i, Q i (r i x)) :
    (sigPos q : ℤ) - sigNeg q = ∑ i, ((sigPos (Q i) : ℤ) - sigNeg (Q i)) := by
  have h' : q.comp p = (QuadraticMap.pi Q).comp (LinearMap.pi r) := by
    ext x
    rw [QuadraticMap.comp_apply, QuadraticMap.comp_apply, QuadraticMap.pi_apply, h]
    rfl
  rw [sigPos_eq_of_comp_eq hp hr h', sigNeg_eq_of_comp_eq hp hr h', sigPos_pi, sigNeg_pi]
  push_cast
  rw [← Finset.sum_sub_distrib]

end QuadraticForm
