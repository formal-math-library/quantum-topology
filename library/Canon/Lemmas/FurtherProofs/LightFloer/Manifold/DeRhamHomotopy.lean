/-
The lemmas of `DeRhamHomotopy` that later files need.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Closed forms on the cylinder over a manifold

Of `Manifold.DeRhamHomotopy`, the proofs about the Floer groups use only the functoriality of
the pull-back of differential forms, and this file contains nothing else.

## Main results

* `Manifold.pullback_comp'`
* `Manifold.pullback_id'`
-/

open Set Filter

open scoped Topology
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Composition

-- the source of the first map
variable {A : Type*} [NormedAddCommGroup A]
  [NormedSpace ℝ A] {K : Type*} [TopologicalSpace K]
  {J₁ : ModelWithCorners ℝ A K} {S : Type*}
  [TopologicalSpace S] [ChartedSpace K S]

-- the manifold in the middle
variable {B : Type*} [NormedAddCommGroup B]
  [NormedSpace ℝ B] {L : Type*} [TopologicalSpace L]
  {J₂ : ModelWithCorners ℝ B L} {R : Type*}
  [TopologicalSpace R] [ChartedSpace L R]

-- the target of the second map
variable {C : Type*} [NormedAddCommGroup C]
  [NormedSpace ℝ C] {Q : Type*} [TopologicalSpace Q]
  {J₃ : ModelWithCorners ℝ C Q} {W : Type*}
  [TopologicalSpace W] [ChartedSpace Q W]

-- the coefficients and the degree of the forms
variable {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {n : ℕ}

/-- The pull-back is contravariant: for `ψ ∘ φ`, pull back along `ψ` first and `φ` second. -/
theorem pullback_comp' {φ : S → R} {ψ : R → W} (dψ : MDifferentiable J₂ J₃ ψ)
    (dφ : MDifferentiable J₁ J₂ φ) (θ : (y : W) → TangentSpace J₃ y [⋀^Fin n]→L[ℝ] F) :
    pullback J₁ J₃ (ψ ∘ φ) θ =
      pullback J₁ J₂ φ (pullback J₂ J₃ ψ θ) := by
  funext x
  ext v
  rw [pullback_apply, mfderiv_comp x (dψ (φ x)) (dφ x)]
  rfl

/-- The identity map pulls every form back to itself. -/
theorem pullback_id' (θ : (x : S) → TangentSpace J₁ x [⋀^Fin n]→L[ℝ] F) :
    pullback J₁ J₁ id θ = θ := by
  funext x
  ext v
  rw [pullback_apply, mfderiv_id]
  rfl

end Composition

end Manifold
