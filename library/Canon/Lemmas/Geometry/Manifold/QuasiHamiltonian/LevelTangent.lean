/-
Tangent vectors to a level set of a word of maps to the group.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.WordForm

/-!
# Tangent vectors to the level set of a word

A tangent vector is killed by the derivative of the product of a word of maps exactly when the
cocycle of its right logarithmic derivatives vanishes on the word, and the generating fields of
conjugation give coboundaries.

## Main results

* `LieGroup.rightMomentDeriv_eq_zero_iff`: vanishing is that of the derivative.
* `LieGroup.mfderiv_list_prod_eq_zero_iff`: the tangent condition of a level set.
* `LieGroup.rightMomentDeriv_infinitesimalAt`: the generating fields.
-/

open Set Function QuasiHamiltonian
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]

/-- The right logarithmic derivative of a map vanishes exactly where its derivative does. -/
theorem rightMomentDeriv_eq_zero_iff (Φ : M → G) (x : M) (v : TangentSpace J x) :
    rightMomentDeriv I J Φ x v = 0 ↔ mfderiv J I Φ x v = 0 := by
  refine (adjointEquiv I (Φ x)).map_eq_zero_iff.trans ?_
  refine ⟨fun h => ?_, fun h =>
    (congrArg (mfderiv I I (fun z : G => (Φ x)⁻¹ * z) (Φ x)) h).trans (map_zero _)⟩
  have hc := mfderiv_comp_apply (I'' := I) (Φ x) (g := fun z : G => Φ x * z)
    (mdifferentiableAt_const_mul (Φ x) _) (mdifferentiableAt_const_mul (Φ x)⁻¹ (Φ x))
    (mfderiv J I Φ x v)
  have e : ((fun z : G => Φ x * z) ∘ fun z : G => (Φ x)⁻¹ * z) = id :=
    funext fun z => mul_inv_cancel_left _ _
  rw [e, mfderiv_id] at hc
  exact hc.trans ((congrArg _ h).trans (map_zero _))

/-- A tangent vector is killed by the derivative of the product of a word exactly when the
cocycle of the word vanishes on it. -/
theorem mfderiv_list_prod_eq_zero_iff {L : List (M → G)} {x : M}
    (h : ∀ f ∈ L, MDifferentiableAt J I f x) (v : TangentSpace J x) :
    mfderiv J I L.prod x v = 0 ↔ wordCocycle (adjointModelRep G I) (fun f : M → G => f x)
      (fun f => rightMomentDeriv I J f x v) L = 0 := by
  rw [← rightMomentDeriv_list_prod h, rightMomentDeriv_eq_zero_iff]

/-- The right logarithmic derivative of an equivariant map on a generating field. -/
theorem rightMomentDeriv_infinitesimalAt [FiniteDimensional ℝ E] [MulAction G M]
    [ContMDiffSMul I J ∞ G M] {Φ : M → G} {x : M} (hΦ : MDifferentiableAt J I Φ x)
    (heq : ∀ g : G, Φ (g • x) = g * Φ x * g⁻¹) (ξ : E) :
    rightMomentDeriv I J Φ x (infinitesimalAt (G := G) I J x ξ) =
      ξ - adjointEquiv I (Φ x) ξ := by
  show adjointEquiv I (Φ x) (momentDeriv I J Φ x (infinitesimalAt (G := G) I J x ξ)) = _
  rw [momentDeriv_infinitesimalAt hΦ heq, map_sub, LinearEquiv.apply_symm_apply]

end LieGroup

end
