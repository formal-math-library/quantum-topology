/-
Locally free points of quasi-Hamiltonian actions.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Criterion

/-!
# Regular points of moment maps

For a positive form, the infinitesimal action of a quasi-Hamiltonian space is injective at the
points where the moment map is a submersion: the stabilisers there are discrete.

## Main results

* `LieGroup.bijective_mfderiv_inv_mul`: translating tangent vectors to the identity is bijective.
* `LieGroup.IsQuasiHamiltonian.injective_infinitesimalAt`: regular points have injective
  infinitesimal action.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] in
/-- The translation of a tangent vector to the identity is bijective. -/
theorem bijective_mfderiv_inv_mul (g : G) :
    Bijective (mfderiv I I (fun h : G => g⁻¹ * h) g) := by
  refine bijective_iff_has_inverse.2 ⟨mfderiv I I (fun h : G => g * h) 1, fun v => ?_, fun v => ?_⟩
  · have h := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) (g := fun h : G => g * h)
      (f := fun h : G => g⁻¹ * h) g (mdifferentiableAt_const_mul g 1)
      (mdifferentiableAt_const_mul g⁻¹ g) (inv_mul_cancel g) v
    rw [show ((fun h : G => g * h) ∘ fun h => g⁻¹ * h) = id from
      funext fun h => mul_inv_cancel_left g h, mfderiv_id] at h
    exact h.symm
  · have h := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) (g := fun h : G => g⁻¹ * h)
      (f := fun h : G => g * h) 1 (mdifferentiableAt_const_mul g⁻¹ g)
      (mdifferentiableAt_const_mul g 1) (mul_one g) v
    rw [show ((fun h : G => g⁻¹ * h) ∘ fun h => g * h) = id from
      funext fun h => inv_mul_cancel_left g h, mfderiv_id] at h
    exact h.symm

variable {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace M]
  [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M] {m : OrthogonalStructure I G}
  {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}

/-- At a regular point of the moment map the infinitesimal action is injective. -/
theorem IsQuasiHamiltonian.injective_infinitesimalAt (h : IsQuasiHamiltonian J m σ Φ)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {x : M} (hs : Surjective (mfderiv J I Φ x)) :
    Injective (infinitesimalAt (G := G) I J x) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have := h.contMDiffSMul
  have hsurj : Surjective (momentDeriv I J Φ x) := (bijective_mfderiv_inv_mul (Φ x)).2.comp hs
  have hfix : (adjointEquiv I (Φ x)).symm ξ - ξ = 0 := by
    rw [← momentDeriv_infinitesimalAt ((h.contMDiff_momentMap x).mdifferentiableAt (by simp))
      (fun g => h.momentMap_smul g x), hξ, map_zero]
  rw [sub_eq_zero] at hfix
  refine m.bilin_eq_zero hm ξ ?_
  obtain ⟨w, hw⟩ := hsurj ξ
  have h1 := h.moment x ξ w
  have hA : adjointEquiv I (Φ x) ξ = ξ := by
    conv_lhs => rw [← hfix]
    exact (adjointEquiv I (Φ x)).apply_symm_apply ξ
  rw [hξ, hw, hA, map_add, map_zero, LinearMap.zero_apply] at h1
  linarith

end LieGroup
