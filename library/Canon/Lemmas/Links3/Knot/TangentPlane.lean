/-
The tangent plane of a parametrized surface is its tangent cone.
-/
import Canon.Lemmas.Knot.Cobordism.TimeCritical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Tangent planes of parametrized surfaces

For a surface of a finite-dimensional space with a smooth parametrization of a piece of it, the
tangent cone of the surface at a point of the piece, in the sense of Mathlib's `tangentConeAt`, is
the plane spanned by the partial derivatives of the parametrization.

## Main results

* `Published3.tangentConeAt_eq_range_fderiv`: the tangent cone is the image of the derivative.
-/

open scoped ContDiff Topology

open Set Filter

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} {q : ℝ × ℝ}

/-- The directions of a parametrization are tangent to the surface. -/
theorem range_fderiv_subset_tangentConeAt (h : Knot.IsPositiveChart S c V φ) (hq : q ∈ V) :
    range (fderiv ℝ φ q) ⊆ tangentConeAt ℝ S (φ q) := by
  rintro _ ⟨v, rfl⟩
  refine tangentConeAt_mono (h.mapsTo.image_subset) ?_
  refine (h.differentiableAt hq).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone ?_
  rw [tangentConeAt_of_mem_nhds (h.isOpen.mem_nhds hq)]
  exact mem_univ v

/-- **The tangent cone of a surface at a parametrized point is its tangent plane**, the image of
the derivative of the parametrization. -/
theorem tangentConeAt_eq_range_fderiv [FiniteDimensional ℝ E] (h : Knot.IsPositiveChart S c V φ)
    (hq : q ∈ V) : tangentConeAt ℝ S (φ q) = range (fderiv ℝ φ q) := by
  refine Subset.antisymm (fun y hy => ?_) (range_fderiv_subset_tangentConeAt h hq)
  obtain ⟨A, hA⟩ := (fderiv ℝ φ q : ℝ × ℝ →ₗ[ℝ] E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (h.injective_fderiv hq))
  set A' : E →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap A with hA'
  have hφ : HasStrictFDerivAt φ (fderiv ℝ φ q) q :=
    ((h.contDiffOn q hq).contDiffAt (h.isOpen.mem_nhds hq)).hasStrictFDerivAt (by simp)
  have hg : HasStrictFDerivAt (fun r => A' (φ r))
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) q := by
    refine (A'.hasStrictFDerivAt.comp q hφ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    exact LinearMap.congr_fun hA v
  set ρ : E → E := fun x => φ (hg.localInverse _ _ _ (A' x)) with hρ
  have hq' : hg.localInverse _ _ _ (A' (φ q)) = q := hg.localInverse_apply_image
  have hρd : HasFDerivAt ρ ((fderiv ℝ φ q).comp A') (φ q) := by
    have h1 : HasFDerivAt (hg.localInverse _ _ _)
        ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (A' (φ q)) :=
      hg.to_localInverse.hasFDerivAt
    have h2 : HasFDerivAt φ (fderiv ℝ φ q) (hg.localInverse _ _ _ (A' (φ q))) := by
      rw [hq']
      exact (h.differentiableAt hq).hasFDerivAt
    exact h2.comp (φ q) (h1.comp (φ q) A'.hasFDerivAt)
  obtain ⟨V', hV', hV'o, hqV'⟩ := eventually_nhds_iff.1
    (hg.eventually_left_inverse.and (h.isOpen.mem_nhds hq))
  obtain ⟨U, hUo, hU⟩ := h.exists_isOpen_image (fun r hr => (hV' r hr).2) hV'o
  have hqU : φ q ∈ S ∩ U := hU ▸ mem_image_of_mem φ hqV'
  have hid : ρ =ᶠ[𝓝[S] (φ q)] id := by
    filter_upwards [inter_mem_nhdsWithin S (hUo.mem_nhds hqU.2)] with x hx
    obtain ⟨r, hr, rfl⟩ := hU ▸ hx
    exact congrArg φ (hV' r hr).1
  have h1 : HasFDerivWithinAt ρ (ContinuousLinearMap.id ℝ E) S (φ q) :=
    (hasFDerivWithinAt_id (φ q) S).congr_of_eventuallyEq hid (congrArg φ hq')
  exact ⟨A' y, hρd.hasFDerivWithinAt.unique_on h1 hy⟩

end Published3
