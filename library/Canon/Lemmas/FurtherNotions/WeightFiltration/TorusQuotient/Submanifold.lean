import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complex submanifolds and retractions

A subset of a finite-dimensional space is a submanifold near a point exactly when it is there the
image of a holomorphic retraction.

## Main statements

* `FurtherNotions.WeightFiltration.isSubmanifoldAt_of_equation`: equations with values in any
  finite-dimensional space.
* `FurtherNotions.WeightFiltration.isSubmanifoldAt_of_retract`: the image of a retraction is a
  submanifold.
* `FurtherNotions.WeightFiltration.IsSubmanifoldAt.exists_retract`: a submanifold is locally the image
  of a retraction.
-/

open Topology

namespace FurtherNotions.WeightFiltration

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- Equations with values in a finite-dimensional space show that a set is a submanifold. -/
theorem isSubmanifoldAt_of_equation [FiniteDimensional ℂ F] {Y : Set E} {y : E} {g : E → F}
    (hg : ContDiffAt ℂ 1 g y) (hs : Function.Surjective (fderiv ℂ g y))
    (hY : ∀ᶠ x in 𝓝 y, x ∈ Y ↔ g x = 0) : IsSubmanifoldAt Y y := by
  let e : F ≃L[ℂ] (Fin (Module.finrank ℂ F) → ℂ) := (Module.finBasis ℂ F).equivFunL
  refine ⟨_, e ∘ g, e.contDiff.contDiffAt.comp y hg, ?_, hY.mono fun x hx => ?_⟩
  · rw [e.comp_fderiv]
    exact e.surjective.comp hs
  · rw [hx, Function.comp_apply, map_eq_zero_iff e e.injective]

/-- The preimage of a submanifold under a linear isomorphism is a submanifold. -/
theorem IsSubmanifoldAt.preimage {Y : Set F} (e : E ≃L[ℂ] F) {y : E}
    (h : IsSubmanifoldAt Y (e y)) : IsSubmanifoldAt (e ⁻¹' Y) y := by
  obtain ⟨r, g, hg, hs, hY⟩ := h
  refine ⟨r, g ∘ e, hg.comp y e.contDiff.contDiffAt, ?_, (e.continuous.tendsto y).eventually hY⟩
  rw [e.comp_right_fderiv]
  exact hs.comp e.surjective

/-- **The image of a holomorphic retraction is a submanifold.** -/
theorem isSubmanifoldAt_of_retract [FiniteDimensional ℂ E] {Y : Set E} {y : E} (hy : y ∈ Y)
    {r : E → E} (hr : ContDiffAt ℂ 1 r y) (hrY : ∀ᶠ x in 𝓝 y, r x ∈ Y)
    (hYr : ∀ᶠ x in 𝓝 y, x ∈ Y → r x = x) : IsSubmanifoldAt Y y := by
  have := FiniteDimensional.complete ℂ E
  have hry : r y = y := hYr.self_of_nhds hy
  set D : E →L[ℂ] E := fderiv ℂ r y with hD
  have hrD : HasFDerivAt r D y := (hr.differentiableAt one_ne_zero).hasFDerivAt
  have hrt : Filter.Tendsto r (𝓝 y) (𝓝 y) := by
    simpa only [ContinuousAt, hry] using hr.continuousAt
  have hrr : ∀ᶠ x in 𝓝 y, r (r x) = r x := by
    filter_upwards [hrY, hrt.eventually hYr] with x h1 h2 using h2 h1
  have hDD : D ∘L D = D := by
    have h1 : HasFDerivAt (r ∘ r) (D ∘L D) y := HasFDerivAt.comp y (by rwa [hry]) hrD
    exact (h1.congr_of_eventuallyEq (hrr.mono fun x hx => hx.symm)).unique hrD
  -- the difference of a point and its image, modulo the tangent space
  let L : E →L[ℂ] (1 - D).range := (1 - D).codRestrict _ fun x => ⟨x, rfl⟩
  have hL : ∀ x, L ((1 - D) x) = L x := fun x => Subtype.ext <| by
    have h : D (D x) = D x := DFunLike.congr_fun hDD x
    change x - D x - D (x - D x) = x - D x
    rw [map_sub, h, sub_self, sub_zero]
  refine isSubmanifoldAt_of_equation (F := (1 - D).range) (g := fun x => L (x - r x)) ?_ ?_ ?_
  · exact L.contDiff.contDiffAt.comp y (contDiffAt_id.sub hr)
  · have h1 : HasFDerivAt (fun x => L (x - r x)) (L ∘L (1 - D)) y :=
      L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub hrD)
    rw [h1.fderiv]
    rintro ⟨_, x, rfl⟩
    exact ⟨x, hL x⟩
  · -- the map that carries the retraction to its derivative is injective near the point
    have hh : ContDiffAt ℂ 1 (fun x => D (r x) + (1 - D) (x - r x)) y :=
      (D.contDiff.contDiffAt.comp y hr).add
        ((1 - D).contDiff.contDiffAt.comp y (contDiffAt_id.sub hr))
    have hh' : HasFDerivAt (fun x => D (r x) + (1 - D) (x - r x))
        ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) y := by
      convert! (D.hasFDerivAt.comp y hrD).add
        ((1 - D).hasFDerivAt.comp y ((hasFDerivAt_id y).sub hrD)) using 1
      ext x
      have h : D (D x) = D x := DFunLike.congr_fun hDD x
      simp [h]
    let φ := hh.toOpenPartialHomeomorph _ hh' one_ne_zero
    have hφ : ∀ᶠ x in 𝓝 y, x ∈ φ.source :=
      φ.open_source.mem_nhds (hh.mem_toOpenPartialHomeomorph_source hh' one_ne_zero)
    filter_upwards [hrY, hYr, hrr, hφ, hrt.eventually hφ] with x h1 h2 h3 h4 h5
    refine ⟨fun hx => by rw [h2 hx, sub_self, map_zero], fun hx => ?_⟩
    have hx' : (1 - D) (x - r x) = 0 := congr_arg Subtype.val hx
    have : φ x = φ (r x) := by
      change D (r x) + (1 - D) (x - r x) = D (r (r x)) + (1 - D) (r x - r (r x))
      rw [hx', h3, sub_self, map_zero]
    rwa [φ.injOn h4 h5 this]

/-- **A submanifold is locally the image of a holomorphic retraction.** -/
theorem IsSubmanifoldAt.exists_retract [FiniteDimensional ℂ E] {Y : Set E} {y : E}
    (h : IsSubmanifoldAt Y y) (hy : y ∈ Y) : ∃ r : E → E, ContDiffAt ℂ 1 r y ∧
      (∀ᶠ x in 𝓝 y, r x ∈ Y) ∧ ∀ᶠ x in 𝓝 y, x ∈ Y → r x = x := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨n, g, hg, hs, hY⟩ := h
  have hgy : g y = 0 := (hY.self_of_nhds).1 hy
  set A := fderiv ℂ g y with hA
  obtain ⟨B, hB⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hAB : ∀ v, A (B v) = v := fun v => DFunLike.congr_fun hB v
  -- a chart in which the set is an affine subspace
  have hΦ : ContDiffAt ℂ 1 (fun x => x - B (A (x - y)) + B (g x)) y :=
    (contDiffAt_id.sub ((B ∘L A).contDiff.contDiffAt.comp y
      (contDiffAt_id.sub contDiffAt_const))).add (B.contDiff.contDiffAt.comp y hg)
  have hΦ' : HasFDerivAt (fun x => x - B (A (x - y)) + B (g x))
      ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) y := by
    have hgA : HasFDerivAt g A y := (hg.differentiableAt one_ne_zero).hasFDerivAt
    convert! ((hasFDerivAt_id y).sub ((B ∘L A).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const y))).add (B.hasFDerivAt.comp y hgA) using 1
    ext x
    simp
  let φ := hΦ.toOpenPartialHomeomorph _ hΦ' one_ne_zero
  have hφ : ∀ x, φ x = x - B (A (x - y)) + B (g x) := fun x => rfl
  have hgφ : ∀ x, g x = A (φ x - y) := fun x => by
    rw [hφ, add_sub_right_comm, map_add, sub_right_comm, map_sub, hAB, hAB, sub_self, zero_add]
  have hσ : ContDiff ℂ 1 fun x => x - B (A (x - y)) :=
    contDiff_id.sub ((B ∘L A).contDiff.comp (contDiff_id.sub contDiff_const))
  have hσy : y - B (A (y - y)) = y := by simp only [sub_self, map_zero, sub_zero]
  have hφy : φ y = y := by rw [hφ, hσy, hgy, map_zero, add_zero]
  have hys : y ∈ φ.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  have hyt : y ∈ φ.target := by simpa only [hφy] using φ.map_source hys
  have hyy : φ.symm y = y := ((φ.eq_symm_apply hys hyt).2 hφy).symm
  have hφs : ContDiffAt ℂ 1 φ.symm (φ y) := hΦ.to_localInverse hΦ' one_ne_zero
  have hr : ContDiffAt ℂ 1 (fun x => φ.symm (x - B (A (x - y)))) y := by
    refine ContDiffAt.comp y ?_ hσ.contDiffAt
    rwa [hσy, ← hφy]
  have hrt : Filter.Tendsto (fun x => φ.symm (x - B (A (x - y)))) (𝓝 y) (𝓝 y) := by
    have h := hr.continuousAt.tendsto
    rwa [hσy, hyy] at h
  have hσt : ∀ᶠ x in 𝓝 y, x - B (A (x - y)) ∈ φ.target :=
    hσ.continuous.continuousAt.eventually_mem (φ.open_target.mem_nhds (by rwa [hσy]))
  refine ⟨_, hr, ?_, ?_⟩
  · filter_upwards [hrt.eventually hY, hσt] with x h1 h2
    rw [h1, hgφ, φ.right_inv h2, sub_right_comm, map_sub, hAB, sub_self]
  · filter_upwards [hY, φ.open_source.mem_nhds hys] with x h1 h2 h3
    have : φ x = x - B (A (x - y)) := by rw [hφ, h1.1 h3, map_zero, add_zero]
    rw [← this, φ.left_inv h2]

end FurtherNotions.WeightFiltration
