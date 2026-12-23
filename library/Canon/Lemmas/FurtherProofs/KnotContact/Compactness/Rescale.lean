/-
Curves on the plane and the half plane in affine coordinates.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise

/-!
# Curves in affine coordinates

Dilations keep the plane and the closed half plane.  A bounded curve read in affine coordinates,
with its covectors scaled, is a bounded curve for the scaled target; its gradient is multiplied by
the scale, and its energy does not change.

## Main results

* `KnotContact.Compactness.IsBoundedCurve.rescale`: bounded curves in affine coordinates.
* `KnotContact.Compactness.Target.energy_rescale`: their energy.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {L : Set Phase} {S : Set ℂ}

/-- The plane and the closed half plane are closed and convex. -/
theorem isClosed_convex_uniqueDiffOn (hS : S = univ ∨ S = upperHalf) :
    IsClosed S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S := by
  rcases hS with rfl | rfl
  · exact ⟨isClosed_univ, convex_univ, uniqueDiffOn_univ⟩
  · exact ⟨isClosed_le continuous_const Complex.continuous_im, convex_halfSpace_im_ge 0,
      uniqueDiffOn_upperHalf⟩

/-- Dilations keep the plane and the closed half plane. -/
theorem preimage_dilation (hS : S = univ ∨ S = upperHalf) {ρ : ℝ} (hρ : 0 < ρ) :
    (fun z : ℂ => (ρ : ℂ) * z) ⁻¹' S = S := by
  rcases hS with rfl | rfl
  · rfl
  · ext z
    simp [upperHalf, mul_nonneg_iff_of_pos_left hρ]

/-- A dilation of the plane. -/
def dilation (ρ : ℝ) (hρ : ρ ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 ρ hρ)

theorem dilation_apply {ρ : ℝ} (hρ : ρ ≠ 0) (z : ℂ) : dilation ρ hρ z = ρ * z :=
  Complex.real_smul

/-- A continuous map that carries one closed domain to another one sends edges to edges. -/
theorem mapsTo_frontier {f : ℂ → ℂ} (hf : Continuous f) {B S' : Set ℂ} (hB : IsOpen B)
    (h : ∀ ζ ∈ B, (f ζ ∈ S ↔ ζ ∈ S')) : MapsTo f (B ∩ frontier S') (frontier S) := by
  intro ζ hζ
  rw [frontier_eq_closure_inter_closure] at hζ ⊢
  exact ⟨map_mem_closure hf (hB.inter_closure ⟨hζ.1, hζ.2.1⟩) fun y hy => (h y hy.1).2 hy.2,
    map_mem_closure hf (hB.inter_closure ⟨hζ.1, hζ.2.2⟩) fun y hy => fun hy' =>
      hy.2 ((h y hy.1).1 hy')⟩

/-- **Curves in other coordinates**: after an affine change of the domain and a translation they are
curves for the translated target. -/
theorem IsBoundedCurve.rescale (hL : IsLagrangianCone L) {T : Target}
    (hT : ∀ x ∈ punctured, ∀ v, T.acs x (T.acs x v) = -v) {S' : Set ℂ} (hS' : UniqueDiffOn ℝ S')
    {R : ℝ} {D : Set ℂ} {u : ℂ → Phase} (hu : IsBoundedCurve T L R S D u) {b : ℂ} {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) {B : Set ℂ} (hB : IsOpen B)
    (hm : ∀ y ∈ B, b + ρ * y ∈ D ∧ (b + ρ * y ∈ S ↔ y ∈ S')) :
    IsBoundedCurve (T.scale s⁻¹) L R S' B (fun ζ => scaleFibre s (u (b + ρ * ζ))) ∧
      ∀ y ∈ B ∩ S', gradientSize S' (fun ζ => scaleFibre s (u (b + ρ * ζ))) y =
        ρ * gradientSize S u (b + ρ * y) := by
  have hd : DifferentiableOn ℂ (fun ζ : ℂ => b + ρ * ζ) B := by fun_prop
  have hm' : MapsTo (fun ζ : ℂ => b + ρ * ζ) (B ∩ S') (D ∩ S) := fun y hy =>
    ⟨(hm y hy.1).1, (hm y hy.1).2.2 hy.2⟩
  refine ⟨(hu.comp hT hS' hB hd hm' fun y hy => ⟨(hm y hy.1).1, mapsTo_frontier (by fun_prop) hB
    (fun y hy => (hm y hy).2) hy⟩).scale hS' hs fun x hx => hL.scale_mem x hx _ hs,
      fun y hy => ?_⟩
  have h2 := gradientSize_comp hu.contDiffOn hu.isOpen hS' hB hd hm' hy
  have h3 : deriv (fun ζ : ℂ => b + ρ * ζ) y = ρ := by simp
  rw [h3, Complex.norm_real, Real.norm_of_nonneg hρ.le] at h2
  rw [gradientSize_scale hS' hs hy.2]
  exact h2

/-- **The energy in other coordinates.** -/
theorem Target.energy_rescale {T : Target} (hT : DifferentiableOn ℝ T.weight punctured)
    {S' : Set ℂ} (hS' : UniqueDiffOn ℝ S') (hm' : MeasurableSet S') {D : Set ℂ} {u : ℂ → Phase}
    (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hu' : MapsTo u (D ∩ S) punctured) {b : ℂ} {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) {B : Set ℂ} (hB : IsOpen B)
    (hm : ∀ y ∈ B, b + ρ * y ∈ D ∧ (b + ρ * y ∈ S ↔ y ∈ S')) :
    (T.scale s⁻¹).energy S' B (fun ζ => scaleFibre s (u (b + ρ * ζ))) =
      T.energy S ((fun ζ : ℂ => b + ρ * ζ) '' B) u := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  rw [T.energy_scale hT hS' hm' hs hB fun y hy => hu' ⟨(hm y hy.1).1, (hm y hy.1).2.2 hy.2⟩]
  refine T.energy_comp (h := fun ζ : ℂ => b + ρ * ζ)
    (hu.mono (inter_subset_inter_left S (image_subset_iff.2 fun y hy => (hm y hy).1))) ?_ hS' hm' hB
      (by fun_prop) (fun x _ y _ hxy => mul_left_cancel₀ hρ' (add_left_cancel hxy)) ?_
  · exact ((Homeomorph.mulLeft₀ (ρ : ℂ) hρ').trans (Homeomorph.addLeft b)).isOpenMap B hB
  · ext y
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨mem_image_of_mem _ hζ.1, (hm ζ hζ.1).2.2 hζ.2⟩
    · rintro ⟨⟨ζ, hζ, rfl⟩, h⟩
      exact ⟨ζ, ⟨hζ, (hm ζ hζ).2.1 h⟩, rfl⟩

end KnotContact.Compactness
