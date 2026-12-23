/-
Curves on half annuli in affine coordinates.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitEnergy

/-!
# Affine coordinates of the half plane

A curve on a part of the half plane may be read in other affine coordinates, with its covectors
scaled.  Its energy does not change, and it is near the same cylinders.

## Main results

* `KnotContact.Compactness.IsBoundedCurve.comp_affine`: bounded curves in affine coordinates.
* `KnotContact.Compactness.Target.energy_comp_affine`: their energy.
* `KnotContact.Compactness.IsSetting.isNearTranslate_comp_affine`: cylinders near them.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {D : Set ℂ} {u : ℂ → Phase} {a b s : ℝ}

theorem frontier_upperHalf : frontier upperHalf = {z | z.im = 0} :=
  Complex.frontier_setOfPred_le_im 0

theorem isClosed_upperHalf : IsClosed upperHalf :=
  isClosed_le continuous_const Complex.continuous_im

theorem upperHalf_subset_closure : upperHalf ⊆ closure (interior upperHalf) := by
  rw [upperHalf, Complex.interior_setOfPred_le_im, Complex.closure_setOfPred_lt_im]

/-- Real affine maps keep the half plane. -/
theorem im_affine (b a : ℝ) (z : ℂ) : (b + a * z).im = a * z.im := by
  simp

/-- Real affine maps with a positive coefficient map the half plane onto itself. -/
theorem exists_affine_eq (ha : 0 < a) (b : ℝ) {z : ℂ} (hz : z ∈ upperHalf) :
    ∃ w ∈ upperHalf, b + a * w = z := by
  refine ⟨(a⁻¹ : ℝ) * (z - b), ?_, ?_⟩
  · show 0 ≤ ((a⁻¹ : ℝ) * (z - b) : ℂ).im
    rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact mul_nonneg (inv_nonneg.2 ha.le) hz
  · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul,
      add_sub_cancel]

/-- **A bounded curve in affine coordinates**, with its covectors scaled. -/
theorem IsBoundedCurve.comp_affine (hu : IsBoundedCurve T L R upperHalf D u) (h : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hT : T ∈ 𝒯) (ha : 0 < a) (b : ℝ) (hs : 0 < s) :
    IsBoundedCurve (T.scale s⁻¹) L R upperHalf ((fun z : ℂ => b + a * z) ⁻¹' D)
      fun z => scaleFibre s (u (b + a * z)) := by
  refine (hu.comp (h := fun z : ℂ => b + a * z) (h.apply_apply T hT)
    (fun z (hz : z ∈ upperHalf) => uniqueDiffWithinAt_upper hz) (hu.isOpen.preimage (by fun_prop))
      (by fun_prop) (fun z hz => ⟨hz.1, ?_⟩) fun z hz => ⟨hz.1, ?_⟩).scale
        (fun _ => uniqueDiffWithinAt_upper) hs fun x hx => hL.scale_mem x hx s hs
  · exact (mul_nonneg ha.le hz.2).trans_eq (im_affine b a z).symm
  · rw [frontier_upperHalf] at hz ⊢
    exact (im_affine b a z).trans (by rw [hz.2, mul_zero])

/-- The energy in affine coordinates. -/
theorem Target.energy_comp_affine (h : IsFamily 𝒯) (hT : T ∈ 𝒯)
    (hu : IsCurve T.acs L upperHalf D u) (ha : 0 < a) (b : ℝ) (hs : 0 < s) :
    (T.scale s⁻¹).energy upperHalf ((fun z : ℂ => b + a * z) ⁻¹' D)
      (fun z => scaleFibre s (u (b + a * z))) = T.energy upperHalf D u := by
  have ho : IsOpen ((fun z : ℂ => b + a * z) ⁻¹' D) := hu.isOpen.preimage (by fun_prop)
  have hm : (fun z : ℂ => b + a * z) '' ((fun z : ℂ => b + a * z) ⁻¹' D ∩ upperHalf) =
      D ∩ upperHalf := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, (mul_nonneg ha.le hw.2).trans_eq (im_affine b a w).symm⟩
    · intro hz
      obtain ⟨w, hw, rfl⟩ := exists_affine_eq ha b hz.2
      exact ⟨w, ⟨hz.1, hw⟩, rfl⟩
  have hi : Function.Injective fun z : ℂ => b + a * z := fun z w hzw =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (add_left_cancel hzw)
  have h1 := T.energy_scale ((h.contDiffOn_weight T hT).differentiableOn (by simp))
    (fun _ => uniqueDiffWithinAt_upper) isClosed_upperHalf.measurableSet hs ho
    (u := u ∘ fun z : ℂ => b + a * z) fun z hz => hu.mapsTo (hm ▸ mem_image_of_mem _ hz)
  exact h1.trans (T.energy_comp hu.contDiffOn hu.isOpen (fun _ => uniqueDiffWithinAt_upper)
    isClosed_upperHalf.measurableSet ho (by fun_prop) hi.injOn hm)

/-- Cylinders near a curve in affine coordinates. -/
theorem IsSetting.isNearTranslate_comp_affine (h : IsSetting 𝒯 L R V) (ha : 0 < a) (hs : 0 < s)
    {i : ι} {η x r r' : ℝ} (hr : 0 < r) :
    IsNearTranslate (V.map i) η (fun z => scaleFibre s (u (b + a * z))) x r r' ↔
      IsNearTranslate (V.map i) η u (b + a * x) (a * r) (a * r') := by
  obtain ⟨κ, hκ⟩ := h.map_mul i
  have hn : ∀ w : ℂ, ‖b + a * w - (b + a * x : ℝ)‖ = a * ‖w - x‖ := fun w => by
    rw [Complex.ofReal_add, Complex.ofReal_mul, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Complex.norm_of_nonneg ha.le]
  have key : ∀ w ∈ upperHalf, r ≤ ‖w - x‖ → ∀ τ : ℝ,
      relDist (scaleFibre s (u (b + a * w))) (scaleFibre (s * τ * a ^ κ) (V.map i (w - x))) =
        relDist (u (b + a * w)) (scaleFibre τ (V.map i (b + a * w - (b + a * x : ℝ)))) := by
    intro w hw hwr τ
    rw [Complex.ofReal_add, Complex.ofReal_mul, add_sub_add_left_eq_sub, ← mul_sub,
      hκ a ha (w - x) (by simpa [upperHalf] using hw) (norm_pos_iff.1 (hr.trans_le hwr)),
      scaleFibre_scaleFibre, mul_assoc, ← scaleFibre_scaleFibre, relDist_scaleFibre hs]
  constructor
  · rintro ⟨σ, hσ, H⟩
    refine ⟨s⁻¹ * σ * (a ^ κ)⁻¹, by positivity, fun z hz h1 h2 => ?_⟩
    obtain ⟨w, hw, rfl⟩ := exists_affine_eq ha b hz
    rw [hn] at h1 h2
    rw [← key w hw (le_of_mul_le_mul_left h1 ha)]
    convert H w hw (le_of_mul_le_mul_left h1 ha) (le_of_mul_le_mul_left h2 ha) using 3
    have := Real.rpow_pos_of_pos ha κ
    field_simp
  · rintro ⟨τ, hτ, H⟩
    refine ⟨s * τ * a ^ κ, by positivity, fun w hw h1 h2 => ?_⟩
    rw [key w hw h1]
    refine H _ ((mul_nonneg ha.le hw).trans_eq (im_affine b a w).symm) ?_ ?_ <;> rw [hn] <;> gcongr

end KnotContact.Compactness
