/-
Positive coordinates on a surface are straightening charts.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening

/-!
# Coordinates near a point of a surface

Two functions on a surface which are positive coordinates at a point, scaled up, are a straightening
chart there.

## Main results

* `FurtherProofs.TautFoliation.exists_isStraightening_of_coordinates`
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Positive coordinates**, scaled up, are a straightening chart. -/
theorem exists_isStraightening_of_coordinates {p : S} {F : S → ℂ} (hF0 : F p = 0)
    (hF : ContDiffAt ℝ 1 (F ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hdet : 0 < (fderiv ℝ (F ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)).det) {O : Set S}
    (hO : O ∈ 𝓝 p) :
    ∃ (r : ℝ) (Ψ : OpenPartialHomeomorph S ℂ), 0 < r ∧ IsStraightening 1 p Ψ ∧ Ψ.source ⊆ O ∧
      ∀ z ∈ Ψ.source, F z = r • Ψ z := by
  set φ := chartAt ℂ p
  set G := F ∘ φ.symm
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  set L := (fderiv ℝ G (φ p)).toContinuousLinearEquivOfDetNeZero hdet.ne'
  have hL : HasFDerivAt G (L : ℂ →L[ℝ] ℂ) (φ p) :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv (by ext; simp [L])
  set Φ := hF.toOpenPartialHomeomorph G hL one_ne_zero
  have hΦ : (Φ : ℂ → ℂ) = G := ContDiffAt.toOpenPartialHomeomorph_coe hF hL one_ne_zero
  have hpΦ : φ p ∈ Φ.source := hF.mem_toOpenPartialHomeomorph_source hL one_ne_zero
  -- the good points of the plane
  have hgood : ∀ᶠ w in 𝓝 (φ p), (w ∈ φ.target ∧ φ.symm w ∈ O) ∧ ContDiffAt ℝ 1 G w ∧
      0 < (fderiv ℝ G w).det := by
    refine ((φ.open_target.eventually_mem (φ.map_source hp)).and
      ((φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds (by rwa [φ.left_inv hp]))).and
      ((hF.eventually (by simp)).and ?_)
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hF.continuousAt_fderiv one_ne_zero)).eventually (eventually_gt_nhds hdet)
  have h0 : Φ (φ p) = 0 := by rw [hΦ]; simp [G, φ.left_inv hp, hF0]
  have h0t : (0 : ℂ) ∈ Φ.target := h0 ▸ Φ.map_source hpΦ
  have hs0 : Φ.symm 0 = φ p := by rw [← h0, Φ.left_inv hpΦ]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_target.mem_nhds h0t)
    ((Φ.continuousAt_symm h0t).preimage_mem_nhds (by rw [hs0]; exact hgood)))
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hrb : ∀ w ∈ ball (0 : ℂ) 1, r • w ∈ ball (0 : ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw
  set Ψ : OpenPartialHomeomorph S ℂ :=
    (((φ.trans Φ).symm.restrOpen (ball 0 r) isOpen_ball).symm).trans
      (Homeomorph.smulOfNeZero (r⁻¹ : ℝ) (inv_ne_zero hr.ne')).toOpenPartialHomeomorph with hΨ
  have hsc : ∀ w : ℂ, (Homeomorph.smulOfNeZero (r⁻¹ : ℝ) (inv_ne_zero hr.ne')).symm w = r • w :=
    fun w => by simp
  have hsymm : ∀ w, Ψ.symm w = φ.symm (Φ.symm (r • w)) := fun w => by simp [hΨ]
  have happ : ∀ x, Ψ x = r⁻¹ • Φ (φ x) := fun x => by simp [hΨ]
  have htgt : Ψ.target = ball 0 1 := by
    ext w
    simp only [hΨ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      mem_inter_iff, mem_univ, true_and, mem_preimage, hsc]
    refine ⟨fun h => ?_, fun h => ⟨⟨(hball (hrb w h)).1, (hball (hrb w h)).2.1.1⟩, hrb w h⟩⟩
    have h' := mem_ball_zero_iff.1 h.2
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h'
    exact mem_ball_zero_iff.2 ((mul_lt_iff_lt_one_right hr).1 h')
  have hsrc : ∀ x ∈ Ψ.source, ∃ w ∈ ball (0 : ℂ) 1, Ψ.symm w = x := fun x hx =>
    ⟨Ψ x, htgt ▸ Ψ.map_source hx, Ψ.left_inv hx⟩
  have hφs : ∀ w ∈ ball (0 : ℂ) 1, (φ ∘ Ψ.symm) w = Φ.symm (r • w) := fun w hw => by
    rw [Function.comp_apply, hsymm, φ.right_inv (hball (hrb w hw)).2.1.1]
  have hinv : ∀ w ∈ ball (0 : ℂ) r, ContDiffAt ℝ 1 Φ.symm w ∧ 0 < (fderiv ℝ Φ.symm w).det :=
    fun w hw => by
      obtain ⟨hw1, -, hw2, hw3⟩ := hball hw
      set L' := (fderiv ℝ G (Φ.symm w)).toContinuousLinearEquivOfDetNeZero hw3.ne'
      have hL' : HasFDerivAt Φ (L' : ℂ →L[ℝ] ℂ) (Φ.symm w) := by
        rw [hΦ]
        exact (hw2.differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv (by ext; simp [L'])
      refine ⟨Φ.contDiffAt_symm hw1 hL' (hΦ ▸ hw2), ?_⟩
      rw [(Φ.hasFDerivAt_symm hw1 hL').fderiv, ContinuousLinearEquiv.det_coe_symm, inv_pos]
      exact hw3
  have hpt : Ψ.symm 0 = p := by rw [hsymm, smul_zero, hs0, φ.left_inv hp]
  have h0' : (0 : ℂ) ∈ Ψ.target := htgt ▸ mem_ball_self one_pos
  have hxφ : ∀ x ∈ Ψ.source, x ∈ φ.source ∧ φ x ∈ Φ.source ∧ x ∈ O ∧ ContDiffAt ℝ 1 G (φ x) :=
    fun x hx => by
      obtain ⟨w, hw, rfl⟩ := hsrc x hx
      obtain ⟨h1, ⟨h2, h3⟩, h4, -⟩ := hball (hrb w hw)
      rw [hsymm, φ.right_inv h2]
      exact ⟨φ.map_target h2, Φ.map_target h1, h3, h4⟩
  refine ⟨r, Ψ, hr, ⟨htgt, hpt ▸ Ψ.map_target h0', by rw [happ, h0, smul_zero],
    fun x hx => (hxφ x hx).1, ?_, ?_, fun w hw => ?_⟩, fun x hx => (hxφ x hx).2.2.1, fun x hx => ?_⟩
  · refine (ContDiffOn.congr (f := fun w : ℂ => Φ.symm (r • w)) (fun w hw => ?_) hφs)
    exact ((hinv _ (hrb w hw)).1.comp w (contDiffAt_id.const_smul r)).contDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : Ψ ∘ φ.symm =ᶠ[𝓝 (φ x)] fun w => r⁻¹ • G w := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source (hxφ x hx).1)] with w hw
      rw [Function.comp_apply, happ, φ.right_inv hw, hΦ]
    exact ((hxφ x hx).2.2.2.const_smul r⁻¹ |>.congr_of_eventuallyEq h1).contDiffWithinAt
  · have hd := (((hinv _ (hrb w hw)).1.differentiableAt one_ne_zero).hasFDerivAt).comp w
      ((r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt)
    have hd' := hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hw) hφs)
    rw [hd'.fderiv]
    have : ((fderiv ℝ Φ.symm (r • w)).comp (r • ContinuousLinearMap.id ℝ ℂ)).det =
        (fderiv ℝ Φ.symm (r • w)).det * r ^ Module.finrank ℝ ℂ := by
      change LinearMap.det ((fderiv ℝ Φ.symm (r • w) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (r • LinearMap.id)) = _
      rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact (mul_pos (hinv _ (hrb w hw)).2 (by positivity)).trans_eq this.symm
  · rw [happ, smul_inv_smul₀ hr.ne', hΦ]
    simp [G, φ.left_inv (hxφ x hx).1]

end FurtherProofs.TautFoliation

end
