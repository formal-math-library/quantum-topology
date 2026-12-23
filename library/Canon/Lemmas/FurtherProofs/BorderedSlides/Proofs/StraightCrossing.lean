/-
Straightening charts from the crossing charts of a system of curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Stage

/-!
# Crossing charts straighten crossings

The crossing charts of a system of curves on a Riemann surface are positive charts onto the plane
in which the curves are the axes.  Shrunk to a disc they are straightening charts, with the same
quarters.

## Main results

* `FurtherProofs.BorderedNice.exists_straightening_crossingChart`.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3 FloerAnalysis
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Sutured.Nice (Frame)
open Sutured.Nice.Frame (toPlane)

noncomputable section

namespace FurtherProofs.BorderedNice

/-- The preferred charts are positive. -/
theorem isPositiveChart_chartAt {M : Type*} (F : Frame M) (p : F.Closed) :
    IsPositiveChart F.orientation (chartAt (EuclideanSpace ℝ (Fin 2)) p) := by
  refine ⟨IsManifold.chart_mem_maximalAtlas p, fun z hz => ?_⟩
  refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [Canon.differential, mfderiv_chartAt_eq_tangentCoordChange hz]
  exact F.det_tangentCoordChange_pos hz

/-- The norm in the plane is that of the complex numbers. -/
theorem norm_toPlane (z : ℂ) : ‖toPlane z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

/-- The coordinates in the plane are the real and the imaginary part. -/
theorem toPlane_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    (toPlane.symm v).re = v 0 ∧ (toPlane.symm v).im = v 1 := by
  have h : (v : Fin 2 → ℝ) = _ :=
    (congrArg _ (toPlane.apply_symm_apply v)).symm.trans (Complex.orthonormalBasisOneI_repr_apply _)
  exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩

/-- The middle of a quadrant has the signs of the quarter with its number. -/
theorem quadrant_eq (j : ZMod 4) : quadrant j 0 = (-1 : ℝ) ^ ((j.val + 1) / 2) ∧
    quadrant j 1 = (-1 : ℝ) ^ (j.val / 2) := by
  rcases quarter_cases j with rfl | rfl | rfl | rfl
  · exact ⟨by simp [quadrant], by simp [quadrant]⟩
  · exact ⟨show (-1 : ℝ) = (-1) ^ 1 by norm_num, show (1 : ℝ) = (-1) ^ 0 by norm_num⟩
  · exact ⟨show (-1 : ℝ) = (-1) ^ 1 by norm_num, show (-1 : ℝ) = (-1) ^ 1 by norm_num⟩
  · exact ⟨show (1 : ℝ) = (-1) ^ 2 by norm_num, show (-1 : ℝ) = (-1) ^ 1 by norm_num⟩

/-- **A crossing chart of a system of curves straightens the crossing**: shrunk to a disc it is a
positive chart in which the curves are the axes and the quarters those of the chart. -/
theorem exists_straightening_crossingChart {M : Type*} {F : Frame M} {m k : ℕ}
    {S : CurveSystem F.Closed m k} {p : F.Closed} (c : S.CrossingChart F.orientation p) :
    ∃ Ψ : OpenPartialHomeomorph F.Closed ℂ, IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ S.alphaUnion ↔ (Ψ z).im = 0) ∧ (z ∈ S.betaUnion ↔ (Ψ z).re = 0)) ∧
      ∀ j : ZMod 4, ∀ z ∈ cornerSet (CornerChart.onUniv Ψ) j,
        z ∈ c.chart.source ∧ c.chart z ∈ openQuadrant j := by
  set e₀ := chartAt (EuclideanSpace ℝ (Fin 2)) p
  have hpos := isPositiveChart_chartAt F p
  have hmem : c.chart.symm ⁻¹' e₀.source ∈ 𝓝 0 :=
    c.continuous_symm.continuousAt.preimage_mem_nhds
      (e₀.open_source.mem_nhds (c.symm_zero.symm ▸ mem_chart_source _ p))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hmem
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  -- the shrunk chart
  set Φ : OpenPartialHomeomorph F.Closed ℂ := c.chart.transHomeomorph toPlane.symm.toHomeomorph
  have hΦt : Φ.target = univ := by simp [Φ, c.target_eq]
  set Ψ : OpenPartialHomeomorph F.Closed ℂ :=
    ((Φ.symm.restrOpen (ball 0 ε) isOpen_ball).symm).transHomeomorph
      (Homeomorph.mulLeft₀ ((ε : ℂ)⁻¹) (inv_ne_zero hεC)) with hΨ
  have hs : ∀ z, Ψ.symm z = c.chart.symm (toPlane ((ε : ℂ) * z)) := fun z => by
    simp [hΨ, Φ]
  have hv : ∀ z, Ψ z = (ε : ℂ)⁻¹ * toPlane.symm (c.chart z) := fun z => by
    simp [hΨ, Φ]
  have hscale : ∀ z : ℂ, ‖z‖ < 1 ↔ ‖(ε : ℂ) * z‖ < ε := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, mul_lt_iff_lt_one_right hε]
  have ht : Ψ.target = ball 0 1 := by
    ext z
    simp [hΨ, hΦt, hscale z]
  have hin : ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm z ∈ e₀.source := fun z hz => by
    rw [hs]
    refine hεs (mem_ball_zero_iff.2 ?_)
    rw [norm_toPlane]
    exact (hscale z).1 (mem_ball_zero_iff.1 hz)
  have hsrc : ∀ z ∈ Ψ.source, z ∈ c.chart.source ∧ z ∈ e₀.source ∧ Ψ z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hz' := ht ▸ Ψ.map_source hz
    refine ⟨?_, Ψ.left_inv hz ▸ hin _ hz', hz'⟩
    rw [← Ψ.left_inv hz, hs]
    exact c.symm_mem_source _
  have h0 : Ψ.symm 0 = p := by rw [hs, mul_zero, map_zero, c.symm_zero]
  have h0t : (0 : ℂ) ∈ Ψ.target := ht ▸ mem_ball_self one_pos
  have hax : ∀ z ∈ Ψ.source, (Ψ z).re = ε⁻¹ * c.chart z 0 ∧ (Ψ z).im = ε⁻¹ * c.chart z 1 := by
    intro z _
    rw [hv, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      (toPlane_symm_apply _).1, (toPlane_symm_apply _).2]
    exact ⟨rfl, rfl⟩
  -- the change of coordinates
  set κ := chartAt ℂ p
  have hκ : ∀ z, e₀ z = toPlane (κ z) := fun z => rfl
  have hTc : ∀ v, c.chart.symm v ∈ e₀.source → ContDiffAt ℝ ∞ (e₀ ∘ c.chart.symm) v ∧
      0 < (fderiv ℝ (e₀ ∘ c.chart.symm) v).det := fun v hv' => by
    refine ⟨contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas hpos.1 hv')
      (contMDiffAt_symm_of_mem_maximalAtlas c.isPositive.1 (c.mem_target v))), ?_⟩
    have h := (c.isPositive.det_pos hpos ⟨c.symm_mem_source v, hv'⟩).2
    rwa [c.chart.right_inv (c.mem_target v)] at h
  have hT : κ ∘ Ψ.symm = toPlane.symm ∘ (e₀ ∘ c.chart.symm) ∘ toPlane ∘ ((ε : ℂ) * ·) := by
    ext1 z
    simp [hs, hκ]
  have hT' : Ψ ∘ κ.symm =
      ((ε : ℂ)⁻¹ * ·) ∘ toPlane.symm ∘ (c.chart ∘ e₀.symm) ∘ toPlane := by
    ext1 z
    have : e₀.symm (toPlane z) = κ.symm z := by
      show κ.symm (toPlane.symm (toPlane z)) = _
      simp
    simp [hv, this]
  refine ⟨Ψ, ⟨ht, h0 ▸ Ψ.map_target h0t, ?_, fun z hz => (hsrc z hz).2.1, ?_, ?_, ?_⟩,
    fun z hz => ?_, ?_⟩
  · rw [← h0]; exact Ψ.right_inv h0t
  · intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    rw [hT]
    refine toPlane.symm.contDiff.contDiffAt.comp z (ContDiffAt.comp z ?_
      (toPlane.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    exact (hTc _ (hs z ▸ hin z hz)).1.of_le (by exact_mod_cast le_top)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzc, hz₀, -⟩ := hsrc z hz
    refine ContDiffAt.contDiffWithinAt ?_
    rw [hT']
    refine (contDiff_const.mul contDiff_id).contDiffAt.comp _ (toPlane.symm.contDiff.contDiffAt.comp
      _ (ContDiffAt.comp _ ?_ toPlane.contDiff.contDiffAt))
    refine (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ ?_
      (contMDiffAt_symm_of_mem_maximalAtlas hpos.1 (e₀.map_source hz₀)))).of_le
        (by exact_mod_cast le_top)
    rw [e₀.left_inv hz₀]
    exact contMDiffAt_of_mem_maximalAtlas c.isPositive.1 hzc
  · intro z hz
    obtain ⟨hd, hdet⟩ := hTc _ (hs z ▸ hin z hz)
    have hm : HasFDerivAt ((ε : ℂ) * ·) (ε • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).const_smul ε).congr_of_eventuallyEq
        (.of_forall fun y => (Complex.real_smul).symm)
    have h := toPlane.symm.hasFDerivAt.comp z ((hd.differentiableAt (by simp)).hasFDerivAt.comp z
      (toPlane.hasFDerivAt.comp z hm))
    set A := fderiv ℝ (e₀ ∘ c.chart.symm) (toPlane ((ε : ℂ) * z))
    rw [hT, h.fderiv]
    show 0 < LinearMap.det (toPlane.symm.toLinearMap ∘ₗ A.toLinearMap ∘ₗ
      toPlane.toLinearMap ∘ₗ (ε • LinearMap.id))
    rw [LinearMap.comp_smul, LinearMap.comp_id, LinearMap.comp_smul, LinearMap.comp_smul,
      LinearMap.det_smul]
    refine mul_pos (pow_pos hε _) ?_
    exact (LinearMap.det_conj A.toLinearMap toPlane.symm.toLinearEquiv).symm ▸ hdet
  · rw [(hax z hz).1, (hax z hz).2, c.alpha_iff z (hsrc z hz).1, c.beta_iff z (hsrc z hz).1]
    simp [hε.ne']
  · rintro j _ ⟨u, hu, rfl⟩
    obtain ⟨hn, hre, him⟩ := (mem_sector_iff j u).1 hu
    show Ψ.symm u ∈ _ ∧ c.chart (Ψ.symm u) ∈ _
    rw [hs]
    refine ⟨c.symm_mem_source _, ?_⟩
    rw [c.chart.right_inv (c.mem_target _)]
    obtain ⟨h1, h2⟩ := toPlane_symm_apply (toPlane ((ε : ℂ) * u))
    rw [toPlane.symm_apply_apply] at h1 h2
    rw [Complex.re_ofReal_mul] at h1
    rw [Complex.im_ofReal_mul] at h2
    obtain ⟨hq0, hq1⟩ := quadrant_eq j
    refine ⟨?_, ?_⟩
    · rw [← h1, hq0]
      nlinarith [mul_pos hε hre]
    · rw [← h2, hq1]
      nlinarith [mul_pos hε him]

end FurtherProofs.BorderedNice
