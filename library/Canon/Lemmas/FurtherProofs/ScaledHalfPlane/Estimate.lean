/-
The estimate for Cauchy-Riemann operators on the half plane with marked points.
-/
import Canon.Lemmas.FloerAnalysis.LP.HalfPlaneWeakEstimate
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# The estimate

For a test map `v`, a weight `w` and the scale `r` the map `w √r v` has compact support, and its
derivatives in `L⁴` of the half plane have the norm of the scaled ones of `v` in `L⁴` of the marked
half plane, up to its values.  So the estimate of the half plane gives one whose constant does not
depend on the marked points.

## Main results

* `ScaledHalfPlane.eLpNorm_area`: norms for the measure of the marked points.
* `ScaledHalfPlane.exists_eLpNorm_halfPlane_le`: the estimate of the half plane.
* `ScaledHalfPlane.exists_norm_le`: the estimate for sections.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ}

section Integrability

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- A map that is continuous on the half plane and vanishes there off a compact set lies in every
space `L^p`. -/
theorem memLp_of_support {g : ℂ → E} (hg : ContinuousOn g upperHalf) {K : Set ℂ}
    (hK : IsCompact K) (h0 : ∀ z ∈ upperHalf, z ∉ K → g z = 0) :
    MemLp g p (volume.restrict upperHalf) := by
  have hKu : IsCompact (K ∩ upperHalf) := hK.inter_right isClosed_upperHalf
  obtain ⟨C, hC⟩ := hKu.exists_bound_of_continuousOn (hg.mono inter_subset_right)
  have h : MemLp g p (volume.restrict (K ∩ upperHalf)) := by
    have : IsFiniteMeasure ((volume : Measure ℂ).restrict (K ∩ upperHalf)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKu.measure_lt_top⟩
    exact MemLp.of_bound ((hg.mono inter_subset_right).aestronglyMeasurable hKu.measurableSet) C
      ((ae_restrict_mem hKu.measurableSet).mono hC)
  rw [← memLp_indicator_iff_restrict hKu.measurableSet] at h
  refine (h.restrict upperHalf).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_upperHalf] with z hz
  by_cases hzK : z ∈ K
  · exact indicator_of_mem (s := K ∩ upperHalf) ⟨hzK, hz⟩ g
  · rw [indicator_of_notMem fun h : z ∈ K ∩ upperHalf => hzK h.1, h0 z hz hzK]

/-- The norm for the measure of the marked points in terms of Lebesgue measure. -/
theorem eLpNorm_area [NormedSpace ℝ E] (hX : IsMarking X) (hw : IsWeight X C w) (g : ℂ → E) :
    eLpNorm g 4 (area X w) =
      eLpNorm (fun z => (w z * (√(scale X z))⁻¹) • g z) 4 (volume.restrict upperHalf) := by
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h4 h4', eLpNorm_eq_lintegral_rpow_enorm_toReal h4 h4',
    area, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  rw [← restrict_upperHalf_diff X]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem
    (measurableSet_upperHalf.diff X.finite_toSet.measurableSet)] with z hz
  have hr := scale_pos hX.1 (z := z) hz.2
  have hc : 0 < w z * (√(scale X z))⁻¹ :=
    mul_pos (hw.pos z hz) (inv_pos.2 (Real.sqrt_pos.2 hr))
  rw [Pi.mul_apply, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [density_eq hX.1 hz.2, Real.enorm_of_nonneg hc.le, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg hc.le (by norm_num)]
  congr 1
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, inv_pow,
    show 4 = 2 * 2 from rfl, pow_mul (√(scale X z)), Real.sq_sqrt hr.le]

end Integrability

section Turn

/-- The coordinates `s = im z`, `t = - re z` of the half plane. -/
def turn : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)))).trans
    Complex.equivRealProdCLM.symm

theorem turn_apply (x : ℝ × ℝ) : turn x = -x.2 + x.1 * Complex.I := by
  simp [turn, Complex.equivRealProdCLM_symm_apply]

theorem measurePreserving_turn : MeasurePreserving turn := by
  have h1 : MeasurePreserving (fun x : ℝ × ℝ => (-x.2, x.1)) :=
    ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).comp
      Measure.measurePreserving_swap
  exact Complex.volume_preserving_equiv_real_prod.symm.comp h1

theorem turn_preimage_upperHalf : turn ⁻¹' upperHalf = Ici (0 : ℝ) ×ˢ univ := by
  ext x
  simp [turn_apply, upperHalf]

/-- Norms over the half plane in the coordinates of `turn`. -/
theorem eLpNorm_comp_turn {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (g : ℂ → E) :
    eLpNorm (g ∘ turn) p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) =
      eLpNorm g p (volume.restrict upperHalf) := by
  have hemb : MeasurableEmbedding turn := turn.toHomeomorph.measurableEmbedding
  rw [← turn_preimage_upperHalf, ← hemb.eLpNorm_map_measure,
    (measurePreserving_turn.restrict_preimage_emb hemb _).map_eq]

/-- **The half plane estimate** for smooth maps of compact support with real edge values. -/
theorem exists_eLpNorm_halfPlane_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → Fin d → ℂ, ContDiffOn ℝ ∞ u upperHalf →
      (∃ K, IsCompact K ∧ ∀ z ∈ upperHalf, z ∉ K → u z = 0) →
      (∀ s : ℝ, u s ∈ CR.realSubspace d) →
      eLpNorm (fun z => (fderivWithin ℝ u upperHalf z 1, fderivWithin ℝ u upperHalf z Complex.I)) 4
          (volume.restrict upperHalf) ≤
        C * eLpNorm (fun z => fderivWithin ℝ u upperHalf z 1 +
          Complex.I • fderivWithin ℝ u upperHalf z Complex.I) 4 (volume.restrict upperHalf) := by
  obtain ⟨C, hC⟩ := LP.exists_eLpNorm_weakPartials_halfPlane_le (p := 4) (by norm_num)
    (by norm_num) d
  refine ⟨C, fun u hu ⟨K, hK, h0⟩ hb => ?_⟩
  set H : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ univ
  have hint : interior H = Ioi (0 : ℝ) ×ˢ univ := by
    rw [interior_prod_eq, interior_Ici, interior_univ]
  -- the derivatives
  have hd : ∀ x ∈ interior H, HasFDerivAt (u ∘ turn)
      ((fderivWithin ℝ u upperHalf (turn x)).comp (turn : ℝ × ℝ →L[ℝ] ℂ)) x := fun x hx => by
    have hx' : 0 < (turn x).im := by
      rw [hint] at hx
      simpa [turn_apply] using hx.1
    have hm : upperHalf ∈ 𝓝 (turn x) :=
      mem_interior_iff_mem_nhds.1 (by rw [interior_upperHalf]; exact hx')
    have h := (hu.differentiableOn (by simp) (turn x) hx'.le).hasFDerivWithinAt.hasFDerivAt hm
    exact h.comp x turn.hasFDerivAt
  have hcd : ContinuousOn (fderivWithin ℝ u upperHalf) upperHalf :=
    hu.continuousOn_fderivWithin uniqueDiffOn_upperHalf (by simp)
  have hz : ∀ z ∈ upperHalf, z ∉ K → fderivWithin ℝ u upperHalf z = 0 := fun z hz hzK => by
    have h : u =ᶠ[𝓝[upperHalf] z] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK)] with y hy hyK
      exact h0 y hy hyK
    rw [h.fderivWithin_eq (h0 z hz hzK),
      (hasFDerivWithinAt_const 0 z upperHalf).fderivWithin (uniqueDiffOn_upperHalf z hz)]
  have hm : ∀ e : ℂ, MemLp (fun x => fderivWithin ℝ u upperHalf (turn x) e) 4
      (volume.restrict H) := fun e => by
    have h : MemLp (fun z => fderivWithin ℝ u upperHalf z e) 4 (volume.restrict upperHalf) :=
      memLp_of_support (hcd.clm_apply continuousOn_const) hK fun z hzu hzK => by
        rw [hz z hzu hzK]
        rfl
    have := h.comp_measurePreserving
      (measurePreserving_turn.restrict_preimage measurableSet_upperHalf)
    rwa [turn_preimage_upperHalf] at this
  have hae : ∀ᵐ x ∂volume.restrict H, x ∈ interior H := by
    have h : (Ioi (0 : ℝ) ×ˢ univ : Set (ℝ × ℝ)) =ᵐ[volume] H :=
      Measure.set_prod_ae_eq Ioi_ae_eq_Ici (ae_eq_refl univ)
    rw [← Measure.restrict_congr_set h, ← hint]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hw : ∀ e, HasWeakPartial H e (u ∘ turn)
      fun x => fderivWithin ℝ u upperHalf (turn x) (turn e) := fun e => by
    have h : ContDiffOn ℝ 1 (u ∘ turn) (interior H) :=
      (hu.of_le (by simp)).comp turn.contDiff.contDiffOn fun x hx => by
        rw [← mem_preimage, turn_preimage_upperHalf]
        exact interior_subset hx
    refine (hasWeakPartial_fderiv (v := e) h).congr (ae_eq_refl _) ?_
    filter_upwards [hae] with x hx
    rw [(hd x hx).fderiv]
    rfl
  have h1 : turn (1, 0) = Complex.I := by simp [turn_apply]
  have h2 : turn (0, 1) = -1 := by simp [turn_apply]
  have key := hC (u ∘ turn) (fun x => fderivWithin ℝ u upperHalf (turn x) Complex.I)
    (fun x => fderivWithin ℝ u upperHalf (turn x) (-1)) ?_ ?_ (hm _) (hm _) (h1 ▸ hw (1, 0))
    (h2 ▸ hw (0, 1)) ?_
  · rw [← eLpNorm_comp_turn, ← eLpNorm_comp_turn]
    refine le_of_eq_of_le (eLpNorm_congr_norm_ae (.of_forall fun x => ?_)) (key.trans_eq
      (congrArg _ (eLpNorm_congr_norm_ae (.of_forall fun x => ?_))))
    · simp [Prod.norm_def, max_comm]
    · have h : fderivWithin ℝ u upperHalf (turn x) Complex.I +
          Complex.I • fderivWithin ℝ u upperHalf (turn x) (-1) =
          (-Complex.I) • (fderivWithin ℝ u upperHalf (turn x) 1 +
            Complex.I • fderivWithin ℝ u upperHalf (turn x) Complex.I) := by
        rw [map_neg, smul_neg, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
          neg_smul, add_comm]
      rw [h, norm_smul, norm_neg, Complex.norm_I, one_mul]
      rfl
  · exact hu.continuousOn.comp turn.continuous.continuousOn fun x hx => by
      rwa [← mem_preimage, turn_preimage_upperHalf]
  · have := (memLp_of_support (p := 4) hu.continuousOn hK h0).comp_measurePreserving
      (measurePreserving_turn.restrict_preimage measurableSet_upperHalf)
    rwa [turn_preimage_upperHalf] at this
  · intro t
    have := CR.mem_realSubspace.1 (hb (-t))
    simpa [turn_apply] using this

end Turn

section Estimate

/-- A weight makes smooth maps of compact support from test maps. -/
theorem IsTest.contDiffOn_weight_smul {F : ℝ → Submodule ℝ (Fin d → ℂ)} {v : ℂ → Fin d → ℂ}
    (hv : IsTest X F v) {θ : ℂ → ℝ} (hθ : IsWeight X C θ) :
    ContDiffOn ℝ ∞ (fun z => θ z • v z) upperHalf := by
  obtain ⟨K, hK, hKX, h0⟩ := hv.support
  intro z hz
  by_cases hzK : z ∈ K
  · exact (contDiffWithinAt_of_sdiff hθ.contDiffOn (hKX hzK)).smul (hv.contDiffOn z hz)
  · refine (contDiffWithinAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK)] with y hy hyK
      rw [h0 y hy hyK, smul_zero]
    · rw [h0 z hz hzK, smul_zero]

/-- The estimate for test maps. -/
theorem exists_eLpNorm_jet_le (d : ℕ) (M : ℝ) :
    ∃ C : ℝ≥0, ∀ (X : Finset ℂ) (w : ℂ → ℝ), IsMarking X → IsWeight X M w →
      ∀ v : ℂ → Fin d → ℂ, IsTest X (realBoundary d) v →
        eLpNorm (jet X v) 4 (area X w) ≤
          C * (eLpNorm (fun z => (jet X v z).2.1 + Complex.I • (jet X v z).2.2) 4 (area X w) +
            eLpNorm v 4 (area X w)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_halfPlane_le d
  refine ⟨1 + C + (2 * C + 1) * (|M| + 1).toNNReal, fun X w hX hw v hv => ?_⟩
  set r := scale X
  set L := (volume : Measure ℂ).restrict upperHalf
  set θ : ℂ → ℝ := fun z => w z * r z ^ (1 / 2 : ℝ)
  have hθ : IsWeight X (M + |1 / 2| * 1) θ := hw.mul hX ((isWeight_scale hX).rpow (1 / 2))
  set u : ℂ → Fin d → ℂ := fun z => θ z • v z
  have hu := hv.contDiffOn_weight_smul hθ
  have hder : ∀ z ∈ upperHalf \ X, ∀ e, fderivWithin ℝ u upperHalf z e =
      θ z • fderivWithin ℝ v upperHalf z e + fderivWithin ℝ θ upperHalf z e • v z :=
    fun z hz e => by
    have h := ((hθ.hasFDerivWithinAt hz).fun_smul
      (hv.contDiffOn.differentiableOn (by simp) z hz.1).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_upperHalf z hz.1)
    rw [h]
    rfl
  have hae : ∀ᵐ z ∂L, z ∈ upperHalf \ X := ae_restrict_mem_diff X
  set a : ℂ → ℝ := fun z => w z * (√(r z))⁻¹
  have ha : ∀ z ∈ upperHalf \ X, 0 < a z ∧ θ z = a z * r z := fun z hz => by
    have hr : 0 < r z := scale_pos hX.1 hz.2
    refine ⟨mul_pos (hw.pos z hz) (inv_pos.2 (Real.sqrt_pos.2 hr)), ?_⟩
    have h : (√(r z))⁻¹ * r z = √(r z) := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [mul_assoc, h, Real.sqrt_eq_rpow]
  set M' : ℝ≥0 := (|M| + 1).toNNReal
  have hM' : (M' : ℝ) = |M| + 1 := Real.coe_toNNReal _ (by positivity)
  -- the derivative of the weight
  have hslope : ∀ z ∈ upperHalf \ X, ‖fderivWithin ℝ θ upperHalf z‖ ≤ M' * a z := fun z hz => by
    have hr : 0 < r z := scale_pos hX.1 hz.2
    have h := hθ.slope z hz
    rw [(ha z hz).2] at h
    have h2 : M + |1 / 2| * 1 ≤ M' := by
      rw [hM', abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [le_abs_self M]
    have h3 : r z * ‖fderivWithin ℝ θ upperHalf z‖ ≤ r z * (M' * a z) :=
      h.trans ((mul_le_mul_of_nonneg_right h2 (mul_pos (ha z hz).1 hr).le).trans_eq (by ring))
    exact le_of_mul_le_mul_left h3 hr
  have hterm : ∀ {E : Type} [NormedAddCommGroup E] (T : ℂ → E) (κ : ℝ≥0), (∀ z ∈ upperHalf \ X,
      ‖T z‖ ≤ κ * (‖fderivWithin ℝ θ upperHalf z‖ * ‖v z‖)) →
      eLpNorm T 4 L ≤ (κ * M' : ℝ≥0) * eLpNorm v 4 (area X w) := fun T κ hT => by
    rw [eLpNorm_area hX hw, ← ENNReal.ofReal_coe_nnreal]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hae.mono fun z hz => (hT z hz).trans ?_) 4
    rw [NNReal.coe_mul, mul_assoc, norm_smul, Real.norm_of_nonneg (ha z hz).1.le,
      ← mul_assoc (M' : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hslope z hz) (norm_nonneg _))
      κ.coe_nonneg
  -- the two sides of the estimate for `u`
  set G : ℂ → (Fin d → ℂ) × (Fin d → ℂ) := fun z =>
    (fderivWithin ℝ v upperHalf z 1, fderivWithin ℝ v upperHalf z Complex.I)
  set D : ℂ → Fin d → ℂ := fun z =>
    fderivWithin ℝ v upperHalf z 1 + Complex.I • fderivWithin ℝ v upperHalf z Complex.I
  have hscale : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E),
      eLpNorm (fun z => r z • g z) 4 (area X w) = eLpNorm (fun z => θ z • g z) 4 L := fun g => by
    rw [eLpNorm_area hX hw]
    exact eLpNorm_congr_ae (hae.mono fun z hz => by
      simp only [smul_smul, (ha z hz).2]
      rfl)
  set T : ℂ → ℂ → Fin d → ℂ := fun e z => fderivWithin ℝ θ upperHalf z e • v z
  have hT : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z, ‖T e z‖ ≤ ‖fderivWithin ℝ θ upperHalf z‖ * ‖v z‖ :=
    fun e he z => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (((fderivWithin ℝ θ upperHalf z).le_opNorm e).trans
      (mul_le_of_le_one_right (norm_nonneg _) he)) (norm_nonneg _)
  have hT1 := hT 1 (by simp)
  have hTI := hT Complex.I (by simp)
  have hTc : ∀ e, ContinuousOn (T e) (upperHalf \ X) := fun e =>
    ((continuousOn_fderivWithin hθ.contDiffOn).clm_apply continuousOn_const).smul
      (hv.contDiffOn.continuousOn.mono sdiff_subset)
  have huc : ∀ e, ContinuousOn (fun z => fderivWithin ℝ u upperHalf z e) (upperHalf \ X) := fun e =>
    ((hu.continuousOn_fderivWithin uniqueDiffOn_upperHalf (by simp)).clm_apply
      continuousOn_const).mono sdiff_subset
  have hvc : ∀ e, ContinuousOn (fun z => fderivWithin ℝ v upperHalf z e) (upperHalf \ X) := fun e =>
    ((hv.contDiffOn.continuousOn_fderivWithin uniqueDiffOn_upperHalf (by simp)).clm_apply
      continuousOn_const).mono sdiff_subset
  have hDc : ContinuousOn D (upperHalf \ X) :=
    (hvc 1).add (continuousOn_const (c := Complex.I) |>.smul (hvc Complex.I))
  have h1 : eLpNorm (fun z => θ z • G z) 4 L ≤ C * (eLpNorm (fun z => θ z • D z) 4 L +
      (2 * M' : ℝ≥0) * eLpNorm v 4 (area X w)) + (1 * M' : ℝ≥0) * eLpNorm v 4 (area X w) := by
    have e1 : eLpNorm (fun z => θ z • G z) 4 L = eLpNorm ((fun z => (fderivWithin ℝ u upperHalf z 1,
        fderivWithin ℝ u upperHalf z Complex.I)) - fun z => (T 1 z, T Complex.I z)) 4 L :=
      eLpNorm_congr_ae (hae.mono fun z hz => by
        simp only [Pi.sub_apply, hder z hz, Prod.mk_sub_mk, T, add_sub_cancel_right]
        rfl)
    rw [e1]
    refine (eLpNorm_sub_le (aestronglyMeasurable_of_continuousOn ((huc _).prodMk (huc _)))
      (aestronglyMeasurable_of_continuousOn ((hTc _).prodMk (hTc _))) (by norm_num)).trans
      (add_le_add ?_ (hterm _ 1 fun z _ => ?_))
    · obtain ⟨K, hK, -, h0⟩ := hv.support
      refine (hC u hu ⟨K, hK, fun z hz hzK => by simp only [u, h0 z hz hzK, smul_zero]⟩
        fun s => Submodule.smul_mem _ _ (hv.boundary s)).trans ?_
      refine mul_le_mul_right ?_ _
      have e2 : eLpNorm (fun z => fderivWithin ℝ u upperHalf z 1 +
          Complex.I • fderivWithin ℝ u upperHalf z Complex.I) 4 L =
          eLpNorm ((fun z => θ z • D z) + fun z => T 1 z + Complex.I • T Complex.I z) 4 L :=
        eLpNorm_congr_ae (hae.mono fun z hz => by
          simp only [Pi.add_apply, hder z hz, D, T, smul_add, smul_comm Complex.I (θ z)]
          abel)
      rw [e2]
      refine (eLpNorm_add_le ?_ ?_ (by norm_num)).trans
        (add_le_add le_rfl (hterm _ 2 fun z _ => ?_))
      · exact aestronglyMeasurable_of_continuousOn (hθ.contDiffOn.continuousOn.smul hDc)
      · exact aestronglyMeasurable_of_continuousOn ((hTc 1).add
          (continuousOn_const (c := Complex.I) |>.smul (hTc Complex.I)))
      · have hI : ‖Complex.I • T Complex.I z‖ = ‖T Complex.I z‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
        refine (norm_add_le _ _).trans ?_
        rw [hI, NNReal.coe_ofNat, two_mul]
        exact add_le_add (hT1 z) (hTI z)
    · rw [NNReal.coe_one, one_mul]
      exact max_le (hT1 z) (hTI z)
  have hD : eLpNorm (fun z => (jet X v z).2.1 + Complex.I • (jet X v z).2.2) 4 (area X w) =
      eLpNorm (fun z => θ z • D z) 4 L := by
    rw [← hscale]
    exact eLpNorm_congr_ae (.of_forall fun z => by
      simp only [jet, D, r, smul_add, smul_comm Complex.I (scale X z)])
  have hm := fun {E : Type} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : ContinuousOn g (upperHalf \ X)) =>
    (aestronglyMeasurable_of_continuousOn hg).mono_ac (area_absolutelyContinuous X w)
  have h2 : eLpNorm (jet X v) 4 (area X w) ≤
      eLpNorm v 4 (area X w) + eLpNorm (fun z => r z • G z) 4 (area X w) := by
    rw [← eLpNorm_norm v, ← eLpNorm_norm fun z => r z • G z]
    refine (eLpNorm_mono_real fun z => ?_).trans (eLpNorm_add_le
      (hm (hv.contDiffOn.continuousOn.mono sdiff_subset)).norm
      (hm ((continuousOn_scale hX).smul ((hvc _).prodMk (hvc _)))).norm (by norm_num))
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  rw [hscale] at h2
  refine (h2.trans (add_le_add le_rfl h1)).trans ?_
  rw [hD]
  refine le_of_le_of_eq (le_self_add (b := eLpNorm (fun z => θ z • D z) 4 L +
    C * eLpNorm v 4 (area X w) + (2 * C + 1) * M' * eLpNorm (fun z => θ z • D z) 4 L)) ?_
  push_cast
  ring

/-- **The estimate**, with a constant that does not depend on the position of the marked points: the
norm of a section with real boundary values is bounded by its image and its values. -/
theorem exists_norm_le (d N : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Finset ℂ) (w : ℂ → ℝ), IsMarking X → X.card ≤ N → IsWeight X M w →
      ∀ B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ, GLUA.IsBoundedField (area X w) (symbol X B) →
        (∀ᵐ z ∂volume.restrict upperHalf, scale X z * ‖B z‖ ≤ M) →
        ∀ (ξ : sections X w (realBoundary d)) (f : Lp (Fin d → ℂ) 4 (area X w)),
          (f : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).1) →
          ‖ξ‖ ≤ C * (‖operator X w (realBoundary d) B ξ‖ + ‖f‖) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_jet_le d M
  refine ⟨C * (1 + |M|.toNNReal), by positivity, fun X w hX _ hw B hB hM ξ f hf => ?_⟩
  set π := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).compLpL 4 (area X w)
  have hπ : ∀ ζ, (π ζ : ℂ → Fin d → ℂ) =ᵐ[area X w] fun z => (ζ z).1 := fun ζ =>
    ContinuousLinearMap.coeFn_compLpL
      (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) ζ
  have hfπ : f = π ξ.1 := by
    ext1
    exact hf.trans (hπ ξ.1).symm
  have hop : operator X w (realBoundary d) B ξ = GLUA.pointwiseOperator (symbol X B) hB ξ.1 := by
    rw [operator, dif_pos hB]
    rfl
  rw [hfπ, hop]
  refine forall_mem_sections (F := realBoundary d)
    (p := fun ζ => ‖ζ‖ ≤ C * (1 + |M|.toNNReal) *
      (‖GLUA.pointwiseOperator (symbol X B) hB ζ‖ + ‖π ζ‖))
    (isClosed_le continuous_norm (by fun_prop)) (fun ζ v hv hζ => ?_) ξ.1 ξ.2
  have hs : (GLUA.pointwiseOperator (symbol X B) hB ζ : ℂ → Fin d → ℂ) =ᵐ[area X w]
      fun z => symbol X B z (jet X v z) :=
    (GLUA.coeFn_pointwiseOperator (symbol X B) hB ζ).trans (hζ.mono fun z hz => by
      simp only [hz])
  have hv' : (π ζ : ℂ → Fin d → ℂ) =ᵐ[area X w] v := (hπ ζ).trans (hζ.mono fun z hz => by
    simp only [hz, jet])
  have key : ‖ζ‖ₑ ≤ C * (1 + |M|.toNNReal) *
      (‖GLUA.pointwiseOperator (symbol X B) hB ζ‖ₑ + ‖π ζ‖ₑ) := by
    rw [Lp.enorm_def, Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae hζ, eLpNorm_congr_ae hv']
    set g : ℂ → Fin d → ℂ := fun z => (jet X v z).2.1 + Complex.I • (jet X v z).2.2
    set Z : ℂ → Fin d → ℂ := fun z => scale X z • B z (v z)
    have hgm : AEStronglyMeasurable g (area X w) := by
      have hm := (Lp.aestronglyMeasurable ζ).congr hζ
      exact hm.snd.fst.add (hm.snd.snd.const_smul Complex.I)
    have hZ : Z =ᵐ[area X w] (GLUA.pointwiseOperator (symbol X B) hB ζ : ℂ → Fin d → ℂ) - g := by
      filter_upwards [hs] with z hz
      rw [Pi.sub_apply, hz]
      simp [symbol, jet, g, Z, smul_comm Complex.I (scale X z)]
    have hZm : AEStronglyMeasurable Z (area X w) :=
      ((Lp.aestronglyMeasurable _).sub hgm).congr hZ.symm
    have hgZ : g =ᵐ[area X w] (GLUA.pointwiseOperator (symbol X B) hB ζ : ℂ → Fin d → ℂ) - Z := by
      filter_upwards [hZ] with z hz
      rw [Pi.sub_apply, hz, Pi.sub_apply, sub_sub_cancel]
    have hZn : eLpNorm Z 4 (area X w) ≤ |M|.toNNReal * eLpNorm v 4 (area X w) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 4
      filter_upwards [(area_absolutelyContinuous X w).ae_le hM, ae_mem_area X w] with z hz hzX
      rw [norm_smul, Real.norm_of_nonneg (scale_pos hX.1 hzX.2).le]
      refine (mul_le_mul_of_nonneg_left ((B z).le_opNorm _) (scale_pos hX.1 hzX.2).le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hz.trans (le_abs_self M)) (norm_nonneg _)
    refine (hC X w hX hw v hv).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [eLpNorm_congr_ae hgZ]
    refine (add_le_add ((eLpNorm_sub_le (Lp.aestronglyMeasurable _) hZm (by norm_num)).trans
      (add_le_add le_rfl hZn)) le_rfl).trans ?_
    refine le_of_le_of_eq (le_self_add (b := |M|.toNNReal *
      eLpNorm (GLUA.pointwiseOperator (symbol X B) hB ζ) 4 (area X w))) ?_
    ring
  have h : ‖ζ‖₊ ≤ C * (1 + |M|.toNNReal) *
      (‖GLUA.pointwiseOperator (symbol X B) hB ζ‖₊ + ‖π ζ‖₊) := by
    simp only [enorm_eq_nnnorm] at key
    exact_mod_cast key
  exact_mod_cast h

end Estimate

end ScaledHalfPlane

end
