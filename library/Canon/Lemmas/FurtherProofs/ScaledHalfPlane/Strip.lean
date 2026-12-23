/-
The half plane without the origin is a strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelDensity
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.StripCoordinate

/-!
# The strip

In the coordinate of the strip the sections of the half plane with the one marked point `0` and the
trivial weight are the sections of the strip with real boundary values, and the operators
correspond.

## Main results

* `ScaledHalfPlane.exists_stripEquiv`: the two isomorphisms.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

/-- Fields of linear maps that are inverse to each other act invertibly. -/
private theorem exists_pointwiseEquiv {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α}
    {P : α → E →L[ℝ] F} {Q : α → F →L[ℝ] E} (hP : GLUA.IsBoundedField μ P)
    (hQ : GLUA.IsBoundedField μ Q) (h : ∀ᵐ x ∂μ, ∀ v, Q x (P x v) = v)
    (h' : ∀ᵐ x ∂μ, ∀ v, P x (Q x v) = v) :
    ∃ L : Lp E 4 μ ≃L[ℝ] Lp F 4 μ, ∀ f, L f =ᵐ[μ] fun x => P x (f x) := by
  refine ⟨.equivOfInverse (GLUA.pointwiseOperator P hP) (GLUA.pointwiseOperator Q hQ)
    (fun f => ?_) (fun f => ?_), GLUA.coeFn_pointwiseOperator P hP⟩
  · refine Lp.ext ?_
    filter_upwards [GLUA.coeFn_pointwiseOperator Q hQ (GLUA.pointwiseOperator P hP f),
      GLUA.coeFn_pointwiseOperator P hP f, h] with x h1 h2 h3
    rw [h1, h2, h3]
  · refine Lp.ext ?_
    filter_upwards [GLUA.coeFn_pointwiseOperator P hP (GLUA.pointwiseOperator Q hQ f),
      GLUA.coeFn_pointwiseOperator Q hQ f, h'] with x h1 h2 h3
    rw [h1, h2, h3]

/-- Composition with a map that carries one measure into a multiple of the other. -/
private theorem exists_compMap {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : Measurable g) {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : μ.map g ≤ c • ν) :
    ∃ T : Lp E 4 ν →L[ℝ] Lp E 4 μ, ∀ f, T f =ᵐ[μ] fun x => f (g x) := by
  have hq : Measure.QuasiMeasurePreserving g μ ν :=
    ⟨hg, Measure.absolutelyContinuous_of_le_smul h⟩
  have hm (f : Lp E 4 ν) : MemLp (fun x => f (g x)) 4 μ :=
    ((Lp.memLp f).of_measure_le_smul hc h).comp_of_map hg.aemeasurable
  let T : Lp E 4 ν →ₗ[ℝ] Lp E 4 μ :=
    { toFun := fun f => (hm f).toLp
      map_add' := fun f f' => Lp.ext (by
        filter_upwards [(hm (f + f')).coeFn_toLp, (hm f).coeFn_toLp, (hm f').coeFn_toLp,
          Lp.coeFn_add (hm f).toLp (hm f').toLp, hq.ae_eq_comp (Lp.coeFn_add f f')]
          with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        exact h5)
      map_smul' := fun r f => Lp.ext (by
        filter_upwards [(hm (r • f)).coeFn_toLp, (hm f).coeFn_toLp,
          Lp.coeFn_smul r (hm f).toLp, hq.ae_eq_comp (Lp.coeFn_smul r f)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]
        exact h4) }
  refine ⟨T.mkContinuous (c ^ (1 / (4 : ℝ≥0∞)).toReal).toReal fun f => ?_,
    fun f => (hm f).coeFn_toLp⟩
  have hf := Lp.aestronglyMeasurable f
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc)
    (Lp.eLpNorm_ne_top f)) ?_
  calc eLpNorm (T f) 4 μ = eLpNorm (fun x => f (g x)) 4 μ := eLpNorm_congr_ae (hm f).coeFn_toLp
    _ = eLpNorm f 4 (μ.map g) :=
        (eLpNorm_map_measure (hf.mono_ac hq.absolutelyContinuous) hg.aemeasurable).symm
    _ ≤ eLpNorm f 4 (c • ν) := eLpNorm_mono_measure _ h
    _ = _ := eLpNorm_smul_measure_of_ne_top (by simp) _ _

private theorem quasiMeasurePreserving_stripInv : Measure.QuasiMeasurePreserving stripInv
    (area {0} fun _ => 1) (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  ⟨measurable_stripInv, Measure.absolutelyContinuous_of_le_smul map_stripInv.le⟩

private theorem quasiMeasurePreserving_stripPoint : Measure.QuasiMeasurePreserving stripPoint
    (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (area {0} fun _ => 1) :=
  ⟨contDiff_stripPoint.continuous.measurable,
    Measure.absolutelyContinuous_of_le_smul map_stripPoint.le⟩

/-- Functions on the half plane in the coordinate of the strip. -/
private theorem exists_compEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ L : Lp E 4 (area {0} fun _ => 1) ≃L[ℝ]
        Lp E 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      ∀ f, L f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x => f (stripPoint x) := by
  obtain ⟨T, hT⟩ := exists_compMap (E := E) contDiff_stripPoint.continuous.measurable
    ENNReal.ofReal_ne_top map_stripPoint.le
  obtain ⟨T', hT'⟩ := exists_compMap (E := E) measurable_stripInv ENNReal.ofReal_ne_top
    map_stripInv.le
  refine ⟨.equivOfInverse T T' (fun f => Lp.ext ?_) (fun f => Lp.ext ?_), hT⟩
  · filter_upwards [hT' (T f), quasiMeasurePreserving_stripInv.ae_eq_comp (hT f),
      ae_stripPoint_stripInv] with z h1 h2 h3
    rw [h1]
    refine h2.trans ?_
    simp [h3]
  · filter_upwards [hT (T' f), quasiMeasurePreserving_stripPoint.ae_eq_comp (hT' f),
      CR.ae_mem_strip] with x h1 h2 h3
    rw [h1]
    refine h2.trans ?_
    simp [stripInv_stripPoint h3]

/-- A field that depends continuously on the direction is bounded. -/
private theorem isBoundedField_direction {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {P : ℝ × ℝ → E →L[ℝ] F}
    (hP : ∀ v, Continuous fun y => P y v) (μ : Measure ℂ) :
    GLUA.IsBoundedField μ fun z => P (z.re / ‖z‖, z.im / ‖z‖) := by
  have h := continuous_clm_apply.2 hP
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ))
    (b := (1, 1))).exists_bound_of_continuousOn h.continuousOn
  refine .of_bound (h.comp_aestronglyMeasurable (by fun_prop)) C fun z => hC _ ?_
  have h1 := abs_le.1 (Complex.abs_re_div_norm_le_one z)
  have h2 := abs_le.1 (Complex.abs_im_div_norm_le_one z)
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

variable {d : ℕ}

/-- The change of the scaled jet from the half plane to the strip in a direction. -/
private def turn (d : ℕ) (y : ℝ × ℝ) : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ]
    (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) :=
  (ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap
    (((Real.pi * y.2) • ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ) -
        (Real.pi * y.1) • ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).prod
      ((Real.pi * y.1) • ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ) +
        (Real.pi * y.2) • ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)))

private theorem turn_apply (y : ℝ × ℝ) (v : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    turn d y v = (v.1, (Real.pi * y.2) • v.2.1 - (Real.pi * y.1) • v.2.2,
      (Real.pi * y.1) • v.2.1 + (Real.pi * y.2) • v.2.2) :=
  rfl

/-- The inverse of `turn`. -/
private def turnInv (d : ℕ) (y : ℝ × ℝ) : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ]
    (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) :=
  (ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap
    (((Real.pi⁻¹ * y.2) • ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ) +
        (Real.pi⁻¹ * y.1) • ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).prod
      ((Real.pi⁻¹ * y.2) • ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ) -
        (Real.pi⁻¹ * y.1) • ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)))

private theorem turnInv_apply (y : ℝ × ℝ) (v : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    turnInv d y v = (v.1, (Real.pi⁻¹ * y.2) • v.2.1 + (Real.pi⁻¹ * y.1) • v.2.2,
      (Real.pi⁻¹ * y.2) • v.2.2 - (Real.pi⁻¹ * y.1) • v.2.1) :=
  rfl

private theorem turnInv_turn {y : ℝ × ℝ} (hy : y.1 ^ 2 + y.2 ^ 2 = 1)
    (v : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) : turnInv d y (turn d y v) = v := by
  have hπ := Real.pi_ne_zero
  rw [turn_apply, turnInv_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · match_scalars <;> field_simp <;> linarith
  · match_scalars <;> field_simp <;> linarith

private theorem turn_turnInv {y : ℝ × ℝ} (hy : y.1 ^ 2 + y.2 ^ 2 = 1)
    (v : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) : turn d y (turnInv d y v) = v := by
  have hπ := Real.pi_ne_zero
  rw [turnInv_apply, turn_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · match_scalars <;> field_simp <;> linarith
  · match_scalars <;> field_simp <;> linarith

private theorem direction_sq {z : ℂ} (hz : z ≠ 0) : (z.re / ‖z‖) ^ 2 + (z.im / ‖z‖) ^ 2 = 1 := by
  have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

private theorem scale_zero (z : ℂ) : scale {0} z = ‖z‖ := by
  simp [scale, density]

/-- The jets correspond. -/
private theorem turn_jet {v : ℂ → Fin d → ℂ} (hv : ContDiffOn ℝ ∞ v upperHalf) {x : ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    turn d ((stripPoint x).re / ‖stripPoint x‖, (stripPoint x).im / ‖stripPoint x‖)
      (jet {0} v (stripPoint x)) = TR.classicalJet (fun x => v (stripPoint x)) x := by
  have hz := stripPoint_mem hx
  have h1 := ((hv _ hz.1).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun x => v (stripPoint x)) _ HeegaardFloer.strip x :=
    h1.comp x (hasFDerivAt_stripPoint x).hasFDerivWithinAt fun y hy => (stripPoint_mem hy).1
  have h3 (w : ℂ) : fderivWithin ℝ v upperHalf (stripPoint x) w =
      w.re • fderivWithin ℝ v upperHalf (stripPoint x) 1 +
        w.im • fderivWithin ℝ v upperHalf (stripPoint x) Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h4 : ‖stripPoint x‖ ≠ 0 := norm_ne_zero_iff.2 hz.2
  rw [turn_apply, TR.classicalJet, h2.fderivWithin (TR.uniqueDiffOn_strip x hx), jet, scale_zero]
  have h5 (a : ℝ) (w : Fin d → ℂ) :
      (Real.pi * (a / ‖stripPoint x‖)) • ‖stripPoint x‖ • w = (Real.pi * a) • w := by
    rw [smul_smul]
    congr 1
    field_simp
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine .trans ?_ (h3 _).symm
    simp [h5, sub_eq_add_neg]
  · refine .trans ?_ (h3 _).symm
    simp [h5]

/-- A smooth map of the strip with compact support and real boundary values is a test map. -/
private theorem isTest_comp_stripInv {a : ℝ × ℝ → Fin d → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hb : ∀ t k, (a (0, t) k).im = 0 ∧ (a (1, t) k).im = 0) :
    IsTest {0} (realBoundary d) fun z => if z = 0 then 0 else a (stripInv z) where
  contDiffOn z hz := by
    by_cases h : z = 0
    · obtain ⟨T, hT⟩ := hc.isCompact.isBounded.exists_norm_le
      refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      rw [h]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (Real.pi * -T))] with y hy
      by_cases h' : y = 0
      · exact if_pos h'
      · rw [if_neg h']
        by_contra h0
        have h1 := (abs_le.1 ((norm_snd_le _).trans (hT _ (subset_tsupport _ h0)))).1
        have h2 := norm_stripPoint (stripInv y)
        rw [stripPoint_stripInv h'] at h2
        rw [mem_ball_zero_iff, h2, Real.exp_lt_exp, mul_lt_mul_iff_right₀ Real.pi_pos] at hy
        linarith
    · refine ((ha.contDiffAt.comp z (contDiffAt_stripInv ⟨hz, h⟩)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      exact if_neg hy
  boundary s := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · have h1 : (s : ℂ) = stripPoint (0, Real.log (-s) / Real.pi) := by
        rw [stripPoint_left, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (neg_pos.2 h), neg_neg]
      rw [if_neg (by simpa using h.ne), h1, stripInv_stripPoint (by simp)]
      exact fun k => (hb _ k).1
    · simp
    · have h1 : (s : ℂ) = stripPoint (1, Real.log s / Real.pi) := by
        rw [stripPoint_right, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log h]
      rw [if_neg (by simpa using h.ne'), h1, stripInv_stripPoint (by simp)]
      exact fun k => (hb _ k).2
  support := by
    refine ⟨stripPoint '' (tsupport a ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      (hc.isCompact.inter_right CR.isClosed_strip).image contDiff_stripPoint.continuous, ?_,
      fun z hz hzK => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using stripPoint_mem hx.2
    · by_cases h : z = 0
      · exact if_pos h
      · rw [if_neg h]
        by_contra h'
        exact hzK ⟨stripInv z, ⟨subset_tsupport _ h', stripInv_mem hz⟩, stripPoint_stripInv h⟩

/-- The sections correspond. -/
private theorem map_sections_eq
    (L : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area {0} fun _ => 1) ≃L[ℝ]
      Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hL : ∀ f, L f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
      turn d ((stripPoint x).re / ‖stripPoint x‖, (stripPoint x).im / ‖stripPoint x‖)
        (f (stripPoint x))) :
    (sections {0} (fun _ => 1) (realBoundary d)).map (L : _ →ₗ[ℝ] _) =
      stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) 4 := by
  refine le_antisymm ?_ fun η hη => ?_
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 ?_) ((isClosed_stripBoundarySpace (by norm_num) (by norm_num)
        (fun _ => Submodule.closed_of_finiteDimensional _)
        fun _ => Submodule.closed_of_finiteDimensional _).preimage L.continuous))
    rintro ξ ⟨v, hv, h⟩
    have h1 : L ξ =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        TR.classicalJet fun x => v (stripPoint x) := by
      filter_upwards [hL ξ, quasiMeasurePreserving_stripPoint.ae_eq_comp h, CR.ae_mem_strip]
        with x h1 h2 h3
      rw [h1, ← turn_jet hv.contDiffOn h3]
      exact congrArg _ h2
    have hd : ContDiffOn ℝ 1 (fun x => v (stripPoint x)) HeegaardFloer.strip :=
      (hv.contDiffOn.comp contDiff_stripPoint.contDiffOn fun x hx => (stripPoint_mem hx).1).of_le
        (by simp)
    refine ⟨⟨?_, ?_⟩, fun x => v (stripPoint x), hd.continuousOn,
      h1.mono fun x hx => congrArg Prod.fst hx, fun t => ⟨?_, ?_⟩⟩
    · exact (TR.hasWeakPartial_classical hd (1, 0)).congr
        (h1.mono fun x hx => (congrArg Prod.fst hx).symm)
        (h1.mono fun x hx => (congrArg (fun j => j.2.1) hx).symm)
    · exact (TR.hasWeakPartial_classical hd (0, 1)).congr
        (h1.mono fun x hx => (congrArg Prod.fst hx).symm)
        (h1.mono fun x hx => (congrArg (fun j => j.2.2) hx).symm)
    · simp only [stripPoint_left]
      exact hv.boundary _
    · simp only [stripPoint_right]
      exact hv.boundary _
  · refine ⟨L.symm η, ?_, L.apply_symm_apply η⟩
    obtain ⟨a, ha, hlim⟩ := CR.exists_jets_tendsto (p := 4) (by simp) ⟨η, hη⟩
    have hm (n : ℕ) : MemLp (fun x => (a n x, fderiv ℝ (a n) x (1, 0), fderiv ℝ (a n) x (0, 1))) 4
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
      have h := (ha n).1.continuous_fderiv (by simp)
      have h' := (ha n).1.continuous
      refine Continuous.memLp_of_hasCompactSupport (by fun_prop) ((ha n).2.1.mono' fun x hx => ?_)
      by_contra hx'
      refine hx ?_
      simp [image_eq_zero_of_notMem_tsupport hx', fderiv_of_notMem_tsupport ℝ hx']
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ (Lp.memLp η)).2 hlim
    rw [Lp.toLp_coeFn] at h
    refine mem_closure_of_tendsto ((L.symm.continuous.tendsto _).comp h)
      (.of_forall fun n => Submodule.subset_span ⟨_, isTest_comp_stripInv (ha n).1 (ha n).2.1
        (ha n).2.2, ?_⟩)
    set v : ℂ → Fin d → ℂ := fun z => if z = 0 then 0 else a n (stripInv z)
    have hv := (isTest_comp_stripInv (ha n).1 (ha n).2.1 (ha n).2.2).contDiffOn
    have h1 : (fun x => L.symm ((hm n).toLp _) (stripPoint x))
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
          fun x => jet {0} v (stripPoint x) := by
      filter_upwards [hL (L.symm ((hm n).toLp _)), (hm n).coeFn_toLp, CR.ae_mem_strip]
        with x h2 h3 h4
      have h5 : EqOn (fun x => v (stripPoint x)) (a n) HeegaardFloer.strip := fun y hy =>
        (if_neg (stripPoint_mem hy).2).trans (congrArg (a n) (stripInv_stripPoint hy))
      have h6 : TR.classicalJet (fun x => v (stripPoint x)) x =
          (a n x, fderiv ℝ (a n) x (1, 0), fderiv ℝ (a n) x (0, 1)) := by
        rw [TR.classicalJet, fderivWithin_congr' h5 h4,
          ((ha n).1.differentiable (by simp) x).fderivWithin (TR.uniqueDiffOn_strip x h4)]
        exact congrArg (·, _) (h5 h4)
      rw [L.apply_symm_apply, h3, ← h6, ← turn_jet hv h4] at h2
      have h7 := congrArg (turnInv d
        ((stripPoint x).re / ‖stripPoint x‖, (stripPoint x).im / ‖stripPoint x‖)) h2
      rw [turnInv_turn (direction_sq (stripPoint_mem h4).2),
        turnInv_turn (direction_sq (stripPoint_mem h4).2)] at h7
      exact h7.symm
    filter_upwards [quasiMeasurePreserving_stripInv.ae_eq_comp h1, ae_stripPoint_stripInv]
      with z h2 h3
    simpa [h3] using h2

/-- A field that depends continuously on the direction, with such an inverse, in the coordinate of
the strip. -/
private theorem exists_directionEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : ℝ × ℝ → E →L[ℝ] F} {Q : ℝ × ℝ → F →L[ℝ] E} (hP : ∀ v, Continuous fun y => P y v)
    (hQ : ∀ v, Continuous fun y => Q y v)
    (h : ∀ y : ℝ × ℝ, y.1 ^ 2 + y.2 ^ 2 = 1 → ∀ v, Q y (P y v) = v)
    (h' : ∀ y : ℝ × ℝ, y.1 ^ 2 + y.2 ^ 2 = 1 → ∀ v, P y (Q y v) = v) :
    ∃ L : Lp E 4 (area {0} fun _ => 1) ≃L[ℝ]
        Lp F 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      ∀ f, L f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
        P ((stripPoint x).re / ‖stripPoint x‖, (stripPoint x).im / ‖stripPoint x‖)
          (f (stripPoint x)) := by
  have hne : ∀ᵐ z ∂area {0} fun _ => 1, z ≠ 0 :=
    ae_stripPoint_stripInv.mono fun z hz => hz ▸ Complex.exp_ne_zero _
  obtain ⟨L, hL⟩ := exists_pointwiseEquiv (isBoundedField_direction hP _)
    (isBoundedField_direction hQ _) (hne.mono fun z hz => h _ (direction_sq hz))
    (hne.mono fun z hz => h' _ (direction_sq hz))
  obtain ⟨T, hT⟩ := exists_compEquiv F
  exact ⟨L.trans T, fun f => (hT (L f)).trans
    (quasiMeasurePreserving_stripPoint.ae_eq_comp (hL f))⟩

private theorem symbol_zero_apply (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (z : ℂ)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    symbol {0} B z j = ‖z‖ • B z j.1 + (j.2.1 + Complex.I • j.2.2) := by
  rw [← scale_zero]
  rfl

/-- The right-hand sides in the coordinate of the strip. -/
private theorem exists_targetEquiv (d : ℕ) :
    ∃ N : Lp (Fin d → ℂ) 4 (area {0} fun _ => 1) ≃L[ℝ]
        Lp (Fin d → ℂ) 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      ∀ f, N f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
        (Real.pi * ((stripPoint x).im / ‖stripPoint x‖ +
          (stripPoint x).re / ‖stripPoint x‖ * Complex.I) : ℂ) • f (stripPoint x) := by
  have hinv (y : ℝ × ℝ) (hy : y.1 ^ 2 + y.2 ^ 2 = 1) : (Real.pi * (y.2 + y.1 * Complex.I) : ℂ) *
      ((Real.pi : ℂ)⁻¹ * (y.2 - y.1 * Complex.I)) = 1 := by
    have hy' : (y.1 ^ 2 + y.2 ^ 2 : ℂ) = 1 := by exact_mod_cast hy
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    linear_combination hy' - y.1 ^ 2 * Complex.I_sq
  have hsmul {a b : ℂ} (h : a * b = 1) (v : Fin d → ℂ) : a • b • v = v := by
    rw [smul_smul, h, one_smul]
  obtain ⟨N, hN⟩ := exists_directionEquiv
    (P := fun y => (Real.pi * (y.2 + y.1 * Complex.I) : ℂ) • .id ℝ (Fin d → ℂ))
    (Q := fun y => ((Real.pi : ℂ)⁻¹ * (y.2 - y.1 * Complex.I)) • .id ℝ (Fin d → ℂ))
    (fun v => by simp; fun_prop) (fun v => by simp; fun_prop)
    (fun y hy v => hsmul ((mul_comm _ _).trans (hinv y hy)) v) fun y hy v => hsmul (hinv y hy) v
  refine ⟨N, fun f => (hN f).trans (.of_forall fun x => ?_)⟩
  simp

/-- The two expressions correspond at a point. -/
private theorem target_symbol (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) {z : ℂ} (hz : z ≠ 0)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    (Real.pi * (z.im / ‖z‖ + z.re / ‖z‖ * Complex.I) : ℂ) • symbol {0} B z j =
      (turn d (z.re / ‖z‖, z.im / ‖z‖) j).2.1 +
        Complex.I • (turn d (z.re / ‖z‖, z.im / ‖z‖) j).2.2 +
        ((Real.pi * Complex.I * (starRingEnd ℂ) z) • B z)
          (turn d (z.re / ‖z‖, z.im / ‖z‖) j).1 := by
  have h1 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have h2 : (starRingEnd ℂ) z = z.re - z.im * Complex.I := by
    apply Complex.ext <;> simp
  ext k
  simp only [symbol_zero_apply, turn_apply, h2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, _root_.smul_apply]
  push_cast
  field_simp
  linear_combination (z.im * ‖z‖ * B z j.1 k + z.re * j.2.2 k) * Complex.I_sq

/-- **The strip.**  In the coordinate `1 + i log z / π` the half plane with the one marked point `0`
is the strip, and its spaces and operators are those of the strip. -/
theorem exists_stripEquiv (d : ℕ) :
    ∃ (M : sections {0} (fun _ => 1) (realBoundary d) ≃L[ℝ]
          stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) 4)
      (N : Lp (Fin d → ℂ) 4 (area {0} fun _ => 1) ≃L[ℝ]
          Lp (Fin d → ℂ) 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      (∀ ξ, ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), (CR.jet (M ξ) x).1 =
        (ξ.1 (Complex.exp (Real.pi * (x.2 + (1 - x.1) * Complex.I)))).1) ∧
      ∀ B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ, ContinuousOn B (upperHalf \ {0}) →
        (∃ C, ∀ z ∈ upperHalf \ {0}, ‖z‖ * ‖B z‖ ≤ C) → ∀ ξ,
        N (operator {0} (fun _ => 1) (realBoundary d) B ξ) =
          CR.crOperator (fun x => (Real.pi * Complex.I *
            (starRingEnd ℂ) (Complex.exp (Real.pi * (x.2 + (1 - x.1) * Complex.I)))) •
              B (Complex.exp (Real.pi * (x.2 + (1 - x.1) * Complex.I)))) (M ξ) := by
  obtain ⟨L, hL⟩ := exists_directionEquiv (P := turn d) (Q := turnInv d)
    (fun v => by simp only [turn_apply]; fun_prop) (fun v => by simp only [turnInv_apply]; fun_prop)
    (fun y hy => turnInv_turn hy) fun y hy => turn_turnInv hy
  obtain ⟨N, hN⟩ := exists_targetEquiv d
  refine ⟨(L.submoduleMap _).trans (.ofEq _ _ (map_sections_eq L hL)), N, fun ξ => ?_,
    fun B hB ⟨C, hC⟩ ξ => ?_⟩
  · filter_upwards [hL ξ.1] with x hx
    have h := congrArg Prod.fst hx
    exact h
  · have hmaps : MapsTo stripPoint (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (upperHalf \ {0}) :=
      fun x hx => stripPoint_mem hx
    have hcont := contDiff_stripPoint.continuous
    have hA : ContinuousOn (fun x => (Real.pi * Complex.I * (starRingEnd ℂ) (stripPoint x)) •
        B (stripPoint x)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
      (by fun_prop : Continuous fun x => Real.pi * Complex.I *
        (starRingEnd ℂ) (stripPoint x)).continuousOn.smul (hB.comp hcont.continuousOn hmaps)
    have hb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖(Real.pi * Complex.I * (starRingEnd ℂ) (stripPoint x)) • B (stripPoint x)‖ ≤ C := by
      refine ⟨Real.pi * C, fun x hx => ?_⟩
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, RCLike.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC _ (hmaps hx)) Real.pi_pos.le
    have hcr := CR.isCauchyRiemannOperator_crOperator (p := 4) hA hb
      ((L.submoduleMap _).trans (.ofEq _ _ (map_sections_eq L hL)) ξ)
    refine Lp.ext (.trans ?_ hcr.symm)
    have hBb : GLUA.IsBoundedField (area {0} fun _ => 1) (symbol {0} B) :=
      isBoundedField_symbol (C := C) ⟨by simp, by simp⟩ (by simpa using hB)
        (by simpa [scale_zero] using hC)
    rw [operator, dif_pos hBb]
    filter_upwards [hN (GLUA.pointwiseOperator (symbol {0} B) hBb ξ.1),
      quasiMeasurePreserving_stripPoint.ae_eq_comp (GLUA.coeFn_pointwiseOperator _ hBb ξ.1),
      hL ξ.1, CR.ae_mem_strip] with x h1 h2 h3 h4
    refine h1.trans ((congrArg _ h2).trans ((target_symbol B (hmaps h4).2 _).trans ?_))
    rw [← h3]
    rfl

end ScaledHalfPlane

end
