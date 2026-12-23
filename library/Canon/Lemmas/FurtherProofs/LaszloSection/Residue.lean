/-
The residue theorem for poles of any order on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Polygon
import Canon.Lemmas.FurtherProofs.LaszloSection.Disc
import Canon.Lemmas.FurtherProofs.LaszloSection.Smoothing

/-!
# The residue theorem for poles of any order

A group acts freely on the half-plane with compact quotient.  An invariant form that is holomorphic
off the orbit of `i` has residue zero at `i`.  Two maps with the periods of two cocycles of a
representation of the group are holomorphic off the orbit.  Then the residue at `i` of the pairing
of the first map with the differential of the second is the integral over the quotient of the
pairing of the differentials of two smooth maps with the same periods.

## Main results

* `FurtherProofs.LaszloSection.IsMarkedDisc.circleIntegral_eq_zero`
* `FurtherProofs.LaszloSection.IsMarkedDisc.exists_integral_pairDensity`
-/

open Complex MeasureTheory Metric Set Filter Topology
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {r ε : ℝ} {χ : ℂ → ℝ} {z : ℂ}

/-- A smooth function that is one near a disc and zero off a larger one. -/
theorem exists_cutoff_disc (c : ℂ) (hε : 0 < ε) (hεr : ε < r) : ∃ κ : ℂ → ℂ, ContDiff ℝ ∞ κ ∧
    tsupport κ ⊆ ball c r ∧ ∀ z ∈ closedBall c ε, κ =ᶠ[𝓝 z] fun _ => 1 := by
  let β : ContDiffBump c := ⟨(2 * ε + r) / 3, (ε + 2 * r) / 3, by linarith, by linarith⟩
  refine ⟨fun z => β z, ofRealCLM.contDiff.comp β.contDiff, ?_, fun z hz => ?_⟩
  · refine Subset.trans (closure_mono fun z (hz : (β z : ℂ) ≠ 0) (hn : β z = 0) =>
      hz (by rw [hn, ofReal_zero])) ?_
    refine β.tsupport_eq.subset.trans (closedBall_subset_ball ?_)
    change (ε + 2 * r) / 3 < r
    linarith
  · filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball
      (show ε < β.rIn by change ε < (2 * ε + r) / 3; linarith) hz)] with w hw
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hw), ofReal_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)}
  {c c' : Γ → V} {P Q α β : ℂ → V} {b : V →L[ℂ] V →L[ℂ] ℂ} {κ : ℂ → ℂ}

/-- The pairing of two real linear maps of the plane after a rotation. -/
theorem pair_mul (L M : ℂ →L[ℝ] V) (w : ℂ) : b (L (w * 1)) (M (w * I)) - b (L (w * I)) (M (w * 1)) =
    ‖w‖ ^ 2 • (b (L 1) (M I) - b (L I) (M 1)) := by
  have h1 : ∀ L : ℂ →L[ℝ] V, L (w * 1) = (w.re : ℂ) • L 1 + (w.im : ℂ) • L I := fun L => by
    rw [Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul, ← map_add]
    exact congrArg L (by simp [Complex.real_smul])
  have h2 : ∀ L : ℂ →L[ℝ] V, L (w * I) = -(w.im : ℂ) • L 1 + (w.re : ℂ) • L I := fun L => by
    rw [← ofReal_neg, Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul, ← map_add]
    exact congrArg L (by apply Complex.ext <;> simp)
  simp only [h1, h2, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← normSq_eq_norm_sq,
    normSq_apply, Complex.real_smul]
  push_cast
  ring

/-- **The pairing of the differentials of two equivariant maps is an invariant density.** -/
theorem pairDensity_moebius (hP : IsAffineEquivariant ι R c P) (hQ : IsAffineEquivariant ι R c' Q)
    (hPd : ContDiffOn ℝ 1 P upperHalfPlaneSet) (hQd : ContDiffOn ℝ 1 Q upperHalfPlaneSet)
    (hb : ∀ γ x y, b (R γ x) (R γ y) = b x y) (γ : Γ) (hz : z ∈ upperHalfPlaneSet) :
    ‖deriv (moebius (ι γ)) z‖ ^ 2 • pairDensity b P Q (moebius (ι γ) z) = pairDensity b P Q z := by
  rw [pairDensity, ← pair_mul]
  simp only [fderiv_moebius_apply hP hPd γ hz, fderiv_moebius_apply hQ hQd γ hz, hb]
  rfl

namespace IsMarkedDisc

variable (hr : IsMarkedDisc ι r)
include hr

/-- The disc without its centre is off the orbit. -/
theorem sdiff_subset : ball I r \ {I} ⊆ offMarked ι := fun z hz => by
  have h1 := hr.subset (ball_subset_closedBall hz.1)
  refine ⟨h1, fun γ hγ => hz.2 ?_⟩
  have h2 := hr.eq_one γ z (ball_subset_closedBall hz.1) (by
    rw [hγ]; exact mem_closedBall_self hr.pos.le)
  rwa [h2, map_one, moebius_one h1] at hγ

/-- On the disc the changed map is a multiple of the map. -/
theorem smoothing_eqOn (hκ : Function.support κ ⊆ ball I r) (hc : c 1 = 0) :
    EqOn (smoothing ι κ c P) (fun z => (1 - κ z) • P z) (ball I r) := fun z hz => by
  have h1 := hr.subset (ball_subset_closedBall hz)
  have h2 : moebius (ι 1) z = z := by rw [map_one, moebius_one h1]
  simp only [hr.smoothing_of_mem hκ h1 (h2.symm ▸ hz), h2, inv_one, hc, sub_zero, sub_smul,
    one_smul]

/-- **The residue theorem**: invariant forms that are holomorphic off the orbit of `i` have residue
zero. -/
theorem circleIntegral_eq_zero (h : IsProperCocompact ι) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (offMarked ι))
    (hinv : ∀ γ, ∀ z ∈ offMarked ι, f (moebius (ι γ) z) * deriv (moebius (ι γ)) z = f z)
    (hε : 0 < ε) (hεr : ε < r) : ∮ z in C(I, ε), f z = 0 := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := h.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨κ, hκd, hκ, hκ1⟩ := exists_cutoff_disc I hε hεr
  have hκs := (subset_tsupport κ).trans hκ
  have hU := isOpen_upperHalfPlaneSet
  have hO := isOpen_offMarked h
  set a := smoothing ι κ 0 f with ha
  have had : ContDiffOn ℝ ∞ a upperHalfPlaneSet := hr.contDiffOn_smoothing h hκd hκ
    (hκ1 I (mem_closedBall_self hε.le)) ((hf.contDiffOn hO).restrict_scalars ℝ)
  have had1 : ContDiffOn ℝ 1 a upperHalfPlaneSet := had.of_le (by simp)
  have hainv : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      a (moebius (ι γ) z) * deriv (moebius (ι γ)) z = a z := fun γ z hz => by
    by_cases hzr : ∃ δ, moebius (ι δ) z ∈ ball I r
    · obtain ⟨δ, hδ⟩ := hzr
      have h1 : moebius (ι (δ * γ⁻¹)) (moebius (ι γ) z) = moebius (ι δ) z := by
        rw [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right]
      rw [ha, hr.smoothing_of_mem hκs (moebius_mem _ hz) (h1 ▸ hδ), hr.smoothing_of_mem hκs hz hδ,
        h1]
      simp only [Pi.zero_apply, sub_zero, smul_eq_mul]
      by_cases hzI : moebius (ι δ) z = I
      · rw [hzI, (hκ1 I (mem_closedBall_self hε.le)).self_of_nhds]
        ring
      · rw [← hinv γ z ⟨hz, fun δ' hδ' => hzI (by
          rw [hr.eq_of_mem hz hδ (by rw [hδ']; exact mem_ball_self hr.pos), hδ'])⟩]
        ring
    · push Not at hzr
      rw [ha, smoothing_of_notMem hκs hzr, smoothing_of_notMem hκs fun δ hδ => hzr (δ * γ) (by
        rwa [map_mul, moebius_mul _ _ hz]), hinv γ z ⟨hz, fun δ hδ => hzr δ (by
          rw [hδ]; exact mem_ball_self hr.pos)⟩]
  have h6 := hr.integral_eq_setIntegral h hχ (D := dzbar a)
    (((continuousOn_dz hU had1).2.mono hr.subset).integrableOn_compact
      (isCompact_closedBall I r) |>.mono_set ball_subset_closedBall)
    (fun γ z hz => sq_norm_deriv_mul_dzbar hz
      ((had1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (moebius_mem _ hz)))
      (eventually_of_mem (hU.mem_nhds hz) (hainv γ)))
    fun z hz hzr => by
      rw [(dz_congr (hr.smoothing_eventuallyEq h hκ hz hzr)).2, dzbar_eq_wirtingerBar]
      exact (wirtinger_of_differentiableAt (hf.differentiableAt (hO.mem_nhds ⟨hz, fun γ hγ =>
        hzr γ (by rw [hγ]; exact mem_ball_self hr.pos)⟩))).2
  rw [hχ.integral_dzbar_eq_zero h had1 hainv] at h6
  have h7 := integral_wirtingerBar_mul_of_punctured hε (hκd.of_le (by simp)) hκ hκ1
    (hf.mono hr.sdiff_subset)
  have h8 : ∫ z in ball I r, dzbar a z = ∫ z in ball I r, -(wirtingerBar κ z * f z) := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton I)] with z hz hzr
    have h9 := hf.differentiableAt (hO.mem_nhds (hr.sdiff_subset ⟨hzr, hz⟩))
    have h10 := (hκd.differentiable (by simp)) z
    rw [(dz_congr ((hr.smoothing_eqOn hκs rfl).eventuallyEq_of_mem (isOpen_ball.mem_nhds hzr))).2,
      dzbar_eq_wirtingerBar]
    simp only [smul_eq_mul]
    rw [(wirtinger_mul (h10.const_sub 1) (h9.restrictScalars ℝ)).2,
      (wirtinger_of_differentiableAt h9).2, mul_zero, add_zero, wirtingerBar, wirtingerBar,
      fderiv_const_sub, neg_apply, neg_apply]
    ring
  rw [h8, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [(wirtinger_of_notMem_tsupport fun h => hz (hκ h)).2, zero_mul, neg_zero],
    integral_neg] at h6
  linear_combination h7 - 2 * I * h6

/-- **The residue of a pairing** as an integral over the quotient. -/
theorem exists_integral_pairDensity [CompleteSpace V] (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) (hc' : ∀ γ δ, c' (γ * δ) = c' γ + R γ (c' δ))
    (hα : ∀ γ, ∀ z ∈ offMarked ι, α (moebius (ι γ) z) = c γ + R γ (α z))
    (hβ : ∀ γ, ∀ z ∈ offMarked ι, β (moebius (ι γ) z) = c' γ + R γ (β z))
    (hαd : DifferentiableOn ℂ α (offMarked ι)) (hβd : DifferentiableOn ℂ β (offMarked ι))
    (hb : ∀ γ x y, b (R γ x) (R γ y) = b x y) (hε : 0 < ε) (hεr : ε < r) :
    ∃ P Q : ℂ → V, IsAffineEquivariant ι R c P ∧ ContDiffOn ℝ ∞ P upperHalfPlaneSet ∧
      IsAffineEquivariant ι R c' Q ∧ ContDiffOn ℝ ∞ Q upperHalfPlaneSet ∧
      ∫ z, χ z • pairDensity b P Q z = ∮ z in C(I, ε), b (α z) (deriv β z) := by
  obtain ⟨κ, hκd, hκ, hκ1⟩ := exists_cutoff_disc I hε hεr
  have hκs := (subset_tsupport κ).trans hκ
  have hU := isOpen_upperHalfPlaneSet
  have hO := isOpen_offMarked h
  have hκI := hκ1 I (mem_closedBall_self hε.le)
  have h1 : ∀ {c : Γ → V}, (∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) → c 1 = 0 := fun hc => by
    have h1 := hc 1 1
    rw [mul_one, map_one] at h1
    exact left_eq_add.1 h1
  have hα' := hr.isAffineEquivariant_smoothing hκs hκI.self_of_nhds hc hα
  have hβ' := hr.isAffineEquivariant_smoothing hκs hκI.self_of_nhds hc' hβ
  have hs : ∀ {c : Γ → V} {α : ℂ → V}, DifferentiableOn ℂ α (offMarked ι) →
      ContDiffOn ℝ ∞ (smoothing ι κ c α) upperHalfPlaneSet := fun hα =>
    hr.contDiffOn_smoothing h hκd hκ hκI ((hα.contDiffOn hO).restrict_scalars ℝ)
  refine ⟨smoothing ι κ c α, smoothing ι κ c' β, hα', hs hαd, hβ', hs hβd, ?_⟩
  have hs1 : ∀ {c : Γ → V} {α : ℂ → V}, DifferentiableOn ℂ α (offMarked ι) →
      ContDiffOn ℝ 1 (smoothing ι κ c α) upperHalfPlaneSet := fun hα => (hs hα).of_le (by simp)
  have hv : ∀ {c : Γ → V} {α : ℂ → V}, DifferentiableOn ℂ α (offMarked ι) → ∀ v,
      ContinuousOn (fun z => fderiv ℝ (smoothing ι κ c α) z v) upperHalfPlaneSet := fun hα v =>
    ((hs1 hα).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hbc : ∀ {F G : ℂ → V}, ContinuousOn F upperHalfPlaneSet → ContinuousOn G upperHalfPlaneSet →
      ContinuousOn (fun z => b (F z) (G z)) upperHalfPlaneSet := fun hF hG =>
    (b.continuous.comp_continuousOn hF).clm_apply hG
  have hcont : ContinuousOn (pairDensity b (smoothing ι κ c α) (smoothing ι κ c' β))
      upperHalfPlaneSet := (hbc (hv hαd 1) (hv hβd I)).sub (hbc (hv hαd I) (hv hβd 1))
  rw [← setIntegral_pairDensity hε (hκd.of_le (by simp)) hκ hκ1 (hαd.mono hr.sdiff_subset)
    (hβd.mono hr.sdiff_subset), hr.integral_eq_setIntegral h hχ
    ((hcont.mono hr.subset).integrableOn_compact (isCompact_closedBall I r) |>.mono_set
      ball_subset_closedBall)
    (fun γ z hz => pairDensity_moebius hα' hβ' (hs1 hαd) (hs1 hβd) hb γ hz) fun z hz hzr => ?_]
  · refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    simp only [pairDensity, ((hr.smoothing_eqOn hκs (h1 hc)).eventuallyEq_of_mem
      (isOpen_ball.mem_nhds hz)).fderiv_eq, ((hr.smoothing_eqOn hκs (h1 hc')).eventuallyEq_of_mem
      (isOpen_ball.mem_nhds hz)).fderiv_eq]
  · have hzO := hO.mem_nhds (show z ∈ offMarked ι from ⟨hz, fun γ hγ => hzr γ (by
      rw [hγ]; exact mem_ball_self hr.pos)⟩)
    have h1 : ∀ {α : ℂ → V}, DifferentiableOn ℂ α (offMarked ι) → ∀ v,
        fderiv ℝ α z v = v • deriv α z := fun hα v =>
      congrArg (· v) ((hα.differentiableAt hzO).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [pairDensity, (hr.smoothing_eventuallyEq h hκ hz hzr).fderiv_eq,
      (hr.smoothing_eventuallyEq h hκ hz hzr).fderiv_eq, h1 hαd, h1 hαd, h1 hβd, h1 hβd]
    simp

end IsMarkedDisc

end FurtherProofs.LaszloSection
