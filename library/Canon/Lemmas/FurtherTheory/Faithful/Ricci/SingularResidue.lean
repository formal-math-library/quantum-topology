/-
The residue theorem on a closed quotient of the half-plane, for forms with a singular `∂̄`.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Residue
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Integral

/-!
# The residue theorem for singular densities

An invariant form of type `(1, 0)` with simple poles at the translates of finitely many points, in
the sense that the products with the distances have limits there: the integral of its `∂̄`, which
may have integrable singularities, over the quotient is `-π` times the sum of the limits.

## Main result

* `FurtherTheory.Faithful.IsCutoff.integral_eq_neg_sum_of_tendsto`
-/

open Complex MeasureTheory Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {F : Finset ℂ}

/-- A locally integrable function on the half-plane times a cut-off is integrable. -/
theorem integrable_smul_of_locallyIntegrableOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℂ → V} (hf : LocallyIntegrableOn f upperHalfPlaneSet) {c : ℂ → ℝ} (hc : Continuous c)
    (hcc : HasCompactSupport c) (hcU : tsupport c ⊆ upperHalfPlaneSet) :
    Integrable fun z => c z • f z := by
  have h1 : IntegrableOn f (tsupport c) := hf.integrableOn_compact_subset hcU hcc.isCompact
  have h2 : IntegrableOn (fun z => c z • f z) (tsupport c) :=
    Integrable.smul_of_top_right h1 ((hc.memLp_top_of_hasCompactSupport hcc volume).restrict _)
  exact (integrableOn_iff_integrable_of_support_subset fun z hz =>
    subset_tsupport c fun h => hz (by simp [h])).1 h2

/-- **Unfolding** for integrable densities. -/
theorem IsCutoff.integral_finsum_of_integrable (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    {q : ℂ → ℂ} (hq : Integrable q) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    (hqL : ∀ z ∉ L, q z = 0) :
    ∫ z, χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) = ∫ z, q z := by
  classical
  have hχc := hχ.hasCompactSupport
  have hχU := hχ.tsupport_subset
  have hχ0 := hχ.contDiff.continuous
  have hqL' : ∀ {z}, q z ≠ 0 → z ∈ L := fun {z} hz => by_contra fun hn => hz (hqL z hn)
  obtain ⟨S₁, hS₁⟩ := h.exists_finset hχc.isCompact hχU hL hLU
  obtain ⟨S₂, hS₂⟩ := h.exists_finset hL hLU hχc.isCompact hχU
  set T := S₁ ∪ S₂.image (·⁻¹) with hT
  have hsum : ∀ z, χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) =
      ∑ γ ∈ T, χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := by
    intro z
    by_cases hz : χ z = 0
    · simp [hz]
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun γ hγ => Finset.mem_union_left _
      (hS₁ z (subset_tsupport _ hz) γ (hqL' fun hn => hγ (by simp [hn]))), Finset.smul_sum]
  have hmem := hχ0.memLp_top_of_hasCompactSupport hχc volume
  have hint : ∀ γ ∈ T, Integrable fun z =>
      χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := by
    intro γ _
    have h1 : IntegrableOn (fun z => ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z))
        upperHalfPlaneSet :=
      ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        isOpen_upperHalfPlaneSet.measurableSet (fun z hz => ((differentiableAt_moebius (ι γ)
          hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) (injOn_moebius (ι γ)) q).1
        hq.integrableOn).congr_fun (fun z hz => by simp only [abs_det_fderiv_moebius (ι γ) hz])
        isOpen_upperHalfPlaneSet.measurableSet
    exact (integrableOn_iff_integrable_of_support_subset fun z hz =>
      hχU (subset_tsupport χ fun h => hz (by simp [h]))).1
        (Integrable.smul_of_top_right h1 (hmem.restrict _))
  rw [funext hsum, integral_finsetSum _ hint]
  have hstep : ∀ γ ∈ T, ∫ z, χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) =
      ∫ z in upperHalfPlaneSet, χ (moebius (ι γ⁻¹) z) • q z := by
    intro γ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet) fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχU hm)],
      ← setIntegral_comp_moebius (ι γ) fun z => χ (moebius (ι γ⁻¹) z) • q z]
    refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
    simp only [map_inv, moebius_inv_moebius _ hz, smul_comm (χ z)]
  have hint2 : ∀ γ ∈ T, IntegrableOn (fun z => χ (moebius (ι γ⁻¹) z) • q z) upperHalfPlaneSet :=
    fun γ _ => by
      obtain ⟨C, hC⟩ := hχ0.bounded_above_of_compact_support hχc
      refine Integrable.smul_of_top_right hq.integrableOn (memLp_top_of_bound
        (hχ0.measurable.comp (measurable_moebius _)).aestronglyMeasurable C
        (ae_of_all _ fun z => hC _))
  rw [Finset.sum_congr rfl hstep, ← integral_finsetSum _ hint2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet) (f := q)
      fun z hz => hqL z fun hm => hz (hLU hm)]
  refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hzU => ?_
  by_cases hz : q z = 0
  · simp [hz]
  simp only [← Finset.sum_smul]
  rw [← Finset.sum_image (f := fun γ => χ (moebius (ι γ) z)) fun a _ b _ e => inv_injective e]
  suffices ∑ γ ∈ T.image (·⁻¹), χ (moebius (ι γ) z) = 1 by rw [this, one_smul]
  have e := hχ.periodize_eq z hzU
  rw [periodize, finsum_eq_sum_of_support_subset (s := T.image (·⁻¹)) _ fun γ hγ => by
    refine Finset.mem_image.2 ⟨γ⁻¹, Finset.mem_union_right _ (Finset.mem_image.2
      ⟨γ, hS₂ z (hqL' hz) γ (subset_tsupport _ fun hn => hγ (by simp [hn])), rfl⟩),
      inv_inv γ⟩] at e
  exact_mod_cast e


/-- **The Cauchy–Pompeiu formula** for a function with a limit at the origin. -/
theorem integral_wirtingerBar_div_punctured {F : ℂ → ℂ} {r : ℂ} (hF : ContDiffOn ℝ 1 F {0}ᶜ)
    (hc : HasCompactSupport F) (hr : Tendsto F (𝓝[≠] 0) (𝓝 r))
    (hi : Integrable fun z => wirtingerBar F z / z) :
    ∫ z, wirtingerBar F z / z = -Real.pi * r := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmeas : ∀ n, MeasurableSet {z : ℂ | ε n < ‖z‖} := fun n =>
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h1 : Tendsto (fun n => ∫ z, {z : ℂ | ε n < ‖z‖}.indicator
      (fun z => wirtingerBar F z / z) z) atTop (𝓝 (∫ z, wirtingerBar F z / z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖wirtingerBar F z / z‖)
      (fun n => hi.aestronglyMeasurable.indicator (hmeas n)) hi.norm
      (fun n => ae_of_all _ fun z => norm_indicator_le_norm_self _ z) (ae_of_all _ fun z => ?_)
    rcases eq_or_ne z 0 with rfl | hz
    · simp [indicator]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε0.eventually (gt_mem_nhds (norm_pos_iff.2 hz))] with n hn
      exact (indicator_of_mem (s := {z : ℂ | ε n < ‖z‖}) hn (fun z => wirtingerBar F z / z)).symm
  have hne : ∀ n θ, circleMap 0 (ε n) θ ∈ ({0}ᶜ : Set ℂ) := fun n θ =>
    circleMap_ne_center (hεpos n).ne'
  have hct : ∀ θ, Tendsto (fun n => circleMap 0 (ε n) θ) atTop (𝓝[≠] 0) := fun θ =>
    tendsto_nhdsWithin_iff.2 ⟨by
      have hc' : Continuous fun r : ℝ => circleMap 0 r θ := by simp only [circleMap]; fun_prop
      simpa [Function.comp_def] using (hc'.tendsto 0).comp hε0,
      Eventually.of_forall fun n => hne n θ⟩
  obtain ⟨δ, hδ, hδF⟩ : ∃ δ > 0, ∀ z, z ≠ 0 → ‖z‖ < δ → ‖F z‖ ≤ ‖r‖ + 1 := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1
      (hr.norm.eventually (Iic_mem_nhds (show ‖r‖ < ‖r‖ + 1 by linarith))))
    exact ⟨δ, hδ, fun z hz hzδ => h z (by simpa using hzδ) hz⟩
  have h2 : Tendsto (fun n => ∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 (ε n) θ)) atTop
      (𝓝 (∫ _θ in Ioo (-Real.pi) Real.pi, r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖r‖ + 1)
      (Eventually.of_forall fun n => ?_) ?_ (integrableOn_const (by simp))
      (ae_of_all _ fun θ => hr.comp (hct θ))
    · exact (hF.continuousOn.comp_continuous (continuous_circleMap 0 (ε n))
        (hne n)).aestronglyMeasurable
    · filter_upwards [hε0.eventually (gt_mem_nhds hδ)] with n hn
      refine ae_of_all _ fun θ => hδF _ (hne n θ) ?_
      rwa [norm_circleMap_zero, abs_of_pos (hεpos n)]
  have h3 : Tendsto (fun n => ∫ z, {z : ℂ | ε n < ‖z‖}.indicator
      (fun z => wirtingerBar F z / z) z) atTop
        (𝓝 (-(1 / 2 : ℂ) * ∫ _θ in Ioo (-Real.pi) Real.pi, r)) := by
    refine (h2.const_mul _).congr fun n => ?_
    rw [integral_indicator (hmeas n), setIntegral_wirtingerBar_div hF hc (hεpos n)]
  rw [tendsto_nhds_unique h1 h3, setIntegral_const]
  simp only [Real.volume_real_Ioo, max_eq_left (by linarith [Real.pi_pos] :
    (0 : ℝ) ≤ Real.pi - -Real.pi), Complex.real_smul]
  push_cast
  ring

/-- **The residue theorem**, for densities with singularities at the poles: the integral over the
quotient of the `∂̄` of an invariant form of type `(1, 0)` with simple poles is `-π` times the sum
of its residues. -/
theorem IsCutoff.integral_eq_neg_sum_of_tendsto (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1) {q D r : ℂ → ℂ}
    (hq : ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) → ContDiffAt ℝ 1 q z)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) →
      q (moebius (ι γ) z) * deriv (moebius (ι γ)) z = q z)
    (hpole : ∀ x ∈ F, Tendsto (fun z => (z - x) * q z) (𝓝[≠] x) (𝓝 (r x)))
    (hD : LocallyIntegrableOn D upperHalfPlaneSet)
    (hqD : ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) → dzbar q z = D z) :
    ∫ z, χ z • D z = -Real.pi * ∑ x ∈ F, r x := by
  obtain ⟨ε, hε, hε0⟩ := ((eventually_closedBall_disjoint h hU hF).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  -- the points of the discs other than the centres are no poles
  have hnp : ∀ x ∈ F, ∀ z ∈ closedBall x ε, z ≠ x → ∀ y ∈ F, ∀ γ, moebius (ι γ) y ≠ z := by
    rintro x hx _ hz hne y hy γ rfl
    obtain ⟨rfl, rfl⟩ := (hε y hy).2 x hx γ y (mem_closedBall_self hε0.le) hz
    exact hne (by rw [map_one, moebius_one (hU y hy)])
  let β : (x : ℂ) → ContDiffBump x := fun x => ⟨ε / 2, ε, half_pos hε0, half_lt_self hε0⟩
  set b : ℂ → ℂ → ℂ := fun x w => (β x w : ℂ) with hb
  have hbd : ∀ x, ContDiff ℝ ∞ (b x) := fun x => ofRealCLM.contDiff.comp (β x).contDiff
  have hbs : ∀ x, tsupport (b x) ⊆ closedBall x ε := fun x => by
    rw [show closedBall x ε = tsupport (β x) from (β x).tsupport_eq.symm]
    exact closure_mono fun w (hw : (β x w : ℂ) ≠ 0) hn => hw (by simp [hn])
  have hbc : ∀ x, HasCompactSupport (b x) := fun x =>
    (isCompact_closedBall x ε).of_isClosed_subset (isClosed_tsupport _) (hbs x)
  have hb1 : ∀ x, ∀ᶠ z in 𝓝 x, b x z = 1 := fun x => by
    filter_upwards [(β x).eventuallyEq_one] with z hz
    simp only [hb, hz, Pi.one_apply, ofReal_one]
  set L : Set ℂ := ⋃ x ∈ F, closedBall x ε with hL
  have hLc : IsCompact L := F.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall x ε
  have hLU : L ⊆ upperHalfPlaneSet := iUnion₂_subset fun x hx => (hε x hx).1
  set c : ℂ → ℂ := fun z => ∑ x ∈ F, b x z with hc
  have hcd : ContDiff ℝ ∞ c := ContDiff.sum fun x _ => hbd x
  have hcL : tsupport c ⊆ L := closure_minimal (fun z hz => by
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact mem_biUnion hx (hbs x (subset_tsupport _ hne))) hLc.isClosed
  set T : ℂ → ℂ := periodize ι fun _ => c with hT
  have hTd : ContDiffOn ℝ ∞ T upperHalfPlaneSet :=
    h.contDiffOn_periodize hLc hLU le_rfl (fun _ => hcd) fun _ => hcL
  have hTinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, T (moebius (ι γ) z) = T z := fun γ z hz =>
    periodize_moebius _ γ hz
  -- near the poles the sum over the group is one
  have hT1 : ∀ x ∈ F, ∀ᶠ z in 𝓝 x, T z = 1 := fun x hx => by
    filter_upwards [ball_mem_nhds x hε0, hb1 x] with z hz hbz
    have hz' : z ∈ closedBall x ε := ball_subset_closedBall hz
    have h0 : ∀ y ∈ F, ∀ γ, ¬(γ = 1 ∧ x = y) → b y (moebius (ι γ) z) = 0 := fun y hy γ hn => by
      by_contra hne
      exact hn ((hε x hx).2 y hy γ z hz' (hbs y (subset_tsupport _ hne)))
    rw [hT, periodize, finsum_eq_single _ 1 fun γ hγ =>
      Finset.sum_eq_zero fun y hy => h0 y hy γ fun hn => hγ hn.1]
    refine (Finset.sum_eq_single x (fun y hy hne => h0 y hy 1 fun hn => hne hn.2.symm)
      fun hn => absurd hx hn).trans ?_
    rw [map_one, moebius_one ((hε x hx).1 hz'), hbz]
  have hT1' : ∀ x ∈ F, ∀ γ, ∀ᶠ z in 𝓝 (moebius (ι γ) x), T z = 1 := fun x hx γ => by
    have hc := (differentiableAt_moebius (ι γ⁻¹) (moebius_mem (ι γ) (hU x hx))).continuousAt
    rw [ContinuousAt, map_inv, moebius_inv_moebius _ (hU x hx)] at hc
    filter_upwards [hc.eventually (hT1 x hx), isOpen_upperHalfPlaneSet.mem_nhds
      (moebius_mem (ι γ) (hU x hx))] with z hz hzU
    rw [← hz, ← map_inv, hTinv _ z hzU]
  set p : ℂ → ℂ := fun z => (1 - T z) * q z with hp
  have hpd : ContDiffOn ℝ 1 p upperHalfPlaneSet := fun z hz => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hn : ∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z
    · exact (contDiffAt_const.sub ((hTd.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).of_le
        (by norm_num))).mul (hq z hz hn)
    · push Not at hn
      obtain ⟨x, hx, γ, rfl⟩ := hn
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hT1' x hx γ] with w hw
      simp only [hp, hw, sub_self, zero_mul]
  have hpinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, p (moebius (ι γ) z) * deriv (moebius (ι γ)) z = p z :=
    fun γ z hz => by
      simp only [hp, hTinv γ z hz]
      by_cases hn : ∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z
      · rw [mul_assoc, hinv γ z hz hn]
      · push Not at hn
        obtain ⟨x, hx, γ, rfl⟩ := hn
        rw [(hT1' x hx γ).self_of_nhds, sub_self]
        simp
  have hst := hχ.integral_dzbar_eq_zero h hpd hpinv
  -- the parts near the poles
  set u : ℂ → ℂ → ℂ := fun x z => b x z * D z + q z * dzbar (b x) z with hu
  have hu0 : ∀ x, ∀ z ∉ closedBall x ε, u x z = 0 := fun x z hz => by
    have hz' := fun hm => hz (hbs x hm)
    simp only [hu, (dz_of_notMem_tsupport hz').2, image_eq_zero_of_notMem_tsupport hz', zero_mul,
      mul_zero, add_zero]
  have hui : ∀ x ∈ F, Integrable (u x) := fun x hx => by
    have hdb := continuousOn_univ.1 (continuousOn_dz isOpen_univ
      ((hbd x).of_le (by norm_num)).contDiffOn).2
    have h1 := integrable_smul_of_locallyIntegrableOn hD (β x).continuous (β x).hasCompactSupport
      (by rw [(β x).tsupport_eq]; exact (hε x hx).1)
    have hs : tsupport (fun z => q z * dzbar (b x) z) ⊆ closedBall x ε :=
      closure_minimal (fun z hz => by_contra fun hn => hz (by
        simp only [(dz_of_notMem_tsupport fun hm => hn (hbs x hm)).2, mul_zero]))
        isClosed_closedBall
    have h2 : Continuous fun z => q z * dzbar (b x) z := by
      refine ContinuousOn.continuous_of_tsupport_subset (s := upperHalfPlaneSet)
        (fun z hz => ContinuousAt.continuousWithinAt ?_) isOpen_upperHalfPlaneSet
        (hs.trans (hε x hx).1)
      by_cases hn : ∀ y ∈ F, ∀ γ, moebius (ι γ) y ≠ z
      · exact (hq z hz hn).continuousAt.mul hdb.continuousAt
      refine (continuousAt_const (y := (0 : ℂ))).congr (EventuallyEq.symm ?_)
      by_cases hzx : z ∈ closedBall x ε
      · obtain rfl : z = x := by_contra fun hne => hn (hnp x hx z hzx hne)
        filter_upwards [(hb1 z).eventually_nhds] with w hw
        rw [(dz_congr (g := fun _ => (1 : ℂ)) hw).2]
        simp [dzbar]
      · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hzx] with w hw
        rw [(dz_of_notMem_tsupport fun hm => hw (hbs x hm)).2, mul_zero]
    refine Integrable.add ?_ (h2.integrable_of_hasCompactSupport
      ((isCompact_closedBall x ε).of_isClosed_subset (isClosed_tsupport _) hs))
    simpa only [Complex.real_smul] using h1
  have huint : ∀ x ∈ F, ∫ z, u x z = -Real.pi * r x := fun x hx => by
    set G : ℂ → ℂ := fun z => z * (b x (z + x) * q (z + x)) with hG
    have hsh : Continuous fun z : ℂ => z + x := by fun_prop
    have hqx : ∀ z : ℂ, z ≠ 0 → z + x ∈ closedBall x ε → ContDiffAt ℝ 1 q (z + x) ∧
        dzbar q (z + x) = D (z + x) := fun z hz hzb => by
      have h1 := hnp x hx _ hzb fun e => hz (by simpa using e)
      exact ⟨hq _ ((hε x hx).1 hzb) h1, hqD _ ((hε x hx).1 hzb) h1⟩
    have h0 : ∀ z : ℂ, z + x ∉ closedBall x ε → (fun w => b x w * q w) =ᶠ[𝓝 (z + x)] 0 :=
      fun z hz => by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
        rw [image_eq_zero_of_notMem_tsupport fun hm => hw (hbs x hm), zero_mul, Pi.zero_apply]
    have hbq : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ 1 (fun w => b x w * q w) (z + x) ∧
        dzbar (fun w => b x w * q w) (z + x) = u x (z + x) := fun z hz => by
      by_cases hzb : z + x ∈ closedBall x ε
      · obtain ⟨h1, h2⟩ := hqx z hz hzb
        have h3 := ((hbd x).contDiffAt (x := z + x)).of_le (m := 1) (by norm_num)
        refine ⟨h3.mul h1, ?_⟩
        rw [dzbar_eq_wirtingerBar, (wirtinger_mul (h3.differentiableAt one_ne_zero)
          (h1.differentiableAt one_ne_zero)).2, ← dzbar_eq_wirtingerBar, ← dzbar_eq_wirtingerBar,
          h2]
        ring
      · refine ⟨contDiffAt_const.congr_of_eventuallyEq (h0 z hzb), ?_⟩
        rw [(dz_congr (h0 z hzb)).2, hu0 x _ hzb]
        simp [dzbar]
    have hcomp : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ 1 (fun w => b x (w + x) * q (w + x)) z :=
      fun z hz => (hbq z hz).1.comp z (f := fun w : ℂ => w + x) (by fun_prop)
    have hGd : ContDiffOn ℝ 1 G {0}ᶜ := fun z hz =>
      (contDiffAt_id.mul (hcomp z hz)).contDiffWithinAt
    have hGb : ∀ z : ℂ, z ≠ 0 → wirtingerBar G z / z = u x (z + x) := fun z hz => by
      have h1 : wirtingerBar (fun z : ℂ => z) z = 0 :=
        (wirtinger_of_differentiableAt differentiableAt_fun_id).2
      rw [hG, (wirtinger_mul (f := fun z => z) differentiableAt_fun_id
        ((hcomp z hz).differentiableAt one_ne_zero)).2, h1, zero_mul, zero_add,
        mul_div_cancel_left₀ _ hz, ← (hbq z hz).2, dzbar_eq_wirtingerBar]
      simp only [wirtingerBar, fderiv_comp_add_right (f := fun w => b x w * q w) x]
    have hae : ∀ᵐ z : ℂ, z ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    have hGc : HasCompactSupport G := by
      refine HasCompactSupport.mul_left (HasCompactSupport.mul_right ?_)
      exact (hbc x).comp_homeomorph (Homeomorph.addRight x)
    have hGr : Tendsto G (𝓝[≠] 0) (𝓝 (r x)) := by
      have h1 : Tendsto (fun z : ℂ => z + x) (𝓝[≠] 0) (𝓝[≠] x) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using (hsh.tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun z hz e => hz (by simpa using e)⟩
      refine ((hpole x hx).comp h1).congr' ?_
      filter_upwards [h1.eventually (nhdsWithin_le_nhds (hb1 x))] with z hz
      simp only [hG, Function.comp_apply, hz, add_sub_cancel_right, one_mul]
    rw [← integral_add_right_eq_self _ x, ← integral_congr_ae (hae.mono hGb)]
    exact integral_wirtingerBar_div_punctured hGd hGc hGr
      (((hui x hx).comp_add_right x).congr (hae.mono fun z hz => (hGb z hz).symm))
  have hdc : ∀ z, dzbar c z = ∑ x ∈ F, dzbar (b x) z := fun z =>
    (dz_eq_of_hasFDerivAt (HasFDerivAt.fun_sum fun x _ =>
      ((hbd x).differentiable (by simp) z).hasFDerivAt) (a := ∑ x ∈ F, dz (b x) z) fun v => by
        simp only [FunLike.coe_sum, Finset.sum_apply, fderiv_apply_eq_dz, Finset.sum_add_distrib,
          Finset.smul_sum]).2
  set w : ℂ → ℂ := fun z => ∑ x ∈ F, u x z with hw
  have hwz : ∀ z, w z = c z * D z + q z * dzbar c z := fun z => by
    simp only [hw, hu]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hdc]
  have hwL : ∀ z ∉ L, w z = 0 := fun z hz => Finset.sum_eq_zero fun x hx =>
    hu0 x z fun hm => hz (mem_biUnion hx hm)
  have hwint : ∫ z, w z = -Real.pi * ∑ x ∈ F, r x := by
    rw [hw, integral_finsetSum F hui, Finset.sum_congr rfl huint, Finset.mul_sum]
  have hunf := hχ.integral_finsum_of_integrable h (integrable_finsetSum F hui) hLc hLU hwL
  have hcount := h.countable
  have hsing : ∀ a : ℂ, ∀ᵐ z : ℂ, z ≠ a := fun a => compl_mem_ae_iff.2 (measure_singleton a)
  have hae : ∀ᵐ z : ℂ, ∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z :=
    (ae_ball_iff F.countable_toSet).2 fun x _ => ae_all_iff.2 fun γ =>
      (hsing (moebius (ι γ) x)).mono fun z hz => hz.symm
  have key : ∫ z, χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • w (moebius (ι γ) z) =
      ∫ z, (χ z • D z - χ z • dzbar p z) := by
    refine integral_congr_ae (hae.mono fun z hz => ?_)
    by_cases hzU : z ∈ upperHalfPlaneSet
    swap
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hzU (hχ.tsupport_subset hm)]
    simp only [← smul_sub]
    congr 1
    have hzF : ∀ γ, ∀ x ∈ F, ∀ δ, moebius (ι δ) x ≠ moebius (ι γ) z := fun γ x hx δ he =>
      hz x hx (γ⁻¹ * δ) (by
        rw [map_mul, moebius_mul _ _ (hU x hx), he, map_inv, moebius_inv_moebius _ hzU])
    have hqz := (hq z hzU hz).differentiableAt one_ne_zero
    have hTz : DifferentiableAt ℝ T z := ((hTd.contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds hzU)).differentiableAt (by simp))
    have hopen := eventually_forall_moebius_ne h hU hzU hz
    have hpz : dzbar p z = (1 - T z) * D z - dzbar T z * q z := by
      rw [dzbar_eq_wirtingerBar, hp, (wirtinger_mul (hTz.const_sub 1) hqz).2,
        ← dzbar_eq_wirtingerBar, ← dzbar_eq_wirtingerBar, hqD z hzU hz,
        show dzbar (fun w => 1 - T w) z = -dzbar T z by
          simp only [dzbar, fderiv_const_sub, _root_.neg_apply, smul_eq_mul]; ring]
      ring
    obtain ⟨S, hS⟩ := h.exists_finset (isCompact_singleton (x := z)) (by simpa using hzU) hLc hLU
    have hS' := fun γ => hS z rfl γ
    have hTS : T z = ∑ γ ∈ S, c (moebius (ι γ) z) :=
      finsum_eq_sum_of_support_subset _ fun γ hγ => hS' γ (hcL (subset_tsupport _ hγ))
    have hdS : dzbar T z = ∑ γ ∈ S, conj (deriv (moebius (ι γ)) z) • dzbar c (moebius (ι γ) z) := by
      rw [(h.dz_periodize hLc hLU (fun _ => hcd.of_le (by norm_num)) (fun _ => hcL) hzU).2]
      exact finsum_eq_sum_of_support_subset _ fun γ hγ => hS' γ (hcL (by
        by_contra hn
        exact hγ (by simp only [(dz_of_notMem_tsupport hn).2, smul_zero])))
    rw [finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hS' γ (by_contra fun hn =>
      hγ (by simp only [hwL _ hn, smul_zero])), hpz, hTS, hdS]
    have hterm : ∀ γ ∈ S, ‖deriv (moebius (ι γ)) z‖ ^ 2 • w (moebius (ι γ) z) =
        c (moebius (ι γ) z) * D z +
          conj (deriv (moebius (ι γ)) z) • dzbar c (moebius (ι γ) z) * q z :=
      fun γ _ => by
        have h1 := sq_norm_deriv_mul_dzbar hzU ((hq _ (moebius_mem (ι γ) hzU)
          (hzF γ)).differentiableAt one_ne_zero) (by
            filter_upwards [hopen, isOpen_upperHalfPlaneSet.mem_nhds hzU] with v hv hvU
            exact hinv γ v hvU hv)
        rw [hqD _ (moebius_mem (ι γ) hzU) (hzF γ), hqD z hzU hz] at h1
        rw [hwz, smul_add, ← hinv γ z hzU hz, ← h1, Complex.real_smul, Complex.real_smul,
          Complex.real_smul, Complex.ofReal_pow, ← Complex.conj_mul', smul_eq_mul]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [← hwint, ← hunf, key, integral_sub (integrable_smul_of_locallyIntegrableOn hD
    hχ.contDiff.continuous hχ.hasCompactSupport hχ.tsupport_subset) (integrable_cutoff hχ
    (continuousOn_dz isOpen_upperHalfPlaneSet hpd).2), hst, sub_zero]

end FurtherTheory.Faithful
