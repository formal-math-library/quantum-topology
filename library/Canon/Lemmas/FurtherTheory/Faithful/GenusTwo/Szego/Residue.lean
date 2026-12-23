/-
The residue theorem on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes

/-!
# The residue theorem on a closed quotient of the half-plane

An invariant form of type `(1, 0)` that is smooth except for simple poles at the translates of
finitely many points: the integral of its `∂̄` over the quotient is `-π` times the sum of the
residues.

## Main results

* `FurtherTheory.Faithful.IsCutoff.integral_eq_neg_sum_residue`: the residue theorem.
* `FurtherTheory.Faithful.IsCutoff.eq_zero_of_integral`: a continuous invariant density that is not
  negative and has integral zero vanishes.
-/

open Complex MeasureTheory Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {F : Finset ℂ}

/-- Around finitely many points without common translates there are discs without common
translates. -/
theorem eventually_closedBall_disjoint (h : IsProperCocompact ι)
    (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ F, closedBall x ε ⊆ upperHalfPlaneSet ∧
      ∀ y ∈ F, ∀ γ, ∀ z ∈ closedBall x ε, moebius (ι γ) z ∈ closedBall y ε → γ = 1 ∧ x = y := by
  classical
  have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ F, closedBall x ε ⊆ upperHalfPlaneSet :=
    (eventually_all_finset F).2 fun x hx => (eventually_closedBall_subset
      (isOpen_upperHalfPlaneSet.mem_nhds (hU x hx))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := (h0.and self_mem_nhdsWithin).exists
  have hK : IsCompact (⋃ x ∈ F, closedBall x r) :=
    F.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall x r
  have hKU : (⋃ x ∈ F, closedBall x r) ⊆ upperHalfPlaneSet := iUnion₂_subset hr
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hK hKU
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ ∈ S, ∀ x ∈ F, ∀ y ∈ F, ¬(γ = 1 ∧ x = y) →
      ∀ z ∈ closedBall x ε, moebius (ι γ) z ∉ closedBall y ε := by
    refine (eventually_all_finset S).2 fun γ _ => (eventually_all_finset F).2 fun x hx =>
      (eventually_all_finset F).2 fun y hy => ?_
    by_cases hn : γ = 1 ∧ x = y
    · exact Eventually.of_forall fun ε hn' => absurd hn hn'
    have hne : moebius (ι γ) x ≠ y := fun he => hn ⟨hF x hx y hy γ he, by
      rw [← he, hF x hx y hy γ he, map_one, moebius_one (hU x hx)]⟩
    have hc : ContinuousAt (fun p : ℂ × ℂ => moebius (ι γ) p.1 - p.2) (x, y) :=
      ((differentiableAt_moebius (ι γ) (hU x hx)).continuousAt.comp (x := (x, y)) (f := Prod.fst)
        continuousAt_fst).sub continuousAt_snd
    have hmem : {p : ℂ × ℂ | moebius (ι γ) p.1 - p.2 ≠ 0} ∈ 𝓝 (x, y) :=
      hc.eventually_ne (sub_ne_zero.2 hne)
    filter_upwards [(eventually_closedBall_subset hmem).filter_mono nhdsWithin_le_nhds] with ε hε
      _ z hz hz'
    exact hε (show (z, moebius (ι γ) z) ∈ closedBall (x, y) ε by
      rw [← closedBall_prod_same]; exact ⟨hz, hz'⟩) (sub_self _)
  filter_upwards [h0, h1, (eventually_le_nhds hr0).filter_mono nhdsWithin_le_nhds] with ε hε hε' hεr
    x hx
  refine ⟨hε x hx, fun y hy γ z hz hz' => ?_⟩
  by_contra hn
  exact hε' γ (hS z (mem_biUnion hx (closedBall_subset_closedBall hεr hz)) γ
    (mem_biUnion hy (closedBall_subset_closedBall hεr hz'))) x hx y hy hn z hz hz'

/-- The points that are not translates of finitely many points form an open set. -/
theorem eventually_forall_moebius_ne (h : IsProperCocompact ι) (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (hn : ∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) :
    ∀ᶠ v in 𝓝 z, ∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ v := by
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_between (isCompact_singleton (x := z))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
  obtain ⟨S, hS⟩ := h.exists_finset F.finite_toSet.isCompact hU hK hKU
  filter_upwards [mem_interior_iff_mem_nhds.1 (hzK rfl), (eventually_all_finset F).2 fun x hx =>
    (eventually_all_finset S).2 fun γ _ => isOpen_ne.mem_nhds (hn x hx γ).symm]
    with v hv hv' x hx γ he
  exact hv' x hx γ (hS x hx γ (he ▸ hv)) he.symm

/-- The integral over a disc of the `∂̄` of a cut-off form with a simple pole at the centre. -/
theorem integral_dzbar_mul_pole {x : ℂ} (β : ContDiffBump x) {s q D : ℂ → ℂ} {r : ℂ}
    (hs : ∀ z ∈ closedBall x β.rOut, ContDiffAt ℝ 1 s z)
    (hq : ∀ z ∈ closedBall x β.rOut, z ≠ x → q z = r / (z - x) + s z)
    (hD : ∀ z ∈ closedBall x β.rOut, z ≠ x → dzbar q z = D z) :
    ∫ z, ((β z : ℂ) * D z + q z * dzbar (fun w => (β w : ℂ)) z) = -Real.pi * r := by
  have hb : ContDiff ℝ 1 fun w => (β w : ℂ) := ofRealCLM.contDiff.comp β.contDiff
  have hts : tsupport (fun w => (β w : ℂ)) ⊆ closedBall x β.rOut := by
    rw [← β.tsupport_eq]
    exact closure_mono fun w (hw : (β w : ℂ) ≠ 0) hn => hw (by simp [hn])
  set φ : ℂ → ℂ := fun z => (β z : ℂ) * (r + s z * (z - x)) with hφ
  have hφd : ContDiff ℝ 1 φ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ closedBall x β.rOut
    · exact hb.contDiffAt.mul (contDiffAt_const.add
        ((hs z hz).mul (contDiffAt_id.sub contDiffAt_const)))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      simp [hφ, β.zero_of_le_dist (le_of_not_ge hw)]
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.mul_right (β.hasCompactSupport.comp_left ofReal_zero)
  have key := integral_wirtingerBar_div (φ := fun z => φ (z + x))
    (hφd.comp (contDiff_id.add contDiff_const)) (hφc.comp_homeomorph (Homeomorph.addRight x))
  have h0 : φ (0 + x) = r := by
    simp [hφ, β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]
  rw [h0] at key
  rw [← key, ← integral_add_right_eq_self _ x]
  have hae : ∀ᵐ z : ℂ, z ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  refine integral_congr_ae (hae.mono fun z hz => ?_)
  have hbar : wirtingerBar (fun z => φ (z + x)) z = wirtingerBar φ (z + x) := by
    simp only [wirtingerBar, fderiv_comp_add_right]
  have hne : z + x ≠ x := fun h => hz (by simpa using h)
  simp only [hbar, dzbar_eq_wirtingerBar]
  rw [show wirtingerBar φ (z + x) / z = wirtingerBar φ (z + x) / (z + x - x) by
    rw [add_sub_cancel_right]]
  generalize z + x = w at hne
  by_cases hw : w ∈ closedBall x β.rOut
  swap
  · have h1 : w ∉ tsupport φ := fun hm => hw (hts (tsupport_mul_subset_left hm))
    rw [← dzbar_eq_wirtingerBar, ← dzbar_eq_wirtingerBar, (dz_of_notMem_tsupport h1).2,
      (dz_of_notMem_tsupport fun hm => hw (hts hm)).2, β.zero_of_le_dist (le_of_not_ge hw)]
    simp
  have hsw := (hs w hw).differentiableAt one_ne_zero
  have hlin : DifferentiableAt ℂ (fun w : ℂ => w - x) w := differentiableAt_id.sub_const x
  have hprod : DifferentiableAt ℝ (fun w => s w * (w - x)) w := hsw.mul (hlin.restrictScalars ℝ)
  have h1 : wirtingerBar φ w = wirtingerBar (fun w => (β w : ℂ)) w * (r + s w * (w - x)) +
      β w * (wirtingerBar s w * (w - x)) := by
    rw [hφ, (wirtinger_mul (hb.differentiable one_ne_zero w) (hprod.const_add r)).2,
      (wirtinger_add (differentiableAt_const r) hprod).2,
      (wirtinger_mul hsw (hlin.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt hlin).2,
      (wirtinger_of_differentiableAt (differentiableAt_const r)).2]
    ring
  have hx := sub_ne_zero.2 hne
  rcases (mem_closedBall.1 hw).lt_or_eq with hlt | heq
  · have hdiv : DifferentiableAt ℂ (fun w => r / (w - x)) w :=
      (differentiableAt_const r).div hlin hx
    have h2 : D w = wirtingerBar s w := by
      have h3 : q =ᶠ[𝓝 w] fun z => r / (z - x) + s z := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hlt), isOpen_ne.mem_nhds hne] with z hz hz'
        exact hq z (ball_subset_closedBall hz) hz'
      rw [← hD w hw hne, (dz_congr h3).2, dzbar_eq_wirtingerBar,
        (wirtinger_add (hdiv.restrictScalars ℝ) hsw).2, (wirtinger_of_differentiableAt hdiv).2,
        zero_add]
    rw [h1, h2, hq w hw hne]
    field_simp
    ring
  · have h0 : β w = 0 := β.zero_of_le_dist heq.ge
    have h2 : fderiv ℝ β w = 0 := IsLocalMin.fderiv_eq_zero
      (Eventually.of_forall fun z => by rw [h0]; exact β.nonneg)
    have h3 : wirtingerBar (fun w => (β w : ℂ)) w = 0 := by
      have : fderiv ℝ (fun w => (β w : ℂ)) w = 0 := by
        have := (ofRealCLM.hasFDerivAt.comp w
          ((β.contDiff (n := 1)).differentiable one_ne_zero w).hasFDerivAt).fderiv
        rw [h2, ContinuousLinearMap.comp_zero] at this
        exact this
      simp [wirtingerBar, this]
    rw [h1, h3, h0]
    simp

/-- The `∂̄` of an invariant form is an invariant density. -/
theorem sq_norm_deriv_mul_dzbar {q : ℂ → ℂ} {a : SL(2, ℝ)} {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hq : DifferentiableAt ℝ q (moebius a z))
    (hinv : ∀ᶠ w in 𝓝 z, q (moebius a w) * deriv (moebius a) w = q w) :
    ‖deriv (moebius a) z‖ ^ 2 • dzbar q (moebius a z) = dzbar q z := by
  have hd : DifferentiableAt ℂ (deriv (moebius a)) z :=
    (((differentiableOn_halfPlane_moebius a).analyticOnNhd isOpen_upperHalfPlaneSet).deriv
      z hz).differentiableAt
  rw [← (dz_congr hinv).2, dzbar_eq_wirtingerBar, dzbar_eq_wirtingerBar,
    (wirtinger_mul (f := fun w => q (moebius a w))
    (hq.comp z ((differentiableAt_moebius a hz).restrictScalars ℝ)) (hd.restrictScalars ℝ)).2,
    (wirtinger_of_differentiableAt hd).2, mul_zero, add_zero]
  have e := (wirtinger_comp_holomorphic hq (differentiableAt_moebius a hz)).2
  rw [show (fun w => q (moebius a w)) = q ∘ moebius a from rfl, e, Complex.real_smul,
    Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- **The residue theorem**: the integral over the quotient of the `∂̄` of an invariant form of type
`(1, 0)` with simple poles is `-π` times the sum of its residues. -/
theorem IsCutoff.integral_eq_neg_sum_residue (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1) {q D r : ℂ → ℂ}
    (hq : ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) → ContDiffAt ℝ 1 q z)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) →
      q (moebius (ι γ) z) * deriv (moebius (ι γ)) z = q z)
    (hpole : ∀ x ∈ F, ∃ s, ContDiffAt ℝ 1 s x ∧ ∀ᶠ z in 𝓝[≠] x, q z = r x / (z - x) + s z)
    (hD : ContinuousOn D upperHalfPlaneSet)
    (hqD : ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) → dzbar q z = D z) :
    ∫ z, χ z • D z = -Real.pi * ∑ x ∈ F, r x := by
  choose! s hs hsq using hpole
  have hev : ∀ x ∈ F, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 (s x) z ∧ (z ≠ x → q z = r x / (z - x) + s x z) :=
    fun x hx => ((hs x hx).eventually (by simp)).and (eventually_nhdsWithin_iff.1 (hsq x hx))
  obtain ⟨ε, ⟨hε, hε'⟩, hε0⟩ := (((eventually_closedBall_disjoint h hU hF).and
    ((eventually_all_finset F).2 fun x hx =>
      (eventually_closedBall_subset (hev x hx)).filter_mono nhdsWithin_le_nhds)).and
    self_mem_nhdsWithin).exists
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
  have hbU : ∀ x ∈ F, tsupport (b x) ⊆ upperHalfPlaneSet := fun x hx => (hbs x).trans (hε x hx).1
  set L : Set ℂ := ⋃ x ∈ F, closedBall x ε with hL
  have hLc : IsCompact L := F.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall x ε
  have hLU : L ⊆ upperHalfPlaneSet := iUnion₂_subset fun x hx => (hε x hx).1
  set c : ℂ → ℂ := fun z => ∑ x ∈ F, b x z with hc
  have hcd : ContDiff ℝ ∞ c := ContDiff.sum fun x _ => hbd x
  have hcL : tsupport c ⊆ L := closure_minimal (fun z hz => by
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact mem_biUnion hx (hbs x (subset_tsupport _ hne))) hLc.isClosed
  have hcc : HasCompactSupport c := hLc.of_isClosed_subset (isClosed_tsupport _) hcL
  set T : ℂ → ℂ := periodize ι fun _ => c with hT
  have hTd : ContDiffOn ℝ ∞ T upperHalfPlaneSet :=
    h.contDiffOn_periodize hLc hLU le_rfl (fun _ => hcd) fun _ => hcL
  have hTinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, T (moebius (ι γ) z) = T z := fun γ z hz =>
    periodize_moebius _ γ hz
  -- near the poles the sum over the group is one
  have hT1 : ∀ x ∈ F, ∀ᶠ z in 𝓝 x, T z = 1 := fun x hx => by
    filter_upwards [ball_mem_nhds x (half_pos hε0)] with z hz
    have hz' : z ∈ closedBall x ε :=
      ball_subset_closedBall (ball_subset_ball (half_le_self hε0.le) hz)
    have h0 : ∀ y ∈ F, ∀ γ, ¬(γ = 1 ∧ x = y) → b y (moebius (ι γ) z) = 0 := fun y hy γ hn => by
      by_contra hne
      exact hn ((hε x hx).2 y hy γ z hz' (hbs y (subset_tsupport _ hne)))
    rw [hT, periodize, finsum_eq_single _ 1 fun γ hγ =>
      Finset.sum_eq_zero fun y hy => h0 y hy γ fun hn => hγ hn.1]
    refine (Finset.sum_eq_single x (fun y hy hne => h0 y hy 1 fun hn => hne hn.2.symm)
      fun hn => absurd hx hn).trans ?_
    rw [map_one, moebius_one ((hε x hx).1 hz')]
    show ((β x z : ℝ) : ℂ) = 1
    rw [(β x).one_of_mem_closedBall (ball_subset_closedBall hz), ofReal_one]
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
  have hus : ∀ x, tsupport (u x) ⊆ closedBall x ε := fun x =>
    closure_minimal (fun z hz => by
      by_contra hn
      have hn' := fun hm => hn (hbs x hm)
      exact hz (by
        simp only [hu, (dz_of_notMem_tsupport hn').2, image_eq_zero_of_notMem_tsupport hn',
          zero_mul, mul_zero, add_zero])) isClosed_closedBall
  have huc : ∀ x ∈ F, Continuous (u x) := fun x hx => by
    have hdb := continuousOn_univ.1 (continuousOn_dz isOpen_univ
      ((hbd x).of_le (by norm_num)).contDiffOn).2
    refine ContinuousOn.continuous_of_tsupport_subset (s := upperHalfPlaneSet)
      (((hbd x).continuous.continuousOn.mul hD).add fun z hz => ContinuousAt.continuousWithinAt ?_)
      isOpen_upperHalfPlaneSet ((hus x).trans (hε x hx).1)
    by_cases hn : ∀ y ∈ F, ∀ γ, moebius (ι γ) y ≠ z
    · exact (hq z hz hn).continuousAt.mul hdb.continuousAt
    refine (continuousAt_const (y := (0 : ℂ))).congr (EventuallyEq.symm ?_)
    by_cases hzx : z ∈ closedBall x ε
    · obtain rfl : z = x := by_contra fun hne => hn (hnp x hx z hzx hne)
      filter_upwards [((β z).eventuallyEq_one).eventuallyEq_nhds] with w hw
      have : b z =ᶠ[𝓝 w] fun _ => 1 := hw.mono fun v hv => by
        show ((β z v : ℝ) : ℂ) = 1
        rw [hv, Pi.one_apply, ofReal_one]
      rw [(dz_congr this).2]
      simp [dzbar]
    · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hzx] with w hw
      rw [(dz_of_notMem_tsupport fun hm => hw (hbs x hm)).2, mul_zero]
  have huint : ∀ x ∈ F, ∫ z, u x z = -Real.pi * r x := fun x hx =>
    integral_dzbar_mul_pole (β x) (fun z hz => (hε' x hx hz).1) (fun z hz => (hε' x hx hz).2)
      fun z hz hne => hqD z ((hε x hx).1 hz) (hnp x hx z hz hne)
  have hdc : ∀ z, dzbar c z = ∑ x ∈ F, dzbar (b x) z := fun z =>
    (dz_eq_of_hasFDerivAt (HasFDerivAt.fun_sum fun x _ =>
      ((hbd x).differentiable (by simp) z).hasFDerivAt) (a := ∑ x ∈ F, dz (b x) z) fun v => by
        simp only [FunLike.coe_sum, Finset.sum_apply, fderiv_apply_eq_dz, Finset.sum_add_distrib,
          Finset.smul_sum]).2
  set w : ℂ → ℂ := fun z => ∑ x ∈ F, u x z with hw
  have hwz : ∀ z, w z = c z * D z + q z * dzbar c z := fun z => by
    simp only [hw, hu]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hdc]
  have hwc : Continuous w := continuous_finsetSum F fun x hx => huc x hx
  have hwL : tsupport w ⊆ L := closure_minimal (fun z hz => by
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact mem_biUnion hx (hus x (subset_tsupport _ hne))) hLc.isClosed
  have hwint : ∫ z, w z = -Real.pi * ∑ x ∈ F, r x := by
    rw [hw, integral_finsetSum F fun x hx => (huc x hx).integrable_of_hasCompactSupport
      ((isCompact_closedBall x ε).of_isClosed_subset (isClosed_tsupport _) (hus x)),
      Finset.sum_congr rfl huint, Finset.mul_sum]
  have hunf := h.integral_cutoff_periodize hχ.contDiff.continuous hχ.hasCompactSupport
    hχ.tsupport_subset hχ.periodize_eq hwc (hLc.of_isClosed_subset (isClosed_tsupport _) hwL)
    (hwL.trans hLU)
  have hcount := h.countable
  have hsing : ∀ a : ℂ, ∀ᵐ z : ℂ, z ≠ a := fun a => compl_mem_ae_iff.2 (measure_singleton a)
  have hae : ∀ᵐ z : ℂ, ∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z :=
    (ae_ball_iff F.countable_toSet).2 fun x _ => ae_all_iff.2 fun γ =>
      (hsing (moebius (ι γ) x)).mono fun z hz => hz.symm
  have hint : ∀ G : ℂ → ℂ, ContinuousOn G upperHalfPlaneSet → Integrable fun z => χ z • G z :=
    fun G hG => (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul hG) isOpen_upperHalfPlaneSet
      ((tsupport_smul_subset_left χ G).trans hχ.tsupport_subset)).integrable_of_hasCompactSupport
      hχ.hasCompactSupport.smul_right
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
    rw [finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hS' γ (hwL (subset_tsupport _
      fun hn => hγ (by simp only [hn, smul_zero]))), hpz, hTS, hdS]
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
  rw [← hwint, ← hunf, key, integral_sub (hint D hD) (hint _
    (continuousOn_dz isOpen_upperHalfPlaneSet hpd).2), hst, sub_zero]

/-- **The residue theorem for meromorphic forms**: the sum of the residues of an invariant
meromorphic form with simple poles is zero. -/
theorem sum_residue_eq_zero (h : IsProperCocompact ι) (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1) {q r : ℂ → ℂ}
    (hq : ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) → AnalyticAt ℂ q z)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) →
      q (moebius (ι γ) z) * deriv (moebius (ι γ)) z = q z)
    (hpole : ∀ x ∈ F, ∃ s, AnalyticAt ℂ s x ∧ ∀ᶠ z in 𝓝[≠] x, q z = r x / (z - x) + s z) :
    ∑ x ∈ F, r x = 0 := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := h.exists_cutoff
  have key := IsCutoff.integral_eq_neg_sum_residue (D := 0) h ⟨h1, h2, h3, h4, h5⟩ hU hF
    (fun z hz hn => (hq z hz hn).contDiffAt.restrict_scalars ℝ) hinv (fun x hx => by
      obtain ⟨s, hs, hs'⟩ := hpole x hx
      exact ⟨s, hs.contDiffAt.restrict_scalars ℝ, hs'⟩) continuousOn_const fun z hz hn => by
        rw [dzbar_eq_wirtingerBar,
          (wirtinger_of_differentiableAt (hq z hz hn).differentiableAt).2, Pi.zero_apply]
  simpa [Real.pi_ne_zero] using key

/-- A continuous invariant density that is not negative and has integral zero over the quotient
vanishes. -/
theorem IsCutoff.eq_zero_of_integral (hχ : IsCutoff ι χ) {η : ℂ → ℝ}
    (hη : ContinuousOn η upperHalfPlaneSet) (hη0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ η z)
    (hi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, η (moebius (ι γ) z) = 0 → η z = 0)
    (hint : ∫ z, χ z * η z = 0) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : η z = 0 := by
  have hc : Continuous fun z => χ z * η z :=
    ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.mul hη)
      isOpen_upperHalfPlaneSet (tsupport_mul_subset_left.trans hχ.tsupport_subset)
  have h0 : ∀ z, 0 ≤ χ z * η z := fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · exact mul_nonneg (hχ.nonneg z) (hη0 z hz)
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  have hz0 : (fun z => χ z * η z) = 0 :=
    (hc.ae_eq_iff_eq volume continuous_const).1 ((integral_eq_zero_iff_of_nonneg h0
      (hc.integrable_of_hasCompactSupport hχ.hasCompactSupport.mul_right)).1 hint)
  obtain ⟨γ, hγ⟩ : ∃ γ, χ (moebius (ι γ) z) ≠ 0 := by
    by_contra! hn
    have := hχ.periodize_eq z hz
    simp [periodize, hn] at this
  refine hi γ z hz ?_
  simpa [hγ] using congrFun hz0 (moebius (ι γ) z)

end FurtherTheory.Faithful
