/-
Stokes' theorem on a quotient of the half-plane for forms with one pole.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Average
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Stokes' theorem with one pole

An invariant form of type `(1, 0)` on a closed quotient of the half-plane may have one singular
point, at which it is the sum of a form of class `C¹` and a meromorphic one.  If its derivative `∂̄`
extends continuously to the singular point, the integral of this derivative over the quotient is
`-π` times the residue.

## Main results

* `LaszloHitchin.integral_bump_eq_residue`: the local form of the theorem.
* `LaszloHitchin.integral_cutoff_eq_residue`: Stokes' theorem with one pole.
-/

open Complex MeasureTheory Set Filter Topology Metric
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Real

noncomputable section

namespace LaszloHitchin

/-- A bump function against a function that is the sum of one of class `C¹` and a meromorphic one:
the integral of `∂̄` of the product off the pole. -/
theorem integral_bump_eq_residue {ψ E H : ℂ → ℂ} {p v : ℂ} {r R : ℝ} (hr : 0 < r)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ ball p R)
    (h1 : ∀ z ∈ closedBall p r, ψ =ᶠ[𝓝 z] fun _ => 1) (hE : ContDiffOn ℝ 1 E (ball p R))
    (hH : DifferentiableOn ℂ H (ball p R \ {p})) (hv : (∮ z in C(p, r), H z) = 2 * π * I * v) :
    ∫ z, (ψ z * dzbar E z + dzbar ψ z * (E z + H z)) = -(π * v) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall p R).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans ball_subset_closedBall)
  have hd : Continuous (dzbar ψ) := continuousOn_univ.1 (continuousOn_dz isOpen_univ
    hψ1.contDiffOn).2
  have hds : tsupport (dzbar ψ) ⊆ tsupport ψ := closure_minimal (fun z hz => by_contra fun hn =>
    hz (dz_of_notMem_tsupport hn).2) (isClosed_tsupport _)
  have hdc : HasCompactSupport (dzbar ψ) := hc.of_isClosed_subset (isClosed_tsupport _) hds
  have i1 : Integrable fun z => dzbar E z * ψ z :=
    integrable_mul_of_tsupport_subset isOpen_ball (continuousOn_dz isOpen_ball hE).2
      hψ.continuous hc hs
  have i2 : Integrable fun z => E z * dzbar ψ z :=
    integrable_mul_of_tsupport_subset isOpen_ball hE.continuousOn hd hdc (hds.trans hs)
  have i3 : Integrable fun z => H z * dzbar ψ z := by
    have hsub : tsupport (dzbar ψ) ⊆ ball p R \ {p} := fun z hz => ⟨hs (hds hz), fun hzp => by
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
      filter_upwards [(h1 z (by rw [hzp]; exact mem_closedBall_self hr.le)).eventually_nhds]
        with y hy
      rw [(dz_congr hy).2]
      simp [dzbar]⟩
    exact integrable_mul_of_tsupport_subset (isOpen_ball.sdiff isClosed_singleton)
      hH.continuousOn hd hdc hsub
  have e1 := (integral_wirtinger_mul_eq_neg isOpen_ball hE hψ1 hc hs).2
  have e2 := integral_wirtingerBar_mul_of_punctured hr hψ1 hs h1 hH
  rw [← dzbar_eq_wirtingerBar, ← dzbar_eq_wirtingerBar] at e1
  rw [← dzbar_eq_wirtingerBar, hv] at e2
  have e3 : ∀ z, ψ z * dzbar E z + dzbar ψ z * (E z + H z) =
      dzbar E z * ψ z + E z * dzbar ψ z + H z * dzbar ψ z := fun z => by ring
  simp only [e3]
  have e5 := integral_add (i1.add i2) i3
  simp only [Pi.add_apply] at e5
  rw [e5, integral_add i1 i2, e1, neg_add_cancel, zero_add]
  have e4 : ∫ z, H z * dzbar ψ z = ∫ z, dzbar ψ z * H z := by simp only [mul_comm]
  rw [e4]
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  refine mul_left_cancel₀ hI (e2.trans ?_)
  ring

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {p : ℂ}

/-- The translates of a small disc round a point with trivial stabiliser are disjoint. -/
theorem eventually_eq_one (h : IsProperCocompact ι) (hp : p ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) p = p → γ = 1) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (p, p), ∀ γ, moebius (ι γ) x.1 = x.2 → γ = 1 := by
  obtain ⟨L, hL, hLn, hLU⟩ := exists_compact_between (isCompact_singleton (x := p))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hp)
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hp
  have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 (p, p), ∀ γ ∈ S, moebius (ι γ) x.1 = x.2 → γ = 1 :=
    (Finset.eventually_all S).2 fun γ _ => by
      by_cases hγ : γ = 1
      · exact Eventually.of_forall fun _ _ => hγ
      have hm : ContinuousAt (moebius (ι γ)) p :=
        ((contDiffOn_moebius _).contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp)).continuousAt
      exact (((ContinuousAt.comp (f := Prod.fst) (x := (p, p)) hm
        continuousAt_fst).ne_iff_eventually_ne continuousAt_snd).1 fun e => hγ (hfree γ e)).mono
        fun x hx e => (hx e).elim
  filter_upwards [h1, continuousAt_fst.eventually hS,
    continuousAt_snd.eventually (mem_interior_iff_mem_nhds.1 (hLn rfl))] with x hx hxS hxL γ e
  exact hx γ (hxS γ (by rw [e]; exact hxL)) e

/-- The derivative `∂̄` of an invariant form of type `(1, 0)` is an invariant density. -/
theorem norm_deriv_sq_smul_dzbar (h : IsProperCocompact ι) (hp : p ∈ upperHalfPlaneSet)
    {W : ℂ → ℂ} (hW : ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z → ContDiffAt ℝ 1 W z)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z →
      W (moebius (ι γ) z) * deriv (moebius (ι γ)) z = W z) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hzp : OffOrbit ι p z) :
    ‖deriv (moebius (ι γ)) z‖ ^ 2 • dzbar W (moebius (ι γ) z) = dzbar W z := by
  have hn := isOpen_upperHalfPlaneSet.mem_nhds hz
  have e : (fun w => deriv (moebius (ι γ)) w * (W ∘ moebius (ι γ)) w) =ᶠ[𝓝 z] W := by
    have hc : ContinuousAt (fun w : ℂ => (p, w)) z := by fun_prop
    filter_upwards [hc.eventually (hzp.eventually_prod h hp hz)] with w hw
    rw [mul_comm]
    exact hinv γ w hw.2.1 hw.2.2
  have hd : DifferentiableAt ℂ (deriv (moebius (ι γ))) z :=
    ((differentiableOn_halfPlane_moebius (ι γ)).analyticOnNhd
      isOpen_upperHalfPlaneSet).deriv.differentiableOn.differentiableAt hn
  have hWγ := (hW _ (moebius_mem (ι γ) hz) (hzp.moebius_right hp hz γ)).differentiableAt one_ne_zero
  have hm := differentiableAt_moebius (ι γ) hz
  rw [← (dz_congr e).2, dzbar_mul hd (hWγ.comp z (hm.restrictScalars ℝ)), (dz_comp hWγ hm).2,
    Complex.real_smul, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self, smul_eq_mul]
  ring

/-- **Stokes' theorem with one pole.**  An invariant form `W dz` on the quotient by a group has its
only singular point at `p`, where it is the sum of a form of class `C¹` and a meromorphic one.  If
`∂̄ W` extends to a continuous density `G`, the integral of `G` over the quotient is `-π` times the
residue. -/
theorem integral_cutoff_eq_residue (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hp : p ∈ upperHalfPlaneSet) (hfree : ∀ γ, moebius (ι γ) p = p → γ = 1) {W G E H : ℂ → ℂ}
    (hW : ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z → ContDiffAt ℝ 1 W z)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z →
      W (moebius (ι γ) z) * deriv (moebius (ι γ)) z = W z)
    (hG : ContinuousOn G upperHalfPlaneSet)
    (hWG : ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z → dzbar W z = G z)
    (hE : ContDiffAt ℝ 1 E p) (hH : MeromorphicAt H p)
    (hEH : ∀ᶠ z in 𝓝[≠] p, W z = E z + H z) :
    ∫ z, χ z • G z = -(π * TopologicalRecursion.residue H p) := by
  have hU := isOpen_upperHalfPlaneSet
  -- a small disc
  have hev : ∀ᶠ z in 𝓝 p, z ∈ upperHalfPlaneSet ∧ ContDiffAt ℝ 1 E z ∧
      (z ≠ p → AnalyticAt ℂ H z ∧ W z = E z + H z) := by
    filter_upwards [hU.mem_nhds hp, hE.eventually (by simp),
      eventually_nhdsWithin_iff.1 (hH.eventually_analyticAt.and hEH)] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨R, hR, hball, hone⟩ : ∃ R > 0, (∀ z ∈ ball p R, z ∈ upperHalfPlaneSet ∧
      ContDiffAt ℝ 1 E z ∧ (z ≠ p → AnalyticAt ℂ H z ∧ W z = E z + H z)) ∧
      ∀ z ∈ ball p R, ∀ γ, moebius (ι γ) z ∈ ball p R → γ = 1 := by
    have h1 := eventually_eq_one h hp hfree
    rw [nhds_prod_eq] at h1
    obtain ⟨R₁, hR₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 hev
    obtain ⟨R₂, hR₂, h3⟩ := (Metric.nhds_basis_ball.prod_self.eventually_iff).1 h1
    refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun z hz => h2 z (ball_subset_ball (min_le_left _ _) hz),
      fun z hz γ hγ => h3 (x := (z, moebius (ι γ) z)) ⟨ball_subset_ball (min_le_right _ _) hz,
        ball_subset_ball (min_le_right _ _) hγ⟩ γ rfl⟩
  have hbU : ball p R ⊆ upperHalfPlaneSet := fun z hz => (hball z hz).1
  have hoff : ∀ z ∈ ball p R, z ≠ p → OffOrbit ι p z := fun z hz hzp γ hγ => hzp (by
    have h1 := hone p (mem_ball_self hR) γ (hγ ▸ hz)
    rw [← hγ, h1, map_one, moebius_one hp])
  obtain ⟨r, hrr, hr, hrR⟩ := ((TopologicalRecursion.hasCircleResidue_residue hH).and
    ((eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < R / 2 by positivity))))).exists
  -- the bump function and the sum of its translates
  let φ : ContDiffBump p := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  set ψ : ℂ → ℂ := fun z => (φ z : ℂ) with hψ
  have hψd : ContDiff ℝ ∞ ψ := ofRealCLM.contDiff.comp φ.contDiff
  have hψs : tsupport ψ ⊆ ball p R := by
    refine (closure_minimal (fun z hz => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (show 3 * R / 4 < R by linarith))
    rw [← φ.tsupport_eq]
    exact subset_tsupport _ fun h => hz (by simp [hψ, h])
  have hψ1 : ∀ z ∈ ball p (R / 2), ψ z = 1 := fun z hz => by
    simp [hψ, φ.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hψ0 : ∀ z ∉ ball p R, ψ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  have hψc : HasCompactSupport ψ := (isCompact_closedBall p R).of_isClosed_subset
    (isClosed_tsupport _) (hψs.trans ball_subset_closedBall)
  have hψ11 : ContDiff ℝ 1 ψ := hψd.of_le (by simp)
  set Ψ : ℂ → ℂ := periodize ι fun _ : Γ => ψ with hΨ
  have hΨd : ContDiffOn ℝ 1 Ψ upperHalfPlaneSet := h.contDiffOn_periodize hψc.isCompact
    (hψs.trans hbU) (by simp) (fun _ => hψ11) fun _ => le_rfl
  have hΨγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, Ψ (moebius (ι γ) z) = Ψ z := fun γ z hz =>
    periodize_moebius (fun _ => ψ) γ hz
  have hΨ1 : ∀ z ∈ ball p (R / 2), Ψ z = 1 := fun z hz => by
    have hz' := ball_subset_ball (show R / 2 ≤ R by linarith) hz
    rw [hΨ, periodize, finsum_eq_single _ 1 fun γ hγ => hψ0 _ fun hm => hγ (hone z hz' γ hm),
      map_one, moebius_one (hbU hz'), hψ1 z hz]
  have hΨn : ∀ z ∈ upperHalfPlaneSet, ¬ OffOrbit ι p z → Ψ =ᶠ[𝓝 z] fun _ => 1 :=
    fun z hz hzp => by
      obtain ⟨γ, rfl⟩ : ∃ γ, moebius (ι γ) p = z := by simpa [OffOrbit] using hzp
      have hc : ContinuousAt (moebius (ι γ⁻¹)) (moebius (ι γ) p) :=
        ((contDiffOn_moebius _).contDiffAt (hU.mem_nhds hz)).continuousAt
      have hb : ball p (R / 2) ∈ 𝓝 (moebius (ι γ⁻¹) (moebius (ι γ) p)) := by
        rw [map_inv, moebius_inv_moebius _ hp]
        exact ball_mem_nhds p (by positivity)
      filter_upwards [hc.preimage_mem_nhds hb, hU.mem_nhds hz] with w hw hwU
      rw [← hΨγ γ⁻¹ w hwU, hΨ1 _ hw]
  -- the regular part
  set a : ℂ → ℂ := fun z => (1 - Ψ z) * W z with ha
  have ha0 : ∀ z ∈ upperHalfPlaneSet, ¬ OffOrbit ι p z → a =ᶠ[𝓝 z] fun _ => 0 :=
    fun z hz hzp => (hΨn z hz hzp).mono fun w hw => by simp [ha, hw]
  have had : ContDiffOn ℝ 1 a upperHalfPlaneSet := fun z hz => by
    by_cases hzp : OffOrbit ι p z
    · exact ((contDiffAt_const.sub (hΨd.contDiffAt (hU.mem_nhds hz))).mul
        (hW z hz hzp)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (ha0 z hz hzp)).contDiffWithinAt
  have hst := hχ.integral_dzbar_eq_zero h had fun γ z hz => by
    by_cases hzp : OffOrbit ι p z
    · simp only [ha, hΨγ γ z hz, mul_assoc, hinv γ z hz hzp]
    · simp only [ha, hΨγ γ z hz, (hΨn z hz hzp).eq_of_nhds, sub_self, zero_mul]
  -- the density on the disc
  set q : ℂ → ℂ := fun z => ψ z * G z + dzbar ψ z * W z with hq
  have hdψ : ∀ z ∉ tsupport ψ, dzbar ψ z = 0 := fun z hz => (dz_of_notMem_tsupport hz).2
  have hdψ0 : dzbar ψ =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := p) (half_pos hR))] with z hz
    rw [(dz_congr (g := fun _ => (1 : ℂ)) (eventually_of_mem (isOpen_ball.mem_nhds hz) hψ1)).2]
    simp [dzbar]
  have hdψc : Continuous (dzbar ψ) := continuousOn_univ.1 (continuousOn_dz isOpen_univ
    hψ11.contDiffOn).2
  have hqs : tsupport q ⊆ tsupport ψ := closure_minimal (fun z hz => by_contra fun hn => hz (by
    simp [hq, hdψ z hn, image_eq_zero_of_notMem_tsupport hn])) (isClosed_tsupport _)
  have hqc : Continuous q := by
    refine ContinuousOn.continuous_of_tsupport_subset (fun z hz => ?_) isOpen_ball (hqs.trans hψs)
    refine ContinuousAt.continuousWithinAt (((hψd.continuous.continuousAt).mul
      (hG.continuousAt (hU.mem_nhds (hbU hz)))).add ?_)
    rcases eq_or_ne z p with rfl | hzp
    · exact (continuousAt_const (y := (0 : ℂ))).congr (hdψ0.mono fun w hw => by simp [hw])
    · exact hdψc.continuousAt.mul (hW z (hbU hz) (hoff z hz hzp)).continuousAt
  have hunf := h.integral_cutoff_periodize hχ.contDiff.continuous hχ.hasCompactSupport
    hχ.tsupport_subset hχ.periodize_eq hqc (hψc.of_isClosed_subset (isClosed_tsupport _) hqs)
    (hqs.trans (hψs.trans hbU))
  -- almost all points are off the orbit
  have hae : ∀ᵐ z : ℂ, OffOrbit ι p z := by
    have := h.countable
    refine (countable_range fun γ => moebius (ι γ) p).ae_notMem volume |>.mono
      fun z hz γ hγ => hz ⟨γ, hγ⟩
  have hGi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z →
      ‖deriv (moebius (ι γ)) z‖ ^ 2 • G (moebius (ι γ) z) = G z := fun γ z hz hzp => by
    rw [← hWG z hz hzp, ← hWG _ (moebius_mem _ hz) (hzp.moebius_right hp hz γ)]
    exact norm_deriv_sq_smul_dzbar h hp hW hinv γ hz hzp
  have hsum : ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z →
      ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) = G z - dzbar a z := by
    intro z hz hzp
    obtain ⟨S, hS, hS'⟩ := h.exists_finset_periodize (V := ℂ) hψc.isCompact (hψs.trans hbU) hz
    have h1 := (h.dz_periodize (Φ := fun _ : Γ => ψ) hψc.isCompact (hψs.trans hbU)
      (fun _ => hψ11) (fun _ => le_rfl) hz).2
    have h2 : Ψ z = ∑ γ ∈ S, ψ (moebius (ι γ) z) := (hS' (fun _ => ψ) fun _ => le_rfl).eq_of_nhds
    rw [finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hS γ (by_contra fun hn => hγ (by
      simp only [hdψ _ hn, smul_zero]))] at h1
    have hΨz : DifferentiableAt ℝ Ψ z := (hΨd.contDiffAt (hU.mem_nhds hz)).differentiableAt
      one_ne_zero
    have h3 : dzbar a z = (1 - Ψ z) * G z - dzbar Ψ z * W z := by
      have hc : dzbar (fun _ : ℂ => (1 : ℂ)) z = 0 := by simp [dzbar]
      have h4 := (wirtinger_mul ((differentiableAt_const 1).fun_sub hΨz)
        ((hW z hz hzp).differentiableAt one_ne_zero)).2
      simp only [← dzbar_eq_wirtingerBar] at h4
      refine h4.trans ?_
      rw [hWG z hz hzp, dzbar_sub (differentiableAt_const 1) hΨz, hc]
      ring
    rw [finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hS γ (by_contra fun hn => hγ (by
      simp only [image_eq_zero_of_notMem_tsupport fun hm => hn (hqs hm), smul_zero])), h3, h2, h1]
    have h4 : ∀ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) =
        ψ (moebius (ι γ) z) * G z +
          conj (deriv (moebius (ι γ)) z) • dzbar ψ (moebius (ι γ) z) * W z := fun γ => by
      rw [← hGi γ z hz hzp, ← hinv γ z hz hzp, hq]
      simp only [Complex.real_smul, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self, smul_eq_mul]
      ring
    simp only [h4, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have h1 : ∫ z, q z = ∫ z, χ z • G z := by
    have i1 := integrable_cutoff hχ hG
    have i2 := integrable_cutoff hχ (continuousOn_dz hU had).2
    rw [← hunf, ← sub_zero (∫ z, χ z • G z), ← hst, ← integral_sub i1 i2]
    refine integral_congr_ae (hae.mono fun z hz => ?_)
    by_cases hzχ : χ z = 0
    · simp [hzχ]
    · simp only [hsum z (hχ.tsupport_subset (subset_tsupport _ hzχ)) hz, smul_sub]
  rw [← h1, ← integral_bump_eq_residue (ψ := ψ) (E := E) (H := H) hr hψd hψs (fun z hz => ?_)
    (fun z hz => (hball z hz).2.1.contDiffWithinAt) (fun z hz =>
      ((hball z hz.1).2.2 hz.2).1.differentiableAt.differentiableWithinAt) hrr.2]
  · refine integral_congr_ae ?_
    filter_upwards [(countable_singleton p).ae_notMem volume] with z hz
    by_cases hzb : z ∈ tsupport ψ
    · have h2 := hball z (hψs hzb)
      have hzp := hoff z (hψs hzb) hz
      have h3 : dzbar E z = G z := by
        have e : W =ᶠ[𝓝 z] E + H := by
          filter_upwards [isOpen_ball.mem_nhds (hψs hzb), isOpen_compl_singleton.mem_nhds hz]
            with w hw hwp
          exact ((hball w hw).2.2 hwp).2
        have hHz := (h2.2.2 hz).1.differentiableAt
        rw [← hWG z h2.1 hzp, (dz_congr e).2, (dz_add (h2.2.1.differentiableAt one_ne_zero)
          (hHz.restrictScalars ℝ)).2, dzbar_eq_wirtingerBar H,
          (wirtinger_of_differentiableAt hHz).2, add_zero]
      simp only [hq, h3, (h2.2.2 hz).2]
    · simp [hq, hdψ z hzb, image_eq_zero_of_notMem_tsupport hzb]
  · exact eventually_of_mem (isOpen_ball.mem_nhds ((mem_closedBall.1 hz).trans_lt hrR)) hψ1

end LaszloHitchin
