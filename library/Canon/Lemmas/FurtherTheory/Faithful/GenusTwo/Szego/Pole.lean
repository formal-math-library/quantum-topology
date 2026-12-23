/-
Integrals over the quotient of the half-plane of densities with simple poles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness

/-!
# Densities with simple poles on a quotient of the half-plane

The integral over the quotient of `∂̄` of an invariant form `c(z) dz / (z - p)` with finitely many
simple poles is `-π` times the sum of its residues `c(p)`.  The coefficients `c` need not be
holomorphic, so the density may have poles too.

## Main results

* `FurtherTheory.Faithful.IsCutoff.integral_finsum`: unfolding for integrable densities.
* `FurtherTheory.Faithful.IsCutoff.integral_eq_residue`: the residue theorem.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- **Unfolding** for integrable densities with compact support. -/
theorem IsCutoff.integral_finsum (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {q : ℂ → V} (hq : Integrable q) (hqL : Function.support q ⊆ L) :
    Integrable (fun z => χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z)) ∧
      ∫ z, χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) = ∫ z, q z := by
  classical
  have hχK := hχ.hasCompactSupport.isCompact
  obtain ⟨S₁, hS₁⟩ := h.exists_finset hχK hχ.tsupport_subset hL hLU
  obtain ⟨S₂, hS₂⟩ := h.exists_finset hL hLU hχK hχ.tsupport_subset
  set T := S₁ ∪ S₂.image (·⁻¹) with hT
  have hq0 : ∀ z ∉ L, q z = 0 := fun z hz => by_contra fun hn => hz (hqL hn)
  have hχ0 : ∀ z ∉ upperHalfPlaneSet, χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)
  have hsum : ∀ z, χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) =
      ∑ γ ∈ T, χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := by
    intro z
    by_cases hz : χ z = 0
    · simp [hz]
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun γ hγ => Finset.mem_union_left _
      (hS₁ z (subset_tsupport _ hz) γ (by_contra fun hn => hγ (by simp [hq0 _ hn]))),
      Finset.smul_sum]
  obtain ⟨C, hC⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχ.hasCompactSupport
  have hint : ∀ γ ∈ T, Integrable fun z =>
      χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := by
    intro γ _
    have h1 := integrableOn_comp_moebius (ι γ) hq.integrableOn
    have h2 : IntegrableOn (fun z => χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z))
        upperHalfPlaneSet :=
      h1.bdd_smul C hχ.contDiff.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    exact (integrableOn_iff_integrable_of_support_subset fun z hz => by_contra fun hn =>
      hz (by simp [hχ0 z hn])).1 h2
  refine ⟨by rw [funext hsum]; exact integrable_finsetSum _ hint, ?_⟩
  rw [funext hsum, integral_finsetSum _ hint]
  have hstep : ∀ γ ∈ T, ∫ z, χ z • ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) =
      ∫ z, χ (moebius (ι γ⁻¹) z) • q z := by
    intro γ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet) fun z hz => by
        simp [hχ0 z hz],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet)
        (f := fun z => χ (moebius (ι γ⁻¹) z) • q z) fun z hz => by
        simp [hq0 z fun hm => hz (hLU hm)],
      ← setIntegral_comp_moebius (ι γ) fun z => χ (moebius (ι γ⁻¹) z) • q z]
    refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
    simp only [map_inv, moebius_inv_moebius _ hz, smul_comm (χ z)]
  have hint2 : ∀ γ ∈ T, Integrable fun z => χ (moebius (ι γ⁻¹) z) • q z := fun γ _ =>
    hq.bdd_smul C (hχ.contDiff.continuous.measurable.comp
      (measurable_moebius _)).aestronglyMeasurable (Eventually.of_forall fun z => hC _)
  rw [Finset.sum_congr rfl hstep, ← integral_finsetSum _ hint2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : q z = 0
  · simp [hz]
  have hzL := hqL hz
  simp only [← Finset.sum_smul]
  rw [← Finset.sum_image (f := fun γ => χ (moebius (ι γ) z)) fun a _ b _ e => inv_injective e]
  suffices ∑ γ ∈ T.image (·⁻¹), χ (moebius (ι γ) z) = 1 by rw [this, one_smul]
  have e := hχ.periodize_eq z (hLU hzL)
  rw [periodize, finsum_eq_sum_of_support_subset (s := T.image (·⁻¹)) _ fun γ hγ => by
    refine Finset.mem_image.2 ⟨γ⁻¹, Finset.mem_union_right _ (Finset.mem_image.2
      ⟨γ, hS₂ z hzL γ (subset_tsupport _ fun hn => hγ (by simp [hn])), rfl⟩),
      inv_inv γ⟩] at e
  exact_mod_cast e

/-- A simple pole times a function of class `C¹` with compact support. -/
theorem integral_dzbar_div_sub {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (p : ℂ) : Integrable (fun z => dzbar f z / (z - p)) ∧ ∫ z, dzbar f z / (z - p) = -π * f p := by
  have hg : ContDiff ℝ 1 fun z => f (z + p) := hf.comp (contDiff_id.add contDiff_const)
  have hgc : HasCompactSupport fun z => f (z + p) := hc.comp_homeomorph (Homeomorph.addRight p)
  have hd : ∀ z, wirtingerBar (fun z => f (z + p)) z = dzbar f (z + p) := fun z => by
    rw [dzbar, wirtingerBar, fderiv_comp_add_right]
    simp only [smul_eq_mul]
    ring
  have hcont : Continuous (dzbar f) := continuousOn_univ.1 (continuousOn_dz isOpen_univ
    hf.contDiffOn).2
  have hcs : HasCompactSupport (dzbar f) := by
    rw [dzbar_eq_wirtingerBar]; exact (hasCompactSupport_wirtinger hc).2
  have e : ∫ z, dzbar f z / (z - p) = ∫ z, wirtingerBar (fun z => f (z + p)) z / z := by
    rw [← integral_add_right_eq_self (fun z => dzbar f z / (z - p)) p]
    simp only [hd, add_sub_cancel_right]
  refine ⟨?_, by rw [e, integral_wirtingerBar_div hg hgc, zero_add]⟩
  have h1 : Integrable fun z => dzbar f (z + p) / z := by
    have := locallyIntegrable_inv.integrable_smul_left_of_hasCompactSupport
      (hcont.comp (continuous_add_const p)) (hcs.comp_homeomorph (Homeomorph.addRight p))
    simpa [smul_eq_mul, div_eq_mul_inv, Function.comp_def] using this
  simpa using h1.comp_sub_right p

/-- The residue theorem for scalar densities. -/
private theorem integral_eq_residue_scalar (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    {F : Finset ℂ} (hFU : ∀ p ∈ F, p ∈ upperHalfPlaneSet)
    (hF : ∀ p ∈ F, ∀ γ, moebius (ι γ) p ∈ F → γ = 1) {a D : ℂ → ℂ} {c : ℂ → ℂ → ℂ}
    (ha : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ F) →
      ContDiffAt ℝ 1 a z ∧ D z = dzbar a z)
    (hinv : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ F) →
      ∀ γ, a (moebius (ι γ) z) * deriv (moebius (ι γ)) z = a z)
    (hc : ∀ p ∈ F, ContDiffAt ℝ 1 (c p) p)
    (hca : ∀ p ∈ F, ∀ᶠ z in 𝓝[≠] p, a z = c p z / (z - p)) :
    Integrable (fun z => χ z • D z) ∧ ∫ z, χ z • D z = -π * ∑ p ∈ F, c p p := by
  classical
  have hU := isOpen_upperHalfPlaneSet
  -- cut-offs around the poles
  have hφ : ∀ p ∈ F, ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ upperHalfPlaneSet ∧ φ =ᶠ[𝓝 p] 1 ∧ (∀ z ∈ tsupport φ, ContDiffAt ℝ 1 (c p) z) ∧
      ∀ z ∈ tsupport φ, z ≠ p → a z = c p z / (z - p) ∧ ∀ γ, moebius (ι γ) z ∉ F := by
    intro p hp
    have h1 : ∀ᶠ z in 𝓝 p, z ∈ upperHalfPlaneSet ∧ ContDiffAt ℝ 1 (c p) z :=
      Filter.Eventually.and (hU.mem_nhds (hFU p hp)) ((hc p hp).eventually (by simp))
    have h2 : ∀ᶠ z in 𝓝[≠] p, ∀ w ∈ F, ∀ γ, moebius (ι γ) z ≠ w :=
      (Finset.eventually_all F).2 fun w hw =>
        (eventually_moebius_ne h (hFU w hw) (hFU p hp)).mono fun z hz => hz.2
    have h3 := eventually_nhdsWithin_iff.1 ((hca p hp).and h2)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h3)
    let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
    have hs : tsupport b ⊆ Metric.ball p r := by
      rw [b.tsupport_eq]; exact Metric.closedBall_subset_ball (by simp only [b]; linarith)
    exact ⟨b, b.contDiff, b.hasCompactSupport, fun z hz => (hb z (hs hz)).1.1, b.eventuallyEq_one,
      fun z hz => (hb z (hs hz)).1.2, fun z hz hne => ⟨((hb z (hs hz)).2 hne).1, fun γ hγ =>
        ((hb z (hs hz)).2 hne).2 _ hγ γ rfl⟩⟩
  choose! φ hφd hφc hφU hφ1 hcφ haφ using hφ
  -- the poles, cut off
  set f : ℂ → ℂ → ℂ := fun p z => φ p z * c p z with hf
  have hfs : ∀ p ∈ F, tsupport (f p) ⊆ tsupport (φ p) := fun p _ =>
    closure_mono fun z (hz : f p z ≠ 0) hn => hz (by simp [hf, hn])
  have hfd : ∀ p ∈ F, ContDiff ℝ 1 (f p) := fun p hp => contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport (φ p)
    · exact (ofRealCLM.contDiff.contDiffAt.comp z
        ((hφd p hp).contDiffAt.of_le (by norm_num))).mul (hcφ p hp z hz)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      exact notMem_tsupport_iff_eventuallyEq.1 fun hm => hz (hfs p hp hm)
  have hfc : ∀ p ∈ F, HasCompactSupport (f p) := fun p hp =>
    (hφc p hp).of_isClosed_subset (isClosed_tsupport _) (hfs p hp)
  set q : ℂ → ℂ := fun z => ∑ p ∈ F, dzbar (f p) z / (z - p) with hq
  have hqi : Integrable q := integrable_finsetSum _ fun p hp =>
    (integral_dzbar_div_sub (hfd p hp) (hfc p hp) p).1
  have hqs : ∫ z, q z = -π * ∑ p ∈ F, c p p := by
    rw [hq, integral_finsetSum _ fun p hp => (integral_dzbar_div_sub (hfd p hp) (hfc p hp) p).1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(integral_dzbar_div_sub (hfd p hp) (hfc p hp) p).2, hf]
    simp [(hφ1 p hp).self_of_nhds]
  set L : Set ℂ := ⋃ p ∈ F, tsupport (φ p) with hL
  have hLc : IsCompact L := F.isCompact_biUnion fun p hp => (hφc p hp).isCompact
  have hLU : L ⊆ upperHalfPlaneSet := iUnion₂_subset hφU
  have hqL : Function.support q ⊆ L := fun z hz => by_contra fun hn => hz (Finset.sum_eq_zero
    fun p hp => by
      rw [(dz_of_notMem_tsupport fun hm => hn (mem_biUnion hp (hfs p hp hm))).2, zero_div])
  -- the sum of the translates of the cut-offs
  set ψ : ℂ → ℂ := fun z => ∑ p ∈ F, (φ p z : ℂ) with hψ
  have hψd : ContDiff ℝ ∞ ψ := ContDiff.sum fun p hp => ofRealCLM.contDiff.comp (hφd p hp)
  have hψL : tsupport ψ ⊆ L := closure_minimal (fun z hz => by_contra fun hn => hz
    (Finset.sum_eq_zero fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport fun hm => hn (mem_biUnion hp hm), ofReal_zero]))
    hLc.isClosed
  set Φ : ℂ → ℂ := periodize ι fun _ => ψ with hΦ
  have hΦd : ContDiffOn ℝ ∞ Φ upperHalfPlaneSet :=
    h.contDiffOn_periodize hLc hLU le_rfl (fun _ => hψd) fun _ => hψL
  have hΦi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, Φ (moebius (ι γ) z) = Φ z := fun γ z hz =>
    periodize_moebius _ γ hz
  have hpole : ∀ p ∈ F, ∀ w ∈ upperHalfPlaneSet, w ∈ tsupport (φ p) →
      (∃ γ, moebius (ι γ) w ∈ F) → w = p := fun p hp w hw hm ⟨γ, hγ⟩ =>
    by_contra fun hne => (haφ p hp w hm hne).2 γ hγ
  have hΦ1 : ∀ z ∈ upperHalfPlaneSet, (∃ γ, moebius (ι γ) z ∈ F) → Φ =ᶠ[𝓝 z] 1 := by
    rintro z hz ⟨γ₀, h0⟩
    obtain ⟨S, hS, hSe⟩ := h.exists_finset_periodize (V := ℂ) hLc hLU hz
    have hγ : ∀ γ, (fun w => ψ (moebius (ι γ) w)) =ᶠ[𝓝 z] fun _ => if γ = γ₀ then 1 else 0 := by
      intro γ
      have hct : Tendsto (moebius (ι γ)) (𝓝 z) (𝓝 (moebius (ι γ) z)) :=
        (differentiableAt_moebius _ hz).continuousAt
      have hp : ∀ p ∈ F, ∀ᶠ w in 𝓝 (moebius (ι γ) z), φ p w =
          if γ = γ₀ ∧ p = moebius (ι γ₀) z then 1 else 0 := by
        intro p hp
        by_cases hm : moebius (ι γ) z ∈ tsupport (φ p)
        · have e := hpole p hp _ (moebius_mem _ hz) hm ⟨γ₀ * γ⁻¹, by
            rwa [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right]⟩
          have e' : γ = γ₀ := by
            refine mul_inv_eq_one.1 (hF _ h0 _ ?_)
            rwa [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right, e]
          subst e'
          rw [if_pos ⟨rfl, e.symm⟩, e]
          exact hφ1 p hp
        · rw [if_neg]
          · exact notMem_tsupport_iff_eventuallyEq.1 hm
          · rintro ⟨rfl, rfl⟩
            exact hm (subset_tsupport _ (by simp [(hφ1 _ hp).self_of_nhds]))
      filter_upwards [hct.eventually ((Finset.eventually_all F).2 hp)] with w hw
      rw [hψ]
      simp only
      rw [Finset.sum_congr rfl fun p hp => by rw [hw p hp]]
      by_cases e : γ = γ₀
      · simp [e, apply_ite ((↑) : ℝ → ℂ), h0]
      · simp [e]
    have hS0 : γ₀ ∈ S := hS _ (mem_biUnion h0 (subset_tsupport _
      (by simp [(hφ1 _ h0).self_of_nhds])))
    filter_upwards [hSe (fun _ => ψ) fun _ => hψL, (Finset.eventually_all S).2 fun γ _ => hγ γ]
      with w hw hw'
    rw [hΦ, hw, Finset.sum_congr rfl hw']
    simp [hS0]
  -- the form without the poles
  have hz0 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ F) →
      ∀ᶠ w in 𝓝 z, w ∈ upperHalfPlaneSet ∧ ∀ γ, moebius (ι γ) w ∉ F := by
    intro z hz hn
    have h2 : ∀ᶠ w in 𝓝[≠] z, ∀ p ∈ F, w ∈ upperHalfPlaneSet ∧ ∀ γ, moebius (ι γ) w ≠ p :=
      (Finset.eventually_all F).2 fun p hp => eventually_moebius_ne h (hFU p hp) hz
    filter_upwards [eventually_nhdsWithin_iff.1 h2, hU.mem_nhds hz] with w hw hwU
    refine ⟨hwU, fun γ hγ => ?_⟩
    rcases eq_or_ne w z with rfl | hne
    · exact hn γ hγ
    · exact (hw hne _ hγ).2 γ rfl
  set a₂ : ℂ → ℂ := fun z => (1 - Φ z) * a z with ha₂
  have ha₂0 : ∀ z ∈ upperHalfPlaneSet, (∃ γ, moebius (ι γ) z ∈ F) → a₂ =ᶠ[𝓝 z] 0 :=
    fun z hz hex => (hΦ1 z hz hex).mono fun w hw => by simp [ha₂, hw]
  have ha₂d : ContDiffOn ℝ 1 a₂ upperHalfPlaneSet := fun z hz => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hex : ∃ γ, moebius (ι γ) z ∈ F
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (ha₂0 z hz hex)
    · exact (contDiffAt_const.sub ((hΦd.contDiffAt (hU.mem_nhds hz)).of_le (by norm_num))).mul
        (ha z hz fun γ hγ => hex ⟨γ, hγ⟩).1
  have ha₂i : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      a₂ (moebius (ι γ) z) * deriv (moebius (ι γ)) z = a₂ z := by
    intro γ z hz
    by_cases hex : ∃ γ, moebius (ι γ) z ∈ F
    · obtain ⟨γ₀, h0⟩ := hex
      rw [(ha₂0 z hz ⟨γ₀, h0⟩).self_of_nhds, (ha₂0 _ (moebius_mem (ι γ) hz) ⟨γ₀ * γ⁻¹, by
        rwa [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right]⟩).self_of_nhds]
      simp
    · rw [ha₂]
      simp only
      rw [hΦi γ z hz, mul_assoc, hinv z hz (fun γ hγ => hex ⟨γ, hγ⟩) γ]
  have h2 := hχ.integral_dzbar_eq_zero h ha₂d ha₂i
  have h2i : Integrable fun z => χ z • dzbar a₂ z :=
    Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul (continuousOn_dz hU ha₂d).2) hU
      ((tsupport_smul_subset_left _ _).trans hχ.tsupport_subset)) hχ.hasCompactSupport.smul_right
  obtain ⟨h1i, h1⟩ := hχ.integral_finsum h hLc hLU hqi hqL
  -- the derivative off the orbits of the poles
  have key : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ F) → D z =
      dzbar a₂ z + ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := by
    intro z hz hn
    rw [(ha z hz hn).2]
    obtain ⟨S, hS, hSe⟩ := h.exists_finset_periodize (V := ℂ) hLc hLU hz
    set G : ℂ → ℂ := fun x => ∑ p ∈ F, f p x / (x - p) with hG
    have hGd : ∀ x, x ∉ F → DifferentiableAt ℝ G x ∧ dzbar G x = q x := fun x hx => by
      have hd : ∀ p ∈ F, DifferentiableAt ℝ (fun x => f p x / (x - p)) x ∧
          dzbar (fun x => f p x / (x - p)) x = dzbar (f p) x / (x - p) := fun p hp => by
        have h1 : DifferentiableAt ℝ (f p) x := (hfd p hp).differentiable one_ne_zero x
        have h2 : DifferentiableAt ℂ (fun x : ℂ => (x - p)⁻¹) x :=
          (differentiableAt_fun_id.sub_const p).inv (sub_ne_zero.2 fun e => hx (e ▸ hp))
        simp only [div_eq_mul_inv]
        refine ⟨h1.mul (h2.restrictScalars ℝ), ?_⟩
        rw [dzbar_eq_wirtingerBar, dzbar_eq_wirtingerBar,
          (wirtinger_mul h1 (h2.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt h2).2,
          mul_zero, add_zero]
      refine ⟨DifferentiableAt.fun_sum fun p hp => (hd p hp).1, ?_⟩
      refine (dz_eq_of_hasFDerivAt (a := ∑ p ∈ F, dz (fun x => f p x / (x - p)) x)
        (HasFDerivAt.fun_sum fun p hp => (hd p hp).1.hasFDerivAt) fun v => ?_).2
      simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib, hq]
      exact Finset.sum_congr rfl fun p hp => by rw [fderiv_apply_eq_dz, (hd p hp).2]
    have hψG : ∀ x ∈ upperHalfPlaneSet, x ∉ F → ψ x * a x = G x := fun x hx hxF => by
      simp only [hψ, hG, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hm : x ∈ tsupport (φ p)
      · rw [(haφ p hp x hm fun e => hxF (e ▸ hp)).1, mul_div_assoc]
      · rw [hf]
        simp [image_eq_zero_of_notMem_tsupport hm]
    have hGm : ∀ γ, DifferentiableAt ℝ (fun w => deriv (moebius (ι γ)) w * G (moebius (ι γ) w)) z ∧
        dzbar (fun w => deriv (moebius (ι γ)) w * G (moebius (ι γ) w)) z =
          ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := fun γ => by
      have h1 : DifferentiableAt ℂ (deriv (moebius (ι γ))) z :=
        (((differentiableOn_halfPlane_moebius _).analyticOnNhd hU).deriv z hz).differentiableAt
      have h2 := hGd _ (hn γ)
      have h3 := dz_comp h2.1 (differentiableAt_moebius (ι γ) hz)
      have h4 : DifferentiableAt ℝ (G ∘ moebius (ι γ)) z :=
        h2.1.comp z ((differentiableAt_moebius _ hz).restrictScalars ℝ)
      refine ⟨(h1.restrictScalars ℝ).mul h4, ?_⟩
      have h5 := (wirtinger_mul (h1.restrictScalars ℝ) h4).2
      rw [(wirtinger_of_differentiableAt h1).2, zero_mul, zero_add, ← dzbar_eq_wirtingerBar,
        ← dzbar_eq_wirtingerBar, h3.2, h2.2, smul_eq_mul, ← mul_assoc] at h5
      rw [Complex.real_smul, ← normSq_eq_norm_sq, ← mul_conj]
      exact h5
    have he : a =ᶠ[𝓝 z] a₂ + fun w => ∑ γ ∈ S, deriv (moebius (ι γ)) w * G (moebius (ι γ) w) := by
      filter_upwards [hz0 z hz hn, hSe (fun _ => ψ) fun _ => hψL] with w hw hwS
      have e : Φ w * a w = ∑ γ ∈ S, deriv (moebius (ι γ)) w * G (moebius (ι γ) w) := by
        rw [hΦ, hwS, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← hψG _ (moebius_mem _ hw.1) (hw.2 γ), ← hinv w hw.1 hw.2 γ]
        ring
      simp only [Pi.add_apply, ha₂, ← e]
      ring
    rw [(dz_congr he).2, (dz_add ?_ (DifferentiableAt.fun_sum fun γ _ => (hGm γ).1)).2]
    · congr 1
      rw [finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hS γ (hqL fun hn => hγ (by
        simp [hn]))]
      refine (dz_eq_of_hasFDerivAt
        (a := ∑ γ ∈ S, dz (fun w => deriv (moebius (ι γ)) w * G (moebius (ι γ) w)) z)
        (HasFDerivAt.fun_sum fun γ _ => (hGm γ).1.hasFDerivAt) fun v => ?_).2
      simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun γ _ => by rw [fderiv_apply_eq_dz, (hGm γ).2]
    · exact (ha₂d.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hcount : volume {z : ℂ | z ∈ upperHalfPlaneSet ∧ ∃ γ, moebius (ι γ) z ∈ F} = 0 := by
    have := h.countable
    refine Set.Countable.measure_zero (Set.Countable.mono (s₂ := ⋃ γ, ⋃ p ∈ F,
      {moebius (ι γ)⁻¹ p}) ?_ (countable_iUnion fun γ => F.countable_toSet.biUnion
        fun p _ => countable_singleton _)) _
    rintro z ⟨hz, γ, hγ⟩
    exact mem_iUnion.2 ⟨γ, mem_biUnion hγ (moebius_inv_moebius _ hz).symm⟩
  have hae : (fun z => χ z • D z) =ᵐ[volume] fun z => χ z • dzbar a₂ z +
      χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) := by
    filter_upwards [compl_mem_ae_iff.2 hcount] with z hz
    by_cases hzU : z ∈ upperHalfPlaneSet
    · rw [← smul_add, key z hzU fun γ hγ => hz ⟨hzU, γ, hγ⟩]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hzU (hχ.tsupport_subset hm)]
  exact ⟨(h2i.add h1i).congr hae.symm, by
    rw [integral_congr_ae hae, integral_add h2i h1i, h2, h1, zero_add, hqs]⟩

/-- **The residue theorem** on the quotient: the integral of the `∂̄` of an invariant form of type
`(1, 0)` with simple poles at the orbits of finitely many inequivalent points is `-π` times the sum
of the residues. -/
theorem IsCutoff.integral_eq_residue (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {F : Finset ℂ} (hFU : ∀ p ∈ F, p ∈ upperHalfPlaneSet)
    (hF : ∀ p ∈ F, ∀ γ, moebius (ι γ) p ∈ F → γ = 1) {a D : ℂ → V} {c : ℂ → ℂ → V}
    (ha : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ F) →
      ContDiffAt ℝ 1 a z ∧ D z = dzbar a z)
    (hinv : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ F) →
      ∀ γ, deriv (moebius (ι γ)) z • a (moebius (ι γ) z) = a z)
    (hc : ∀ p ∈ F, ContDiffAt ℝ 1 (c p) p)
    (hca : ∀ p ∈ F, ∀ᶠ z in 𝓝[≠] p, a z = (z - p)⁻¹ • c p z) :
    Integrable (fun z => χ z • D z) ∧ ∫ z, χ z • D z = -(π : ℂ) • ∑ p ∈ F, c p p := by
  have key : ∀ ℓ : V →L[ℂ] ℂ, Integrable (fun z => χ z • ℓ (D z)) ∧
      ∫ z, χ z • ℓ (D z) = -π * ∑ p ∈ F, ℓ (c p p) := fun ℓ => by
    have hℓ : ContDiff ℝ 1 ℓ := (ℓ.restrictScalars ℝ).contDiff
    refine integral_eq_residue_scalar h hχ hFU hF (a := fun z => ℓ (a z))
      (c := fun p z => ℓ (c p z)) (fun z hz hn => ⟨hℓ.contDiffAt.comp z (ha z hz hn).1, ?_⟩)
      (fun z hz hn γ => ?_) (fun p hp => hℓ.contDiffAt.comp p (hc p hp))
      fun p hp => (hca p hp).mono fun z hz => ?_
    · rw [(ha z hz hn).2, (dz_clm ℓ ((ha z hz hn).1.differentiableAt one_ne_zero)).2]
    · rw [← hinv z hz hn γ, map_smul, smul_eq_mul, mul_comm]
    · rw [hz, map_smul, smul_eq_mul, div_eq_inv_mul]
  let b := Module.finBasis ℂ V
  have hi : Integrable (fun z => χ z • D z) := by
    have : (fun z => χ z • D z) = fun z => ∑ i, (χ z • (b.coord i).toContinuousLinearMap (D z)) •
        b i := funext fun z => by
      simp only [smul_assoc, ← Finset.smul_sum]
      congr 1
      exact (b.sum_repr (D z)).symm
    rw [this]
    exact integrable_finsetSum _ fun i _ => (key _).1.smul_const _
  refine ⟨hi, SeparatingDual.eq_iff_forall_dual_eq (R := ℂ).2 fun ℓ => ?_⟩
  rw [← ContinuousLinearMap.integral_comp_comm ℓ hi, map_smul, map_sum, smul_eq_mul, ← (key ℓ).2]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [← Complex.coe_smul, map_smul])

end FurtherTheory.Faithful
