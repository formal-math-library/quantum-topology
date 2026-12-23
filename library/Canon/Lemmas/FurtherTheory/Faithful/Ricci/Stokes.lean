/-
Integrals of invariant forms over the quotient of the half-plane: Stokes' theorem.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Equivariant

/-!
# Stokes' theorem on a quotient of the half-plane

For a cocompact group of Moebius transformations with a cut-off `χ` the integral of an invariant
density over the quotient is that of `χ` times the density.  The integral of `∂̄` of an invariant
form of type `(1, 0)` vanishes, so the two halves of the energy of an equivariant function agree.

## Main results

* `FurtherTheory.Faithful.IsCutoff.integral_dzbar_eq_zero`: Stokes' theorem.
* `FurtherTheory.Faithful.IsCutoff.integral_sq_dz_eq`: the halves of the energy agree.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- **Stokes' theorem**: the integral over the quotient of `∂̄` of an invariant form of type
`(1, 0)` is zero. -/
theorem IsCutoff.integral_dzbar_eq_zero (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) {a : ℂ → ℂ}
    (ha : ContDiffOn ℝ 1 a upperHalfPlaneSet)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      a (moebius (ι γ) z) * deriv (moebius (ι γ)) z = a z) :
    ∫ z, χ z • dzbar a z = 0 := by
  have hU := isOpen_upperHalfPlaneSet
  set c : ℂ → ℂ := fun z => (χ z : ℂ) with hc
  have hcd : ContDiff ℝ ∞ c := ofRealCLM.contDiff.comp hχ.contDiff
  have hcd1 : ContDiff ℝ 1 c := hcd.of_le (by norm_num)
  have hcs : tsupport c ⊆ tsupport χ :=
    closure_mono fun z (hz : c z ≠ 0) hn => hz (by simp [hc, hn])
  have hcc : HasCompactSupport c :=
    hχ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hcs
  have hcU := hcs.trans hχ.tsupport_subset
  -- integration by parts
  have h1 : ∫ z, χ z • dzbar a z = -∫ z, a z * dzbar c z := by
    have := (integral_wirtinger_mul_eq_neg hU ha hcd1 hcc hcU).2
    rw [dzbar_eq_wirtingerBar, dzbar_eq_wirtingerBar, ← this]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Complex.real_smul, hc]
    ring
  have hdc : Continuous (dzbar c) :=
    continuousOn_univ.1 (continuousOn_dz isOpen_univ hcd1.contDiffOn).2
  have hds : tsupport (fun z => a z * dzbar c z) ⊆ tsupport c :=
    closure_minimal (fun z (hz : a z * dzbar c z ≠ 0) => by_contra fun hn => hz (by
      rw [(dz_of_notMem_tsupport hn).2, mul_zero])) (isClosed_tsupport _)
  -- unfolding
  have h2 := h.integral_cutoff_periodize hχ.contDiff.continuous hχ.hasCompactSupport
    hχ.tsupport_subset hχ.periodize_eq (q := fun z => a z * dzbar c z)
    (ContinuousOn.continuous_of_tsupport_subset (ha.continuousOn.mul hdc.continuousOn) hU
      (hds.trans hcU)) (hcc.of_isClosed_subset (isClosed_tsupport _) hds) (hds.trans hcU)
  rw [h1, ← h2, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : χ z = 0
  · simp [hz]
  have hzU := hχ.tsupport_subset (subset_tsupport _ hz)
  have h3 := (h.dz_periodize (Φ := fun _ : Γ => c) hcc.isCompact hcU (fun _ => hcd1)
    (fun _ => le_rfl) hzU).2
  have h4 : dzbar (periodize ι fun _ : Γ => c) z = 0 := by
    rw [(dz_congr (g := fun _ => (1 : ℂ)) (eventually_of_mem (hU.mem_nhds hzU)
      hχ.periodize_eq)).2]
    simp [dzbar]
  rw [h4] at h3
  have h5 : ∀ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 •
      (a (moebius (ι γ) z) * dzbar c (moebius (ι γ) z)) =
      a z * (conj (deriv (moebius (ι γ)) z) • dzbar c (moebius (ι γ) z)) := fun γ => by
    rw [← hinv γ z hzU, Complex.real_smul, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self,
      smul_eq_mul]
    ring
  simp only [h5]
  obtain ⟨S, hS, -⟩ := h.exists_finset_periodize (V := ℂ) hcc.isCompact hcU hzU
  have hsup : ∀ f : Γ → ℂ, Function.support (fun γ => f γ * dzbar c (moebius (ι γ) z)) ⊆ S :=
    fun f γ hγ => hS γ (by_contra fun hn => hγ (by
      simp only [(dz_of_notMem_tsupport hn).2, mul_zero]))
  rw [Pi.zero_apply]
  have h6 : ∑ᶠ γ, a z * (conj (deriv (moebius (ι γ)) z) • dzbar c (moebius (ι γ) z)) =
      a z * ∑ᶠ γ, conj (deriv (moebius (ι γ)) z) • dzbar c (moebius (ι γ) z) := by
    simp only [smul_eq_mul]
    rw [finsum_eq_sum_of_support_subset (s := S) _ (hsup fun γ => conj (deriv (moebius (ι γ)) z)),
      finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hsup
        (fun γ => a z * conj (deriv (moebius (ι γ)) z)) (by simpa [mul_assoc] using hγ),
      Finset.mul_sum]
  rw [h6, ← h3, mul_zero, smul_zero]

variable {V : Type*} [NormedAddCommGroup V]

/-- The two Wirtinger derivatives of a function of class `C²` commute. -/
theorem dz_dzbar_comm [NormedSpace ℂ V] {u : ℂ → V} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    dz (dzbar u) z = dzbar (dz u) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv : ∀ v, HasFDerivAt (fun x => fderiv ℝ u x v)
      ((fderiv ℝ (fderiv ℝ u) z).flip v) z := fun v => by
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simpa using this
  have hs : fderiv ℝ (fderiv ℝ u) z I 1 = fderiv ℝ (fderiv ℝ u) z 1 I :=
    (hu.isSymmSndFDerivAt (by simp)).eq I 1
  have e1 : HasFDerivAt (dzbar u) ((2⁻¹ : ℂ) • ((fderiv ℝ (fderiv ℝ u) z).flip 1 +
      I • (fderiv ℝ (fderiv ℝ u) z).flip I)) z :=
    ((hv 1).add ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ)
  have e2 : HasFDerivAt (dz u) ((2⁻¹ : ℂ) • ((fderiv ℝ (fderiv ℝ u) z).flip 1 -
      I • (fderiv ℝ (fderiv ℝ u) z).flip I)) z :=
    ((hv 1).sub ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ)
  rw [dz, e1.fderiv, dzbar, e2.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.flip_apply,
    hs]
  module

variable [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)}

/-- **The halves of the energy of an equivariant function agree.** -/
theorem IsCutoff.integral_sq_dz_eq (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) {u : ℂ → V}
    (hu : IsAffineEquivariant ι R 0 u) (hd : ContDiffOn ℝ ∞ u upperHalfPlaneSet) :
    ∫ z, χ z * ‖dz u z‖ ^ 2 = ∫ z, χ z * ‖dzbar u z‖ ^ 2 := by
  have hU := isOpen_upperHalfPlaneSet
  have hd1 : ContDiffOn ℝ 1 u upperHalfPlaneSet := hd.of_le (by norm_num)
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) upperHalfPlaneSet := hd.fderiv_of_isOpen hU (by norm_num)
  have hv : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z v) upperHalfPlaneSet := fun v =>
    hfd.clm_apply contDiffOn_const
  have hA : ContDiffOn ℝ ∞ (dz u) upperHalfPlaneSet :=
    ((hv 1).sub ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ)
  have hB : ContDiffOn ℝ ∞ (dzbar u) upperHalfPlaneSet :=
    ((hv 1).add ((hv I).const_smul I)).const_smul (2⁻¹ : ℂ)
  have hdiff : ∀ {f : ℂ → V}, ContDiffOn ℝ ∞ f upperHalfPlaneSet → ∀ z ∈ upperHalfPlaneSet,
      DifferentiableAt ℝ f z := fun hf z hz =>
    (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have ha : ∫ z, χ z • dzbar (fun w => inner ℂ (u w) (dz u w)) z = 0 := by
    refine hχ.integral_dzbar_eq_zero h ((hd.inner ℂ hA).of_le (by norm_num)) fun γ z hz => ?_
    rw [mul_comm, ← inner_smul_right, (hu.dz_moebius hd1 γ hz).1, hu γ z hz, Pi.zero_apply,
      zero_add, LinearIsometryEquiv.inner_map_map]
  have hb : ∫ z, χ z • dzbar (fun w => inner ℂ (dzbar u w) (u w)) z = 0 := by
    refine hχ.integral_dzbar_eq_zero h ((hB.inner ℂ hd).of_le (by norm_num)) fun γ z hz => ?_
    rw [mul_comm, ← conj_conj (deriv (moebius (ι γ)) z), ← inner_smul_left,
      (hu.dz_moebius hd1 γ hz).2, hu γ z hz, Pi.zero_apply, zero_add,
      LinearIsometryEquiv.inner_map_map]
  have hint : ∀ {f : ℂ → ℂ}, ContinuousOn f upperHalfPlaneSet → Integrable fun z => χ z • f z :=
    fun hf => Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul hf) hU
      ((tsupport_smul_subset_left _ _).trans hχ.tsupport_subset)) hχ.hasCompactSupport.smul_right
  have hC : ContinuousOn (dz (dzbar u)) upperHalfPlaneSet :=
    (continuousOn_dz hU (hB.of_le (by norm_num))).1
  have e1 : ∀ z, χ z • dzbar (fun w => inner ℂ (u w) (dz u w)) z =
      χ z • (((‖dz u z‖ ^ 2 : ℝ) : ℂ) + inner ℂ (u z) (dz (dzbar u) z)) := fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · rw [dzbar_eq_wirtingerBar, (wirtinger_inner (hdiff hd z hz) (hdiff hA z hz)).2,
        inner_self_eq_norm_sq_to_K, dz_dzbar_comm ((hd.contDiffAt (hU.mem_nhds hz)).of_le
          ENat.LEInfty.out)]
      simp
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  have e2 : ∀ z, χ z • dzbar (fun w => inner ℂ (dzbar u w) (u w)) z =
      χ z • (((‖dzbar u z‖ ^ 2 : ℝ) : ℂ) + conj (inner ℂ (u z) (dz (dzbar u) z))) := fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · rw [dzbar_eq_wirtingerBar, (wirtinger_inner (hdiff hB z hz) (hdiff hd z hz)).2,
        inner_self_eq_norm_sq_to_K, inner_conj_symm, add_comm]
      simp
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  have hn : ∀ {f : ℂ → V}, ContinuousOn f upperHalfPlaneSet →
      ContinuousOn (fun z => ((‖f z‖ ^ 2 : ℝ) : ℂ)) upperHalfPlaneSet := fun hf =>
    continuous_ofReal.comp_continuousOn (hf.norm.pow 2)
  have hi : ContinuousOn (fun z => inner ℂ (u z) (dz (dzbar u) z)) upperHalfPlaneSet :=
    hd.continuousOn.inner hC
  simp only [e1, smul_add] at ha
  simp only [e2, smul_add] at hb
  rw [integral_add (hint (hn hA.continuousOn)) (hint hi)] at ha
  rw [integral_add (hint (hn hB.continuousOn))
    (hint (f := fun z => conj (inner ℂ (u z) (dz (dzbar u) z)))
      (continuous_conj.comp_continuousOn hi))] at hb
  have e3 : ∫ z, χ z • conj (inner ℂ (u z) (dz (dzbar u) z)) =
      conj (∫ z, χ z • inner ℂ (u z) (dz (dzbar u) z)) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [Complex.real_smul]
  have e4 : ∀ f : ℂ → V, ∫ z, χ z • ((‖f z‖ ^ 2 : ℝ) : ℂ) = ((∫ z, χ z * ‖f z‖ ^ 2 : ℝ) : ℂ) :=
    fun f => by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp [Complex.real_smul])
  rw [e4] at ha hb
  rw [e3] at hb
  have h1 := congrArg Complex.re ha
  have h2 := congrArg Complex.re hb
  simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re, Complex.zero_re] at h1 h2
  linarith

end FurtherTheory.Faithful
