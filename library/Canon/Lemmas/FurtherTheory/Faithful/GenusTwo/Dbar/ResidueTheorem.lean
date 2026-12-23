/-
The residue theorem on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Correction

/-!
# The residue theorem

A holomorphic form of the dual factor of automorphy pairs to zero with the residues of a meromorphic
automorphic function.

## Main results

* `FurtherTheory.Faithful.IsDualForm.integral_eq_zero`
* `FurtherTheory.Faithful.IsMeromorphicData.sum_residue_eq_zero`
-/

open Complex Set Filter Topology MeasureTheory LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {A σ : Type} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] [Fintype σ] {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {φ : ℂ → A →L[ℂ] ℂ}
  {F : ℂ → A} {M : Set ℂ}

/-- **A holomorphic form of the dual factor** pairs to zero with a function whose average is
zero. -/
theorem IsDualForm.integral_eq_zero (hφ : IsDualForm ι j φ) (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hF : Continuous F) (hM : IsCompact M) (hMU : M ⊆ upperHalfPlaneSet)
    (hFM : Function.support F ⊆ M)
    (h0 : ∀ z ∈ upperHalfPlaneSet, average ι (barFactor ι j) F z = 0) :
    ∫ z in upperHalfPlaneSet, φ z (F z) = 0 := by
  obtain ⟨χ, hχs, hχc, hχU, -, hχ1⟩ := h.exists_cutoff
  set l : ℂ → A →L[ℂ] ℂ := fun z => (χ z : ℂ) • φ z with hl
  have hls : Function.support l ⊆ tsupport χ := fun z hz => by_contra fun hn => hz (by
    simp only [hl, image_eq_zero_of_notMem_tsupport hn, ofReal_zero]
    exact zero_smul ℂ (φ z))
  have hφc : ContinuousOn φ upperHalfPlaneSet :=
    continuousOn_clm_apply.2 fun a => (hφ.differentiableOn a).continuousOn
  have hlc : Continuous l := ContinuousOn.continuous_of_tsupport_subset
    ((continuous_ofReal.comp hχs.continuous).continuousOn.smul hφc) isOpen_upperHalfPlaneSet
    ((closure_minimal hls (isClosed_tsupport _)).trans hχU)
  have hjc : ∀ γ, ContinuousOn (barFactor ι j γ) upperHalfPlaneSet := fun γ =>
    (continuous_conj.comp_continuousOn (continuousOn_deriv_moebius _)).smul (hjh γ).continuousOn
  have h1 := setIntegral_average h hχc hχU hls hM hMU hFM hjc hlc hF
  have h2 : ∀ z ∈ upperHalfPlaneSet, ∀ a, dualAverage ι (barFactor ι j) l z a = φ z a := by
    intro z hz a
    obtain ⟨S, hS⟩ := exists_finset_nhds h hχc hχU hz
    have h3 : ∀ γ, deriv (moebius (ι γ)) z * l (moebius (ι γ) z) (j γ⁻¹ (moebius (ι γ) z) * a) =
        (χ (moebius (ι γ) z) : ℂ) * φ z a := fun γ => by
      have h4 := hj.mul_eq γ⁻¹ γ z hz
      rw [inv_mul_cancel, hj.one_eq z hz] at h4
      rw [hl]
      simp only [smul_apply, smul_eq_mul]
      rw [mul_left_comm, hφ.deriv_mul γ z hz, ← mul_assoc (j γ z), ← h4, one_mul]
    have h5 := hχ1 z hz
    rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hS.self_of_nhds γ
      (subset_tsupport χ fun h0 => hγ (by simp only [h0, ofReal_zero]))] at h5
    rw [dualAverage_apply_eq_sum hS.self_of_nhds hls]
    simp only [dualAverage_term _ hz, h3, ← Finset.sum_mul, h5, one_mul]
  rw [← setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => h2 z hz (F z),
    ← h1]
  exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by rw [h0 z hz, map_zero]

omit [Fintype σ] in
/-- A holomorphic functional pairs to zero with `∂̄` of a test function. -/
theorem setIntegral_dzbar_eq_zero
    (hφ : ∀ a, DifferentiableOn ℂ (fun z => φ z a) upperHalfPlaneSet) {V : ℂ → A}
    (hV : IsTestFunction V) : ∫ z in upperHalfPlaneSet, φ z (dzbar V z) = 0 := by
  set b := Module.finBasis ℂ A with hb
  let c : ∀ k, A →L[ℂ] ℂ := fun k => LinearMap.toContinuousLinearMap (b.coord k)
  let f : ∀ k, ℂ → ℂ := fun k z => c k (V z)
  have hf : ∀ k, ContDiff ℝ ∞ (f k) := fun k => ((c k).restrictScalars ℝ).contDiff.comp hV.contDiff
  have hfs : ∀ k, tsupport (f k) ⊆ tsupport V := fun k =>
    closure_mono fun z hz h0 => hz (by simp only [f, h0, map_zero])
  have hfc : ∀ k, HasCompactSupport (f k) := fun k =>
    hV.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hfs k)
  have hfU : ∀ k, tsupport (f k) ⊆ upperHalfPlaneSet := fun k => (hfs k).trans hV.tsupport_subset
  have h1 : ∀ z, φ z (dzbar V z) = ∑ k, φ z (b k) * wirtingerBar (f k) z := fun z => by
    have h2 : ∀ k, wirtingerBar (f k) z = b.repr (dzbar V z) k := fun k => by
      rw [← dzbar_eq_wirtingerBar, (dz_clm (c k) (hV.contDiff.differentiable (by simp) z)).2]
      rfl
    conv_lhs => rw [← b.sum_repr (dzbar V z), map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, h2, mul_comm]
  have h2 : ∀ k, ∀ z ∉ upperHalfPlaneSet, φ z (b k) * wirtingerBar (f k) z = 0 := fun k z hz => by
    rw [← dzbar_eq_wirtingerBar, (dz_of_notMem_tsupport fun hm => hz (hfU k hm)).2, mul_zero]
  have h3 : ∀ k, ContDiffOn ℝ 1 (fun z => φ z (b k)) upperHalfPlaneSet := fun k =>
    ((hφ (b k)).contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  have h4 : ∀ k, ∫ z, φ z (b k) * wirtingerBar (f k) z = 0 := fun k => by
    have h5 := (integral_wirtinger_mul_eq_neg isOpen_upperHalfPlaneSet (h3 k)
      ((hf k).of_le (by exact_mod_cast le_top)) (hfc k) (hfU k)).2
    rw [← neg_eq_zero, ← h5]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · have := (hφ (b k)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
      simp [(wirtinger_of_differentiableAt this).2]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hfU k hm)]
  have h5 : ∀ k, IntegrableOn (fun z => φ z (b k) * wirtingerBar (f k) z) upperHalfPlaneSet :=
    fun k => integrableOn_halfPlane ((hφ (b k)).continuousOn.mul
      (contDiff_wirtinger (hf k)).2.continuous.continuousOn) (hfc k) (hfU k) fun z _ hz => by
        rw [← dzbar_eq_wirtingerBar, (dz_of_notMem_tsupport hz).2, mul_zero]
  simp only [h1]
  rw [integral_finsetSum _ fun k _ => h5 k]
  exact Finset.sum_eq_zero fun k _ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (h2 k)).trans (h4 k)

/-- **The residue theorem.**  The sum over the poles of the values of a holomorphic form of the dual
factor at the residues is zero. -/
theorem IsMeromorphicData.sum_residue_eq_zero {V : ℂ → A} {p : σ → ℂ} {a : σ → A}
    (hV : IsMeromorphicData ι j V p a) (hφ : IsDualForm ι j φ) (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι) :
    ∑ i, φ (p i) (a i) = 0 := by
  obtain ⟨M, hM, hMU, hMs⟩ := (hV.isTestFunction.isPoleFamily (a := a) hV.mem).exists_support
  have h1 := hφ.integral_eq_zero hj hjh h
    (contDiff_poleFunctionBar hV.isTestFunction.contDiff hV.mem).continuous hM hMU
    (fun y hy => by_contra fun hn => hy (hMs.self_of_nhds y hn).2.2) hV.average_eq_zero
  have h2 : ∀ i, IntegrableOn (fun z => φ z (a i) * cutPoleBar z (p i)) upperHalfPlaneSet :=
    fun i => by
      have h4 := isTestFunction_cutPoleBar (hV.mem i) (1 : ℂ)
      simp only [smul_eq_mul, mul_one] at h4
      exact integrableOn_halfPlane ((hφ.differentiableOn (a i)).continuousOn.mul
        h4.contDiff.continuous.continuousOn) h4.hasCompactSupport h4.tsupport_subset
        fun z _ hz => by rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have h3 : ∀ z, φ z (poleFunctionBar V p a z) =
      φ z (dzbar V z) + ∑ i, φ z (a i) * cutPoleBar z (p i) := fun z => by
    simp only [poleFunctionBar, map_add, map_sum, map_smul, smul_eq_mul, mul_comm]
  simp only [h3] at h1
  rw [integral_add, setIntegral_dzbar_eq_zero hφ.differentiableOn hV.isTestFunction, zero_add,
    integral_finsetSum _ fun i _ => h2 i] at h1
  · simp only [integral_mul_cutPoleBar (hφ.differentiableOn _) (hV.mem _), Finset.sum_neg_distrib,
      neg_eq_zero] at h1
    exact h1
  · have h4 := hV.isTestFunction.dzbar
    exact integrableOn_halfPlane ((continuousOn_clm_apply.2 fun a =>
      (hφ.differentiableOn a).continuousOn).clm_apply h4.contDiff.continuous.continuousOn)
      h4.hasCompactSupport h4.tsupport_subset fun z _ hz => by
        rw [image_eq_zero_of_notMem_tsupport hz, map_zero]
  · exact integrable_finsetSum _ fun i _ => h2 i

end FurtherTheory.Faithful

end
