/-
Sums over a cocompact group of one-forms on the upper half-plane, and the energy of an equivariant
map.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Poincare
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Equivariant one-forms and the energy of an equivariant map

The sum of the translates of a one-form with compact support is an equivariant form, and this
summation is symmetric for the inner product over the half-plane.  Applied to a cut-off, it shows
that the two halves `∂φ` and `∂̄φ` of the differential of an equivariant map have the same energy.

## Main definitions

* `FurtherTheory.Faithful.formSum`: the sum of the translates of a one-form.
* `FurtherTheory.Faithful.IsCutoff`: cut-off functions of a cocompact group.

## Main results

* `FurtherTheory.Faithful.integral_inner_formSum`: the summation is symmetric.
* `FurtherTheory.Faithful.IsCutoff.integral_norm_dz_eq`: the two halves of the energy agree.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)}

variable (ι R) in
/-- The equivariant sum over the group of the translates of a one-form `F dz`. -/
def formSum (F : ℂ → V) (z : ℂ) : V :=
  ∑ᶠ γ, deriv (moebius (ι γ)) z • R γ⁻¹ (F (moebius (ι γ) z))

/-- On a compact set the sum of the translates of a form with compact support is a finite sum. -/
theorem exists_finset_formSum (h : IsProperCocompact ι) {K L : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ S : Finset Γ, (∀ z ∈ K, ∀ γ, moebius (ι γ) z ∈ L → γ ∈ S) ∧ ∀ F : ℂ → V,
      Function.support F ⊆ L → ∀ z ∈ K,
        formSum ι R F z = ∑ γ ∈ S, deriv (moebius (ι γ)) z • R γ⁻¹ (F (moebius (ι γ) z)) := by
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hL hLU
  exact ⟨S, hS, fun F hF z hz => finsum_eq_sum_of_support_subset _ fun γ hγ =>
    hS z hz γ (hF fun hn => hγ (by simp [hn]))⟩

/-- A function composed with a Moebius map and multiplied with the Jacobian is integrable when the
function is. -/
theorem integrableOn_comp_moebius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : SL(2, ℝ)) {f : ℂ → E} (hf : IntegrableOn f upperHalfPlaneSet) :
    IntegrableOn (fun z => ‖deriv (moebius a) z‖ ^ 2 • f (moebius a z)) upperHalfPlaneSet := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    isOpen_upperHalfPlaneSet.measurableSet
    (fun z hz => ((differentiableAt_moebius a hz).restrictScalars
      ℝ).hasFDerivAt.hasFDerivWithinAt) (injOn_moebius a) f
  rw [image_moebius] at h
  refine (h.1 hf).congr_fun (fun z hz => ?_) isOpen_upperHalfPlaneSet.measurableSet
  simp only [abs_det_fderiv_moebius a hz]

/-- The derivative of the inverse map at an image point. -/
theorem deriv_moebius_inv (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    deriv (moebius a⁻¹) (moebius a z) * deriv (moebius a) z = 1 := by
  rw [← deriv_moebius_mul _ _ hz, inv_mul_cancel]
  have h : moebius 1 =ᶠ[𝓝 z] id := eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz)
    fun w hw => moebius_one hw
  rw [h.deriv_eq, deriv_id]

/-- A continuous function with compact support paired with an integrable one. -/
theorem integrableOn_inner {G F : ℂ → V} (hF : Integrable F)
    (hG : ContinuousOn G upperHalfPlaneSet) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneSet) (hGK : ∀ z ∈ upperHalfPlaneSet, z ∉ K → G z = 0) :
    IntegrableOn (fun z => inner ℂ (G z) (F z)) upperHalfPlaneSet := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hG.mono hKU)
  refine Integrable.mono' (hF.norm.const_mul (max C 0)).integrableOn
    (AEStronglyMeasurable.inner
      (hG.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet)
      hF.aestronglyMeasurable.restrict)
    ((ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet).2 (Eventually.of_forall
      fun z hz => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))))
  by_cases hzK : z ∈ K
  · exact (hC z hzK).trans (le_max_left _ _)
  · rw [hGK z hz hzK, norm_zero]; exact le_max_right _ _

/-- **The sum over the group is symmetric.** -/
theorem integral_inner_formSum (h : IsProperCocompact ι) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {F ψ : ℂ → V} (hF : Integrable F) (hFL : Function.support F ⊆ L)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ upperHalfPlaneSet) :
    ∫ z, inner ℂ (ψ z) (formSum ι R F z) = ∫ z, inner ℂ (formSum ι R ψ z) (F z) := by
  classical
  obtain ⟨S₁, hS₁, hsum₁⟩ := exists_finset_formSum (R := R) h hψc.isCompact hψU hL hLU
  obtain ⟨S₂, hS₂, hsum₂⟩ := exists_finset_formSum (R := R) h hL hLU hψc.isCompact hψU
  set T := S₁ ∪ S₂.image (·⁻¹) with hT
  have hψ0 : ∀ z ∉ tsupport ψ, ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hF0 : ∀ z ∉ L, F z = 0 := fun z hz => by_contra fun hn => hz (hFL hn)
  set G : Γ → ℂ → V := fun γ w => deriv (moebius (ι γ⁻¹)) w • R γ (ψ (moebius (ι γ⁻¹) w)) with hG
  have hGi : ∀ γ, IntegrableOn (fun w => inner ℂ (G γ w) (F w)) upperHalfPlaneSet := fun γ => by
    refine integrableOn_inner hF ?_ (hψc.isCompact.image_of_continuousOn
      ((contDiffOn_moebius (ι γ)).continuousOn.mono hψU))
      (image_subset_iff.2 fun z hz => moebius_mem _ (hψU hz)) fun w hw hwK => ?_
    · exact ((differentiableOn_halfPlane_moebius _).analyticOnNhd
        isOpen_upperHalfPlaneSet).deriv.continuousOn.smul ((R γ).continuous.comp_continuousOn
          (hψ.comp_continuousOn (contDiffOn_moebius _).continuousOn))
    · have : moebius (ι γ⁻¹) w ∉ tsupport ψ := fun hm => hwK ⟨_, hm, by
        rw [map_inv, moebius_moebius_inv _ hw]⟩
      simp only [hG, hψ0 _ this, map_zero, smul_zero]
  have hval : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ‖deriv (moebius (ι γ)) z‖ ^ 2 •
      inner ℂ (G γ (moebius (ι γ) z)) (F (moebius (ι γ) z)) =
        inner ℂ (ψ z) (deriv (moebius (ι γ)) z • R γ⁻¹ (F (moebius (ι γ) z))) := fun γ z hz => by
    have e := deriv_moebius_inv (ι γ) hz
    have e' : conj (deriv (moebius (ι γ)⁻¹) (moebius (ι γ) z)) *
        (‖deriv (moebius (ι γ)) z‖ ^ 2 : ℝ) = deriv (moebius (ι γ)) z := by
      rw [← normSq_eq_norm_sq, normSq_eq_conj_mul_self, ← mul_assoc, ← map_mul, e, map_one, one_mul]
    simp only [hG, map_inv ι, moebius_inv_moebius _ hz, inner_smul_left, inner_smul_right,
      Complex.real_smul, inner_symm_apply]
    rw [← mul_assoc, mul_comm (_ : ℂ) (conj _), e']
  have hleft : ∫ z, inner ℂ (ψ z) (formSum ι R F z) =
      ∑ γ ∈ T, ∫ w in upperHalfPlaneSet, inner ℂ (G γ w) (F w) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet) fun z hz => by
      rw [hψ0 z fun hm => hz (hψU hm), inner_zero_left]]
    rw [Finset.sum_congr rfl fun γ _ => (setIntegral_comp_moebius (ι γ) _).symm,
      ← integral_finsetSum _ fun γ _ => integrableOn_comp_moebius (ι γ) (hGi γ)]
    refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
    simp only [hval _ z hz]
    by_cases hzψ : z ∈ tsupport ψ
    · rw [hsum₁ F hFL z hzψ, inner_sum]
      refine Finset.sum_subset Finset.subset_union_left fun γ _ hγ => ?_
      rw [hF0 _ fun hm => hγ (hS₁ z hzψ γ hm), map_zero, smul_zero, inner_zero_right]
    · simp [hψ0 z hzψ]
  have hright : ∫ z, inner ℂ (formSum ι R ψ z) (F z) =
      ∑ γ ∈ T, ∫ w in upperHalfPlaneSet, inner ℂ (G γ w) (F w) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet) fun z hz => by
      rw [hF0 z fun hm => hz (hLU hm), inner_zero_right], ← integral_finsetSum _ fun γ _ => hGi γ]
    refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
    by_cases hzL : z ∈ L
    · rw [← sum_inner]
      congr 1
      rw [formSum, finsum_eq_of_bijective (g := fun γ => G γ z) (·⁻¹) inv_involutive.bijective
        fun γ => by simp only [hG, inv_inv]]
      refine finsum_eq_sum_of_support_subset _ fun γ hγ => Finset.mem_union_right _
        (Finset.mem_image.2 ⟨γ⁻¹, hS₂ z hzL γ⁻¹ (by_contra fun hn => hγ ?_), inv_inv γ⟩)
      simp only [hG, hψ0 _ hn, map_zero, smul_zero]
    · simp [hF0 z hzL]
  rw [hleft, hright]

/-- A form `F dz` is equivariant when its pullbacks under the group are the translates of its
values. -/
def IsEquivariantForm (ι : Γ →* SL(2, ℝ)) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (F : ℂ → V) : Prop :=
  ∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z • F (moebius (ι γ) z) = R γ (F z)

/-- The sum over the group is equivariant. -/
theorem isEquivariantForm_formSum (h : IsProperCocompact ι) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {F : ℂ → V} (hFL : Function.support F ⊆ L) :
    IsEquivariantForm ι R (formSum ι R F) := fun δ z hz => by
  obtain ⟨S, hS⟩ := h.exists_finset (isCompact_singleton (x := z)) (by simpa using hz) hL hLU
  have hF0 : ∀ γ ∉ S, F (moebius (ι γ) z) = 0 := fun γ hγ =>
    by_contra fun hn => hγ (hS z rfl γ (hFL hn))
  have e : formSum ι R F (moebius (ι δ) z) =
      ∑ᶠ γ, deriv (moebius (ι (γ * δ⁻¹))) (moebius (ι δ) z) •
        R (γ * δ⁻¹)⁻¹ (F (moebius (ι γ) z)) := by
    refine finsum_eq_of_bijective (· * δ) (Group.mulRight_bijective δ) fun γ => ?_
    simp only [mul_inv_cancel_right, map_mul ι, moebius_mul _ _ hz]
  rw [e, formSum, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
      by_contra fun hn => hγ (by simp only [hF0 γ hn, map_zero, smul_zero]),
    finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
      by_contra fun hn => hγ (by simp only [hF0 γ hn, map_zero, smul_zero]), map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [smul_smul, mul_comm, ← deriv_moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right, map_smul,
    mul_inv_rev, inv_inv, map_mul R]
  rfl

/-- A cut-off function of a cocompact group: smooth with compact support in the half-plane, and
with translates summing to one. -/
structure IsCutoff (ι : Γ →* SL(2, ℝ)) (χ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  hasCompactSupport : HasCompactSupport χ
  tsupport_subset : tsupport χ ⊆ upperHalfPlaneSet
  nonneg : ∀ z, 0 ≤ χ z
  periodize_eq : ∀ z ∈ upperHalfPlaneSet, periodize ι (fun _ w => (χ w : ℂ)) z = 1

/-- The translates of a vector, weighted with the cut-off, sum to the vector. -/
theorem IsCutoff.finsum_smul {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (v : V) : ∑ᶠ γ, χ (moebius (ι γ) z) • v = v := by
  obtain ⟨S, hS⟩ := h.exists_finset (isCompact_singleton (x := z)) (by simpa using hz)
    hχ.hasCompactSupport.isCompact hχ.tsupport_subset
  have e := hχ.periodize_eq z hz
  rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
    hS z rfl γ (subset_tsupport _ fun hn => hγ (by simp [hn]))] at e
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
    hS z rfl γ (subset_tsupport _ fun hn => hγ (by simp [hn])), ← Finset.sum_smul,
    show ∑ γ ∈ S, χ (moebius (ι γ) z) = 1 by exact_mod_cast e, one_smul]

/-- An equivariant form is the sum of the translates of its product with the cut-off. -/
theorem IsCutoff.formSum_smul {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    {F : ℂ → V} (hF : IsEquivariantForm ι R F) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    formSum ι R (fun w => χ w • F w) z = F z := by
  refine Eq.trans (finsum_congr fun γ => ?_) (hχ.finsum_smul h hz (F z))
  have e : R γ⁻¹ (χ (moebius (ι γ) z) • F (moebius (ι γ) z)) =
      χ (moebius (ι γ) z) • R γ⁻¹ (F (moebius (ι γ) z)) := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  rw [e, smul_comm, ← map_smul, hF γ z hz, map_inv]
  simp

/-- An equivariant map is the sum of the translates of its product with the cut-off. -/
theorem IsCutoff.periodize_smul {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    {φ : ℂ → V} (hφ : IsAffineEquivariant ι R 0 φ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    periodize ι (fun γ w => R γ⁻¹ (χ w • φ w)) z = φ z := by
  refine Eq.trans (finsum_congr fun γ => ?_) (hχ.finsum_smul h hz (φ z))
  have e : R γ⁻¹ (χ (moebius (ι γ) z) • φ (moebius (ι γ) z)) =
      χ (moebius (ι γ) z) • R γ⁻¹ (φ (moebius (ι γ) z)) := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  refine e.trans ?_
  rw [hφ γ z hz, Pi.zero_apply, zero_add, map_inv]
  simp

/-- The derivative of the sum of the translates of a test function. -/
theorem dz_periodize_eq_formSum (h : IsProperCocompact ι) {ψ : ℂ → V} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    dz (periodize ι fun γ w => R γ⁻¹ (ψ w)) z = formSum ι R (dz ψ) z := by
  rw [(h.dz_periodize (Φ := fun γ w => R γ⁻¹ (ψ w)) hψc.isCompact hψU (fun γ =>
    ((R γ⁻¹).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hψ)
    (fun γ => closure_mono fun w hw hn => hw (by simp [hn])) hz).1]
  refine finsum_congr fun γ => congrArg _ ?_
  exact (dz_clm (R γ⁻¹).toLinearIsometry.toContinuousLinearMap
    ((hψ.differentiable one_ne_zero) (moebius (ι γ) z))).1

/-- The two halves of the differential pair in one way with those of a test function. -/
theorem integral_inner_dz_eq_dzbar [FiniteDimensional ℂ V] {A ψ : ℂ → V}
    (hA : ContDiffOn ℝ 1 A upperHalfPlaneSet) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ upperHalfPlaneSet) :
    ∫ z, inner ℂ (dz A z) (dz ψ z) = ∫ z, inner ℂ (dzbar A z) (dzbar ψ z) := by
  set b := stdOrthonormalBasis ℂ V
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le one_le_two
  have hsupp : ∀ i, tsupport (fun z => inner ℂ (b i) (ψ z)) ⊆ tsupport ψ := fun i =>
    closure_mono fun z hz hn => hz (by simp [hn])
  have hψi : ∀ i, ContDiff ℝ 2 fun z => inner ℂ (b i) (ψ z) := fun i =>
    contDiff_const.inner ℂ hψ
  have hAi : ∀ i, ContDiffOn ℝ 1 (fun z => inner ℂ (A z) (b i)) upperHalfPlaneSet := fun i =>
    hA.inner ℂ contDiffOn_const
  have hψd : ∀ i z, wirtinger (fun w => inner ℂ (b i) (ψ w)) z = inner ℂ (b i) (dz ψ z) ∧
      wirtingerBar (fun w => inner ℂ (b i) (ψ w)) z = inner ℂ (b i) (dzbar ψ z) := fun i z => by
    have h := dz_clm (innerSL ℂ (b i)) ((h1.differentiable one_ne_zero) z)
    rw [dz_eq_wirtinger, dzbar_eq_wirtingerBar] at h
    exact h
  have hAd : ∀ i, ∀ z ∈ upperHalfPlaneSet,
      wirtinger (fun w => inner ℂ (A w) (b i)) z = inner ℂ (dzbar A z) (b i) ∧
      wirtingerBar (fun w => inner ℂ (A w) (b i)) z = inner ℂ (dz A z) (b i) := fun i z hz => by
    have h := wirtinger_inner ((hA.differentiableOn one_ne_zero).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)) (differentiableAt_const (b i) (x := z))
    have h0 : dz (fun _ : ℂ => b i) z = 0 ∧ dzbar (fun _ : ℂ => b i) z = 0 := by
      simp [dz, dzbar]
    rwa [h0.1, h0.2, inner_zero_right, add_zero, add_zero] at h
  have hsub : ∀ i, tsupport (fun z => inner ℂ (b i) (ψ z)) ⊆ upperHalfPlaneSet := fun i =>
    (hsupp i).trans hψU
  have hc : ∀ i, HasCompactSupport fun z => inner ℂ (b i) (ψ z) := fun i =>
    hψc.of_isClosed_subset (isClosed_tsupport _) (hsupp i)
  have key := fun i => integral_wirtinger_mul_wirtingerBar isOpen_upperHalfPlaneSet (hAi i)
    (hψi i) (hc i) (hsub i)
  have hdA := continuousOn_dz isOpen_upperHalfPlaneSet hA
  have hdψ := continuousOn_dz isOpen_univ h1.contDiffOn
  have hd0 : ∀ z ∉ upperHalfPlaneSet, dz ψ z = 0 ∧ dzbar ψ z = 0 := fun z hz =>
    dz_of_notMem_tsupport fun hm => hz (hψU hm)
  have hint : ∀ i {F G : ℂ → V}, ContinuousOn F upperHalfPlaneSet → ContinuousOn G univ →
      (∀ z ∉ tsupport ψ, G z = 0) → Integrable fun z => inner ℂ (F z) (b i) * inner ℂ (b i) (G z) :=
    fun i F G hF hG hG0 => by
      have hs : tsupport (fun z => inner ℂ (b i) (G z)) ⊆ tsupport ψ :=
        closure_minimal (fun z hz => by_contra fun hn => hz (by simp [hG0 z hn]))
          (isClosed_tsupport _)
      exact integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet (hF.inner continuousOn_const)
        (continuousOn_univ.1 (continuousOn_const.inner hG))
        (hψc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hψU)
  have hdt : ∀ z ∉ tsupport ψ, dz ψ z = 0 ∧ dzbar ψ z = 0 := fun z hz => dz_of_notMem_tsupport hz
  have hsum : ∀ F G : ℂ → V, ∫ z, inner ℂ (F z) (G z) =
      ∫ z, ∑ i, inner ℂ (F z) (b i) * inner ℂ (b i) (G z) := fun F G =>
    integral_congr_ae (Eventually.of_forall fun z => (b.sum_inner_mul_inner _ _).symm)
  rw [hsum, hsum, integral_finsetSum _ fun i _ => hint i hdA.1 hdψ.1 fun z hz => (hdt z hz).1,
    integral_finsetSum _ fun i _ => hint i hdA.2 hdψ.2 fun z hz => (hdt z hz).2]
  refine Finset.sum_congr rfl fun i _ => (Eq.trans ?_ (key i)).trans ?_ <;>
    refine integral_congr_ae (Eventually.of_forall fun z => ?_) <;>
    by_cases hz : z ∈ upperHalfPlaneSet
  · simp only [(hAd i z hz).2, (hψd i z).1]
  · simp only [(hψd i z).1, (hd0 z hz).1, inner_zero_right, mul_zero]
  · simp only [(hAd i z hz).1, (hψd i z).2]
  · simp only [(hψd i z).2, (hd0 z hz).2, inner_zero_right, mul_zero]

/-- **The two halves of the energy of an equivariant map agree.** -/
theorem IsCutoff.integral_norm_dz_eq [FiniteDimensional ℂ V] {χ : ℂ → ℝ} (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) {φ : ℂ → V} (hφ : IsAffineEquivariant ι R 0 φ)
    (hd : ContDiffOn ℝ ∞ φ upperHalfPlaneSet) :
    ∫ z, χ z * ‖dz φ z‖ ^ 2 = ∫ z, χ z * ‖dzbar φ z‖ ^ 2 := by
  set ψ : ℂ → V := fun w => χ w • φ w with hψdef
  have hψU : tsupport ψ ⊆ upperHalfPlaneSet :=
    (tsupport_smul_subset_left χ φ).trans hχ.tsupport_subset
  have hψc : HasCompactSupport ψ := hχ.hasCompactSupport.smul_right
  have hψ : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ upperHalfPlaneSet
    · exact hχ.contDiff.contDiffAt.smul (hd.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw))
    · exact contDiffAt_const (c := (0 : V)).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun hm => hw (hψU hm))
  have hd1 : ContDiffOn ℝ 1 φ upperHalfPlaneSet := hd.of_le (by norm_num)
  have hdφ := continuousOn_dz isOpen_upperHalfPlaneSet hd1
  have hper : ∀ z ∈ upperHalfPlaneSet, periodize ι (fun γ w => R γ⁻¹ (ψ w)) z = φ z :=
    fun z hz => hχ.periodize_smul h hφ hz
  have hform : IsEquivariantForm ι R (dz φ) := fun γ z hz => (hφ.dz_moebius hd1 γ hz).1
  -- the total energy
  have htot := integral_pairing_periodize h hχ.contDiff.continuous hχ.hasCompactSupport
    hχ.tsupport_subset hχ.periodize_eq hφ hd1 hψ hψc hψU
  have hχ0 : ∀ z ∉ upperHalfPlaneSet, χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)
  have hcongr : ∀ z ∈ upperHalfPlaneSet, dz (periodize ι fun γ w => R γ⁻¹ (ψ w)) z = dz φ z ∧
      dzbar (periodize ι fun γ w => R γ⁻¹ (ψ w)) z = dzbar φ z := fun z hz =>
    dz_congr (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) hper)
  have hint : ∀ G : ℂ → V, ContinuousOn G upperHalfPlaneSet →
      Integrable fun z => χ z * ‖G z‖ ^ 2 := fun G hG =>
    Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.mul (hG.norm.pow 2)) isOpen_upperHalfPlaneSet
      ((tsupport_mul_subset_left (f := χ)).trans hχ.tsupport_subset)) hχ.hasCompactSupport.mul_right
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hdψ := continuousOn_dz isOpen_univ hψ1.contDiffOn
  have hdt : ∀ z ∉ tsupport ψ, dz ψ z = 0 ∧ dzbar ψ z = 0 := fun z hz => dz_of_notMem_tsupport hz
  have hts : tsupport (dz ψ) ⊆ tsupport ψ := closure_minimal (fun z hz => by_contra fun hn =>
    hz (hdt z hn).1) (isClosed_tsupport _)
  have hleft : ((∫ z, χ z * ‖dz φ z‖ ^ 2 : ℝ) : ℂ) + ((∫ z, χ z * ‖dzbar φ z‖ ^ 2 : ℝ) : ℂ) =
      2 * ∫ z, inner ℂ (dz φ z) (dz ψ z) := by
    have e1 : ∫ z, χ z • formPairing φ (periodize ι fun γ w => R γ⁻¹ (ψ w)) z =
        ((∫ z, χ z * ‖dz φ z‖ ^ 2 : ℝ) : ℂ) + ((∫ z, χ z * ‖dzbar φ z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ofReal_add, ← integral_add (hint _ hdφ.1) (hint _ hdφ.2), ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ upperHalfPlaneSet
      · have e2 : formPairing φ (periodize ι fun γ w => R γ⁻¹ (ψ w)) z = formPairing φ φ z := by
          simp only [formPairing, (hcongr z hz).1, (hcongr z hz).2]
        simp only [e2, formPairing_self, Complex.real_smul]
        push_cast
        ring
      · simp [hχ0 z hz]
    have hi : ∀ {F G : ℂ → V}, ContinuousOn F upperHalfPlaneSet → ContinuousOn G univ →
        (∀ z ∉ tsupport ψ, G z = 0) → Integrable fun z => inner ℂ (F z) (G z) :=
      fun {F G} hF hG hG0 => by
        have hs : tsupport (fun z => inner ℂ (F z) (G z)) ⊆ tsupport ψ :=
          closure_minimal (fun z hz => by_contra fun hn => hz (by simp [hG0 z hn]))
            (isClosed_tsupport _)
        exact Continuous.integrable_of_hasCompactSupport
          (ContinuousOn.continuous_of_tsupport_subset (hF.inner (hG.mono (subset_univ _)))
            isOpen_upperHalfPlaneSet (hs.trans hψU))
          (hψc.of_isClosed_subset (isClosed_tsupport _) hs)
    have e2 := integral_inner_dz_eq_dzbar hd1 (hψ.of_le (WithTop.coe_le_coe.2 le_top :
      ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))) hψc hψU
    rw [← e1, htot, two_mul]
    nth_rw 2 [e2]
    exact integral_add (hi hdφ.1 hdψ.1 fun z hz => (hdt z hz).1)
      (hi hdφ.2 hdψ.2 fun z hz => (hdt z hz).2)
  have hhalf : ((∫ z, χ z * ‖dz φ z‖ ^ 2 : ℝ) : ℂ) = ∫ z, inner ℂ (dz ψ z) (dz φ z) := by
    have e := integral_inner_formSum (R := R) h hχ.hasCompactSupport.isCompact hχ.tsupport_subset
      (F := fun w => χ w • dz φ w) (ψ := dz ψ) (Continuous.integrable_of_hasCompactSupport
        (ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.smul hdφ.1)
          isOpen_upperHalfPlaneSet ((tsupport_smul_subset_left χ _).trans hχ.tsupport_subset))
        hχ.hasCompactSupport.smul_right)
      (fun z hz => subset_tsupport _ fun hn => hz (by simp [hn])) (continuousOn_univ.1 hdψ.1)
      (hψc.of_isClosed_subset (isClosed_tsupport _) hts) (hts.trans hψU)
    have e1 : ∫ z, inner ℂ (dz ψ z) (dz φ z) =
        ∫ z, inner ℂ (dz ψ z) (formSum ι R (fun w => χ w • dz φ w) z) :=
      integral_congr_ae (Eventually.of_forall fun z => by
        by_cases hz : z ∈ upperHalfPlaneSet
        · simp only [hχ.formSum_smul h hform hz]
        · simp only [(hdt z fun hm => hz (hψU hm)).1, inner_zero_left])
    rw [e1, e, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [← dz_periodize_eq_formSum h hψ1 hψc hψU hz, (hcongr z hz).1]
      rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp
    · simp [hχ0 z hz]
  have hconj : ∫ z, inner ℂ (dz φ z) (dz ψ z) = ((∫ z, χ z * ‖dz φ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.conj_ofReal, hhalf, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun z => (inner_conj_symm _ _).symm)
  rw [hconj, two_mul, add_right_inj] at hleft
  exact_mod_cast hleft.symm

end FurtherTheory.Faithful
