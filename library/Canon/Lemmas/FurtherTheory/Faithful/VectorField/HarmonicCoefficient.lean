/-
The coefficients of a section over a complex torus of a bundle of one-forms are harmonic functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusCoefficient
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusSection

/-!
# Harmonic coefficients

The derivatives `∂̄` of a holomorphic section over a complex torus of a bundle of one-forms have
primitives.  For each character of the parameter space the coefficients of all the primitives are
multiples of one harmonic function on the half-plane, unless they have values where all the factors
vanish.  The square sum of these harmonic functions is invariant and bounded, so they are constant,
and the section is zero.

## Main results

* `FurtherTheory.Faithful.exists_harmonic`: the harmonic functions.
* `FurtherTheory.Faithful.eq_zero_of_torusCoeff_primitive`: the section is zero.
-/

open Complex MeasureTheory Set Filter Topology Function EllipticTorus
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open Module (Basis Dual)
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {G : Type*} [Group G] {ι : G →* SL(2, ℝ)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Λ : Submodule ℤ V} {Ω : V → ℂ → ℂ} {R : V → G →* ℂ} {ψ : V → ℂ} {f g : V → ℂ → ℂ}
  {κ : Type*} [Fintype κ] {b : Basis κ ℝ V} {η : Dual ℝ V} {z : ℂ}

/-- The holomorphic function whose conjugate is the factor of the coefficients under the corrected
derivative along `v`. -/
def torusWeight (Ω : V → ℂ → ℂ) (η : Dual ℝ V) (v : V) (z : ℂ) : ℂ :=
  2 * Ω v z - η (I • v) - I * η v

/-- **The coefficients of a corrected derivative.** -/
theorem torusCoeff_torusDeriv (hη : ∀ k, cexp (I * η (b k)) = ψ (b k))
    (hg : ∀ k a, g (a + b k) z = ψ (b k) * g a z) (hd : ContDiff ℝ ∞ fun a => g a z) (v : V) :
    torusCoeff b η (fun a => torusDeriv Ω v g a z) =
      conj (torusWeight Ω η v z) * torusCoeff b η fun a => g a z := by
  have h1 : ContDiff ℝ 1 fun a => g a z := hd.of_le (by simp)
  have h2 : ∀ w, Continuous fun a => fderiv ℝ (fun a => g a z) a w := fun w =>
    (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h3 : ∀ w c, Continuous fun a => c * fderiv ℝ (fun a => g a z) a w := fun w c =>
    continuous_const.mul (h2 w)
  have h4 : ∀ c, Continuous fun a => c * g a z := fun c => continuous_const.mul h1.continuous
  refine (torusCoeff_add ((h2 v).add (h3 (I • v) I)) (h4 _)).trans ?_
  refine (congrArg (· + _) (torusCoeff_add (h2 v) (h3 (I • v) I))).trans ?_
  rw [torusCoeff_const_mul, torusCoeff_const_mul, torusCoeff_fderiv hη hg h1,
    torusCoeff_fderiv hη hg h1, torusWeight]
  simp only [map_sub, map_mul, map_ofNat, conj_ofReal, conj_I]
  linear_combination η (I • v) * torusCoeff b η (fun a => g a z) * I_sq

/-- The derivatives `∂` and `∂̄` are taken under the coefficients. -/
theorem dz_torusCoeff (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ upperHalfPlaneSet))
    (hz : z ∈ upperHalfPlaneSet) :
    dz (fun w => torusCoeff b η fun a => g a w) z = torusCoeff b η (fun a => dz (g a) z) ∧
      dzbar (fun w => torusCoeff b η fun a => g a w) z =
        torusCoeff b η fun a => dzbar (g a) z := by
  have hH := isOpen_upperHalfPlaneSet
  have h1 : ∀ v, Continuous fun a => fderiv ℝ (g a) z v := fun v => by
    have h2 : (fun a => fderiv ℝ (g a) z v) = fun a => fderiv ℝ (uncurry g) (a, z) (0, v) :=
      funext fun a => by
        have e := (((contDiffAt_of_univ_prod hg hz).differentiableAt (by simp)).hasFDerivAt.comp z
          (hasFDerivAt_prodMk_right a z)).fderiv
        exact (DFunLike.congr_fun e v).trans (by simp)
    rw [h2]
    refine Continuous.clm_apply ?_ continuous_const
    exact (hg.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hH) (by simp)).comp_continuous
      (by fun_prop) fun a => ⟨mem_univ a, hz⟩
  have h2 := (fderiv_torusCoeff (b := b) (η := η) hH hg hz).2
  have h3 : ∀ v c, Continuous fun a => c * fderiv ℝ (g a) z v := fun v c =>
    continuous_const.mul (h1 v)
  simp only [dz, dzbar, h2, smul_eq_mul, sub_eq_add_neg, ← neg_mul]
  rw [torusCoeff_const_mul, torusCoeff_const_mul]
  refine ⟨congrArg _ ?_, congrArg _ ?_⟩
  · exact (congrArg _ (torusCoeff_const_mul (-I)).symm).trans
      (torusCoeff_add (h1 1) (h3 I (-I))).symm
  · exact (congrArg _ (torusCoeff_const_mul I).symm).trans
      (torusCoeff_add (h1 1) (h3 I I)).symm

theorem IsTorusFamily.hasDerivAt_torusWeight (T : IsTorusFamily ι Λ Ω R) (v : V)
    (hz : z ∈ upperHalfPlaneSet) : HasDerivAt (torusWeight Ω η v) (2 * deriv (Ω v) z) z :=
  (((T.differentiableOn v).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt.const_mul 2).sub_const _ |>.sub_const _

/-- **The coefficients of the primitives.**  If the coefficients of primitives vanish where the
factors do, all coefficients of primitives are multiples of one harmonic function. -/
theorem exists_harmonic [FiniteDimensional ℂ V] (h : IsProperCocompact ι)
    (T : IsTorusFamily ι Λ Ω R) (hf : IsTorusSection ι Λ Ω R ψ f) (hb : ∀ k, b k ∈ Λ)
    (hη : ∀ k, cexp (I * η (b k)) = ψ (b k))
    (h0 : ∀ z ∈ upperHalfPlaneSet, ∃ v g, IsTorusPrimitive ι Λ Ω R ψ f v g ∧
      (torusWeight Ω η v z ≠ 0 ∨
        torusCoeff b η (fun a => g a z) = 0 ∧ deriv (Ω v) z ≠ 0)) :
    ∃ B C : ℂ → ℂ, DifferentiableOn ℂ B upperHalfPlaneSet ∧
      DifferentiableOn ℂ C upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, deriv B z = torusCoeff b η fun a => f a z) ∧
      ∀ v g, IsTorusPrimitive ι Λ Ω R ψ f v g → ∀ z ∈ upperHalfPlaneSet,
        torusCoeff b η (fun a => g a z) = conj (torusWeight Ω η v z) * (B z + conj (C z)) := by
  have hH := isOpen_upperHalfPlaneSet
  have hfd : DifferentiableOn ℂ (fun w => torusCoeff b η fun a => f a w) upperHalfPlaneSet :=
    fun z hz => by
      refine (differentiableAt_of_wirtingerBar_eq_zero
        (fderiv_torusCoeff hH hf.contDiffOn hz).1 ?_).differentiableWithinAt
      rw [← dzbar_eq_wirtingerBar, (dz_torusCoeff hf.contDiffOn hz).2]
      have h1 : ∀ a, dzbar (f a) z = 0 := fun a => by
        rw [dzbar_eq_wirtingerBar]
        exact (wirtinger_of_differentiableAt
          ((hf.differentiableOn a).differentiableAt (hH.mem_nhds hz))).2
      simp [h1, torusCoeff, torusTwist]
  obtain ⟨B, hB⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hfd
  have hB' : ∀ z ∈ upperHalfPlaneSet, HasDerivAt B (torusCoeff b η fun a => f a z) z :=
    fun z hz => (hB z hz).hasDerivAt (hH.mem_nhds hz)
  have hW : ∀ v, ∀ z ∈ upperHalfPlaneSet,
      HasDerivAt (torusWeight Ω η v) (2 * deriv (Ω v) z) z := fun v z hz =>
    T.hasDerivAt_torusWeight v hz
  have hc : ∀ v g, IsTorusPrimitive ι Λ Ω R ψ f v g → ∀ w, ∀ z ∈ upperHalfPlaneSet,
      torusCoeff b η (fun a => torusDeriv Ω w g a z) =
        conj (torusWeight Ω η w z) * torusCoeff b η fun a => g a z := fun v g hg w z hz =>
    torusCoeff_torusDeriv hη (fun k a => hg.apply_add _ (hb k) a z hz)
      (contDiff_of_univ_prod hg.contDiffOn hz) w
  let J := {p : V × (V → ℂ → ℂ) // IsTorusPrimitive ι Λ Ω R ψ f p.1 p.2}
  let u : J → ℂ → ℂ := fun j z => conj (torusCoeff b η (fun a => j.1.2 a z) +
    -conj (torusWeight Ω η j.1.1 z) * B z)
  have hu : ∀ j, DifferentiableOn ℂ (u j) upperHalfPlaneSet := fun j z hz => by
    have h1 := (hW j.1.1 z hz).differentiableAt
    have h2 := (hB' z hz).differentiableAt
    have h3 := (fderiv_torusCoeff (b := b) (η := η) hH j.2.contDiffOn hz).1
    have h4 : DifferentiableAt ℝ (fun z => conj (torusWeight Ω η j.1.1 z)) z :=
      conjCLE.differentiableAt.comp z (h1.restrictScalars ℝ)
    have h5 := h4.fun_neg.fun_mul (h2.restrictScalars ℝ)
    refine (differentiableAt_of_wirtingerBar_eq_zero
      (conjCLE.differentiableAt.comp z (h3.fun_add h5)) ?_).differentiableWithinAt
    have h6 : wirtinger (fun z => -conj (torusWeight Ω η j.1.1 z)) z = 0 := by
      simp only [← neg_one_mul (conj _)]
      rw [(wirtinger_const_mul _ h4).1, (wirtinger_conj (h1.restrictScalars ℝ)).1,
        (wirtinger_of_differentiableAt h1).2, map_zero, mul_zero]
    refine (wirtinger_conj (h3.fun_add h5)).2.trans ?_
    rw [(wirtinger_add h3 h5).1, (wirtinger_mul h4.fun_neg (h2.restrictScalars ℝ)).1, h6,
      (wirtinger_of_differentiableAt h2).1, (hB' z hz).deriv, ← dz_eq_wirtinger,
      (dz_torusCoeff j.2.contDiffOn hz).1, funext fun a => j.2.dz_eq a z hz,
      torusCoeff_torusDeriv hη (fun k a => hf.apply_add _ (hb k) a z hz)
        (contDiff_of_univ_prod hf.contDiffOn hz)]
    simp
  have hr : ∀ j k : J, ∀ z ∈ upperHalfPlaneSet,
      torusWeight Ω η j.1.1 z * u k z = torusWeight Ω η k.1.1 z * u j z := fun j k z hz => by
    have h1 := hc _ _ k.2 j.1.1 z hz
    rw [funext fun a => j.2.torusDeriv_eq h T hf.contDiffOn k.2 a hz, hc _ _ j.2 _ z hz] at h1
    have h2 := congrArg conj h1
    simp only [map_mul, conj_conj] at h2
    simp only [u, map_add, map_mul, map_neg, conj_conj]
    linear_combination -h2
  obtain ⟨C, hC, hCu⟩ := exists_holomorphic_quotient (w := fun j : J => torusWeight Ω η j.1.1) hH hu
    (fun j z hz => (hW _ z hz).differentiableAt.differentiableWithinAt)
    hr fun z hz => by
      obtain ⟨v, g, hg, hv⟩ := h0 z hz
      refine ⟨⟨(v, g), hg⟩, ?_⟩
      by_cases hw : torusWeight Ω η v z = 0
      · obtain ⟨hv1, hv2⟩ := hv.resolve_left (not_not.2 hw)
        refine Or.inr ⟨?_, ?_⟩
        · simp [u, hw, hv1]
        · rw [(hW v z hz).deriv]
          exact mul_ne_zero two_ne_zero hv2
      · exact Or.inl hw
  refine ⟨B, C, fun z hz => (hB' z hz).differentiableAt.differentiableWithinAt, hC,
    fun z hz => (hB' z hz).deriv, fun v g hg z hz => ?_⟩
  have h1 := congrArg conj (hCu ⟨(v, g), hg⟩ z hz)
  simp only [u, conj_conj, map_mul] at h1
  linear_combination h1

/-- A real linear form is determined by its character. -/
theorem dual_eq_of_exp_eq {s t : Dual ℝ V} (h : ∀ a, cexp (I * s a) = cexp (I * t a)) : s = t := by
  refine LinearMap.ext fun a => ?_
  by_contra hne
  have h1 : s a - t a ≠ 0 := sub_ne_zero.2 hne
  have h2 := h ((Real.pi / (s a - t a)) • a)
  have h3 : cexp (Real.pi * I) = 1 := by
    have h4 : (Real.pi * I : ℂ) = I * s ((Real.pi / (s a - t a)) • a) -
        I * t ((Real.pi / (s a - t a)) • a) := by
      rw [map_smul, map_smul, ← mul_sub, ← ofReal_sub, smul_eq_mul, smul_eq_mul, ← mul_sub,
        div_mul_cancel₀ _ h1, mul_comm]
    rw [h4, Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
  rw [exp_pi_mul_I] at h3
  norm_num at h3

theorem phaseAt_eq_exp (f : ℂ → ℂ) (z : ℂ) : phaseAt f z = cexp (I * (2 * (f z).im : ℝ)) := by
  rw [phaseAt, sub_conj, mul_comm]

namespace IsTorusFamily

/-- Twice the imaginary part of the functions of a torus family at a point, as a linear form. -/
theorem exists_dual (T : IsTorusFamily ι Λ Ω R) (hz : z ∈ upperHalfPlaneSet) :
    ∃ s : Dual ℝ V, ∀ a, s a = 2 * (Ω a z).im := by
  obtain ⟨L, hL⟩ := T.exists_linearMap hz
  exact ⟨(2 : ℝ) • imLm ∘ₗ L.restrictScalars ℝ, fun a => by simp [← hL]⟩

/-- The factor of the coefficients in terms of the linear form at the point. -/
theorem torusWeight_eq (T : IsTorusFamily ι Λ Ω R) (hz : z ∈ upperHalfPlaneSet) {s : Dual ℝ V}
    (hs : ∀ a, s a = 2 * (Ω a z).im) (η : Dual ℝ V) (v : V) :
    torusWeight Ω η v z = (s - η) (I • v) + I * (s - η) v := by
  have h1 : s (I • v) = 2 * (Ω v z).re := by rw [hs, T.map_smul _ _ _ hz, I_mul_im]
  rw [torusWeight, LinearMap.sub_apply, LinearMap.sub_apply, h1, hs]
  conv_lhs => rw [← re_add_im (Ω v z)]
  push_cast
  ring

/-- The characters of a torus family and the values of the functions change together. -/
theorem exists_shift (T : IsTorusFamily ι Λ Ω R) (γ : G) :
    ∃ s : Dual ℝ V, (∀ a, R a γ = R 0 γ * cexp (I * s a)) ∧ ∀ a, ∀ z ∈ upperHalfPlaneSet,
      2 * (Ω a (moebius (ι γ) z)).im = 2 * (Ω a z).im + s a := by
  have h1 : ∀ z ∈ upperHalfPlaneSet, ∃ s : Dual ℝ V, (∀ a, R a γ = R 0 γ * cexp (I * s a)) ∧
      ∀ a, 2 * (Ω a (moebius (ι γ) z)).im = 2 * (Ω a z).im + s a := fun z hz => by
    obtain ⟨s, hs⟩ := T.exists_dual hz
    obtain ⟨t, ht⟩ := T.exists_dual (moebius_mem (ι γ) hz)
    refine ⟨t - s, fun a => ?_, fun a => by rw [LinearMap.sub_apply, hs, ht]; ring⟩
    have h2 := T.apply_moebius a γ z hz
    rw [phaseAt_eq_exp, phaseAt_eq_exp, ← hs, ← ht] at h2
    rw [LinearMap.sub_apply, ofReal_sub, mul_sub, Complex.exp_sub, ← mul_div_assoc, ← h2,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hR : R 0 γ ≠ 0 := norm_ne_zero_iff.1 (by rw [T.norm_eq]; exact one_ne_zero)
  obtain ⟨s, hs, -⟩ := h1 I hI
  refine ⟨s, hs, fun a z hz => ?_⟩
  obtain ⟨t, ht, ht'⟩ := h1 z hz
  rw [ht' a, dual_eq_of_exp_eq fun a => mul_left_cancel₀ hR ((hs a).symm.trans (ht a))]

theorem torusWeight_moebius (T : IsTorusFamily ι Λ Ω R) {γ : G} {s : Dual ℝ V}
    (hs : ∀ a, ∀ z ∈ upperHalfPlaneSet,
      2 * (Ω a (moebius (ι γ) z)).im = 2 * (Ω a z).im + s a) (η : Dual ℝ V) (v : V)
    (hz : z ∈ upperHalfPlaneSet) :
    torusWeight Ω (η + s) v (moebius (ι γ) z) = torusWeight Ω η v z := by
  obtain ⟨t, ht⟩ := T.exists_dual hz
  rw [T.torusWeight_eq (moebius_mem (ι γ) hz) (s := t + s) fun a => by
      rw [hs a z hz, LinearMap.add_apply, ht], T.torusWeight_eq hz ht, add_sub_add_right_eq_sub]

end IsTorusFamily

/-- The coefficients of an equivariant family at a translate of a point. -/
theorem torusCoeff_moebius {γ : G} {s : Dual ℝ V} (hs : ∀ a, R a γ = R 0 γ * cexp (I * s a))
    (hg : ∀ a, g a (moebius (ι γ) z) = R a γ * g a z) :
    torusCoeff b (η + s) (fun a => g a (moebius (ι γ) z)) =
      R 0 γ * torusCoeff b η fun a => g a z := by
  rw [funext fun a => (hg a).trans (by rw [hs a, mul_assoc] :
    _ = R 0 γ * (cexp (I * s a) * g a z)), torusCoeff_const_mul, torusCoeff_character_mul,
    add_sub_cancel_right]

/-- The square sum of the harmonic functions is bounded on compact sets. -/
theorem exists_sum_sq_le (T : IsTorusFamily ι Λ Ω R) (hb : ∀ k, b k ∈ Λ)
    {H : {η : Dual ℝ V // ∀ l ∈ Λ, cexp (I * η l) = ψ l} → ℂ → ℂ}
    (hH : ∀ ξ, ContinuousOn (H ξ) upperHalfPlaneSet) {G : κ → V → ℂ → ℂ}
    (hG : ∀ k, ContinuousOn (uncurry (G k)) (univ ×ˢ upperHalfPlaneSet))
    (hGH : ∀ ξ k, ∀ z ∈ upperHalfPlaneSet, torusCoeff b ξ.1 (fun a => G k a z) =
      conj (torusWeight Ω ξ.1 (b k) z) * H ξ z)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ upperHalfPlaneSet) :
    ∃ M, ∀ z ∈ K, ∀ F : Finset _, ∑ ξ ∈ F, ‖H ξ z‖ ^ 2 ≤ M := by
  classical
  obtain ⟨m, hm⟩ := hK.exists_bound_of_continuousOn (f := fun z => ∑ k, 2 * ‖Ω (b k) z‖)
    (continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul ((T.differentiableOn (b k)).continuousOn.mono hKU).norm)
  have hfin := (finite_setOf_exp_eq b ψ (1 + m)).preimage
    (f := fun ξ : {η : Dual ℝ V // ∀ l ∈ Λ, cexp (I * η l) = ψ l} => ξ.1)
    Subtype.val_injective.injOn
  choose P hP using fun ξ => hK.exists_bound_of_continuousOn ((hH ξ).mono hKU)
  have hN : ∀ k, ∃ N, ∀ z ∈ K, ∀ t ∈ unitCube κ, ‖G k (b.equivFunL.symm t) z‖ ≤ N := fun k => by
    have h1 : IsCompact (b.equivFunL.symm '' Icc 0 1) :=
      isCompact_Icc.image b.equivFunL.symm.continuous
    obtain ⟨N, hN⟩ := (h1.prod hK).exists_bound_of_continuousOn
      ((hG k).mono (prod_mono (subset_univ _) hKU))
    exact ⟨N, fun z hz t ht => hN (_, z) ⟨mem_image_of_mem _ (unitCube_subset_Icc ht), hz⟩⟩
  choose N hN using hN
  refine ⟨∑ ξ ∈ hfin.toFinset, P ξ ^ 2 + ∑ k, N k ^ 2, fun z hz F => ?_⟩
  have h1 : ∀ ξ, ‖H ξ z‖ ^ 2 ≤ (if ξ ∈ hfin.toFinset then P ξ ^ 2 else 0) +
      ∑ k, ‖torusCoeff b ξ.1 fun a => G k a z‖ ^ 2 := fun ξ => by
    have h2 : ∀ k, 0 ≤ ‖torusCoeff b ξ.1 fun a => G k a z‖ ^ 2 := fun k => by positivity
    split_ifs with hξ
    · exact (pow_le_pow_left₀ (norm_nonneg _) (hP ξ z hz) 2).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => h2 k))
    · rw [Set.Finite.mem_toFinset, mem_preimage, Set.mem_ofPred_eq, not_forall] at hξ
      obtain ⟨k, hk⟩ := hξ
      have h3 : 1 + m < |ξ.1 (b k)| := not_le.1 fun h => hk ⟨ξ.2 _ (hb k), h⟩
      obtain ⟨s, hs⟩ := T.exists_dual (hKU hz)
      have h4 : 2 * ‖Ω (b k) z‖ ≤ m := (Finset.single_le_sum (f := fun k => 2 * ‖Ω (b k) z‖)
        (fun k _ => by positivity) (Finset.mem_univ k)).trans ((le_abs_self _).trans (hm z hz))
      have h5 : 1 ≤ ‖conj (torusWeight Ω ξ.1 (b k) z)‖ := by
        rw [RCLike.norm_conj]
        refine le_trans ?_ (abs_im_le_norm _)
        rw [T.torusWeight_eq (hKU hz) hs, add_im, ofReal_im, zero_add, I_mul_im, ofReal_re,
          LinearMap.sub_apply, hs]
        have h6 := abs_sub_abs_le_abs_sub (ξ.1 (b k)) (2 * (Ω (b k) z).im)
        rw [abs_sub_comm, abs_mul, abs_two] at h6
        linarith [abs_im_le_norm (Ω (b k) z)]
      have h6 : ‖H ξ z‖ ≤ ‖torusCoeff b ξ.1 fun a => G k a z‖ := by
        rw [hGH ξ k z (hKU hz), norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) h5
      rw [zero_add]
      exact (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans
        (Finset.single_le_sum (fun k _ => h2 k) (Finset.mem_univ k))
  refine (Finset.sum_le_sum fun ξ _ => h1 ξ).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_comm]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun _ _ _ => by positivity) (Finset.sum_le_sum fun k _ => ?_)
  have h2 : Continuous fun a => G k a z := (hG k).comp_continuous (f := fun a => (a, z))
    (by fun_prop) fun a => ⟨mem_univ a, hKU hz⟩
  have h3 := sum_norm_torusCoeff_sq_le (b := b) (ψ := ψ) h2
    (F := F.map (Embedding.subtype _)) fun η hη j => by
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_map.1 hη
      exact ξ.2 _ (hb j)
  rw [Finset.sum_map] at h3
  refine h3.trans ((Real.le_norm_self _).trans
    ((norm_setIntegral_le_of_norm_le_const (C := N k ^ 2) ?_ fun t ht => ?_).trans_eq ?_))
  · simp [volume_unitCube]
  · rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hN k z hz t ht) 2
  · simp [Measure.real, volume_unitCube]

/-- A section whose primitives have no coefficients at the common zeros of the factors is zero. -/
theorem eq_zero_of_torusCoeff_primitive [FiniteDimensional ℂ V] (h : IsProperCocompact ι)
    (T : IsTorusFamily ι Λ Ω R) (hf : IsTorusSection ι Λ Ω R ψ f) (hb : ∀ k, b k ∈ Λ)
    (hψ : ∀ k, ‖ψ (b k)‖ = 1) (hp : ∀ v, ∃ g, IsTorusPrimitive ι Λ Ω R ψ f v g)
    (h0 : ∀ η : Dual ℝ V, (∀ l ∈ Λ, cexp (I * η l) = ψ l) → ∀ z ∈ upperHalfPlaneSet,
      ∃ v g, IsTorusPrimitive ι Λ Ω R ψ f v g ∧
        (torusWeight Ω η v z ≠ 0 ∨
          torusCoeff b η (fun a => g a z) = 0 ∧ deriv (Ω v) z ≠ 0)) (a : V)
    (hz : z ∈ upperHalfPlaneSet) : f a z = 0 := by
  have hU := isOpen_upperHalfPlaneSet
  let Ξ := {η : Dual ℝ V // ∀ l ∈ Λ, cexp (I * η l) = ψ l}
  choose B C hB hC hBf hBC using fun ξ : Ξ =>
    exists_harmonic h T hf hb (fun k => ξ.2 _ (hb k)) (h0 ξ.1 ξ.2)
  choose G hG using fun k => hp (b k)
  obtain ⟨K, hK, hKU, hKc⟩ := h.2
  have hHc : ∀ ξ, ContinuousOn (fun z => B ξ z + conj (C ξ z)) upperHalfPlaneSet := fun ξ =>
    (hB ξ).continuousOn.add (continuous_conj.comp_continuousOn (hC ξ).continuousOn)
  obtain ⟨M, hM⟩ := exists_sum_sq_le T hb hHc (fun k => (hG k).contDiffOn.continuousOn)
    (fun ξ k z hz => hBC ξ _ _ (hG k) z hz) hK hKU
  have hder : ∀ ξ : Ξ, ∀ z ∈ upperHalfPlaneSet, torusCoeff b ξ.1 (fun a => f a z) = 0 :=
    fun ξ z hz => by
      rw [← hBf ξ z hz]
      refine deriv_eq_zero_of_sum_sq_le hU isPreconnected_upperHalfPlaneSet hB hC hK hKU
        (fun z hz => ?_) hM ξ hz
      obtain ⟨γ, hγ⟩ := hKc z hz
      obtain ⟨s, hs, hsΩ⟩ := T.exists_shift γ
      have hR : R 0 γ ≠ 0 := norm_ne_zero_iff.1 (by rw [T.norm_eq]; exact one_ne_zero)
      have hs1 : ∀ l ∈ Λ, cexp (I * s l) = 1 := fun l hl => by
        have h1 := T.apply_add l hl 0 γ
        rw [zero_add, hs l] at h1
        exact mul_left_cancel₀ hR (h1.trans (mul_one _).symm)
      refine ⟨_, hγ, (Equiv.addRight s).subtypeEquiv fun η => forall₂_congr fun l hl => ?_,
        fun ξ => ?_⟩
      · rw [Equiv.coe_addRight, LinearMap.add_apply, ofReal_add, mul_add, Complex.exp_add,
          hs1 l hl, mul_one]
      · set ξ' : Ξ := (Equiv.addRight s).subtypeEquiv _ ξ with hξ'
        have h1 : B ξ' (moebius (ι γ) z) + conj (C ξ' (moebius (ι γ) z)) =
            R 0 γ * (B ξ z + conj (C ξ z)) := by
          obtain ⟨v, g, hg, hv⟩ := h0 ξ.1 ξ.2 z hz
          have h2 : ∀ᶠ y in 𝓝[≠] z, torusWeight Ω ξ.1 v y ≠ 0 := by
            have h3 := T.hasDerivAt_torusWeight (η := ξ.1) v hz
            by_cases hw : torusWeight Ω ξ.1 v z = 0
            · exact h3.eventually_ne (mul_ne_zero two_ne_zero (hv.resolve_left (not_not.2 hw)).2)
            · exact (h3.continuousAt.eventually_ne hw).filter_mono nhdsWithin_le_nhds
          have h3 : ∀ᶠ y in 𝓝[≠] z, B ξ' (moebius (ι γ) y) + conj (C ξ' (moebius (ι γ) y)) =
              R 0 γ * (B ξ y + conj (C ξ y)) := by
            filter_upwards [h2, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with y hy hyU
            have h4 := torusCoeff_moebius (b := b) (η := ξ.1) hs
              (fun a => hg.apply_moebius a γ y hyU)
            have h5 := hBC ξ' v g hg _ (moebius_mem (ι γ) hyU)
            rw [hBC ξ v g hg y hyU] at h4
            rw [show ξ'.1 = ξ.1 + s from rfl, T.torusWeight_moebius hsΩ _ _ hyU, h4] at h5
            refine mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hy) (h5.symm.trans ?_)
            ring
          have h4 := (hHc ξ').continuousAt (hU.mem_nhds (moebius_mem (ι γ) hz))
          have h5 := (hHc ξ).continuousAt (hU.mem_nhds hz)
          exact tendsto_nhds_unique_of_eventuallyEq
            ((h4.comp (differentiableAt_moebius (ι γ) hz).continuousAt).mono_left
              nhdsWithin_le_nhds)
            ((continuousAt_const.mul h5).mono_left nhdsWithin_le_nhds) h3
        rw [h1, norm_mul, T.norm_eq, one_mul]
  have hx := eq_zero_of_torusCoeff (b := b) (x := fun a => f a z) hψ
    (fun k a => hf.apply_add _ (hb k) a z hz) (contDiff_of_univ_prod hf.contDiffOn hz).continuous
    fun η hη => ?_
  · exact congrFun hx a
  · by_contra hne
    exact hne (hder ⟨η, fun l hl => exp_eq_of_torusCoeff_ne_zero hη
      (fun k a => hf.apply_add _ (hb k) a z hz) (fun a => hf.apply_add l hl a z hz) hne⟩ z hz)

end FurtherTheory.Faithful
