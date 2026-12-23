/-
Fourier coefficients of quasi-periodic functions on a vector space.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Parseval
import Canon.Lemmas.Analysis.ParametricSetIntegral

/-!
# Fourier coefficients of quasi-periodic functions

A function on a real vector space is quasi-periodic if it takes constant factors of modulus one
under the translations by the members of a basis.  Its coefficients are taken with respect to the
characters of the vector space that have the same factors.

## Main definitions

* `FurtherTheory.Faithful.torusCoeff`: the coefficients.

## Main results

* `FurtherTheory.Faithful.torusCoeff_fderiv`: coefficients of derivatives.
* `FurtherTheory.Faithful.sum_norm_torusCoeff_sq_le`: the inequality of Bessel.
* `FurtherTheory.Faithful.eq_zero_of_torusCoeff`: the coefficients determine the function.
* `FurtherTheory.Faithful.fderiv_torusCoeff`: derivatives in a parameter.
-/

open Complex MeasureTheory Set EllipticTorus Function
open Module (Basis Dual)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

/-- The unit vectors as periods give all periods. -/
theorem isPeriodic_of_forall_single {κ E : Type*} [Fintype κ] [DecidableEq κ] {X : (κ → ℝ) → E}
    (h : ∀ k, Periodic X (Pi.single k 1)) : IsPeriodic X := fun t n => by
  have h1 : ∀ s : Finset κ, Periodic X (∑ k ∈ s, n k • Pi.single k (1 : ℝ)) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro t; simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact ((h k).zsmul (n k)).add_period ih
  have h2 : (fun i => (n i : ℝ)) = ∑ k, n k • Pi.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  exact h2 ▸ h1 Finset.univ t

variable {κ : Type*} [Fintype κ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function in the coordinates of a basis, divided by a character. -/
def torusTwist (b : Basis κ ℝ V) (η : Dual ℝ V) (x : V → ℂ) (t : κ → ℝ) : ℂ :=
  cexp (-(I * η (b.equivFunL.symm t))) * x (b.equivFunL.symm t)

/-- The Fourier coefficient of a quasi-periodic function for the character `exp (i η)`. -/
def torusCoeff (b : Basis κ ℝ V) (η : Dual ℝ V) (x : V → ℂ) : ℂ :=
  ∫ t in unitCube κ, torusTwist b η x t

variable {b : Basis κ ℝ V} {η : Dual ℝ V} {x y : V → ℂ} {ψ : V → ℂ}

theorem continuous_torusTwist (hx : Continuous x) : Continuous (torusTwist b η x) := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have h1 : Continuous η := η.continuous_of_finiteDimensional
  unfold torusTwist
  fun_prop

theorem torusCoeff_add (hx : Continuous x) (hy : Continuous y) :
    torusCoeff b η (fun a => x a + y a) = torusCoeff b η x + torusCoeff b η y := by
  simp only [torusCoeff, torusTwist, mul_add]
  exact integral_add (integrableOn_unitCube (continuous_torusTwist hx))
    (integrableOn_unitCube (continuous_torusTwist hy))

theorem torusCoeff_const_mul (c : ℂ) :
    torusCoeff b η (fun a => c * x a) = c * torusCoeff b η x := by
  simp only [torusCoeff, torusTwist, mul_left_comm _ c]
  exact integral_const_mul c _

theorem torusCoeff_sum_mul {J : Type*} [Fintype J] (c : J → ℂ) {x : J → V → ℂ}
    (hx : ∀ j, Continuous (x j)) :
    torusCoeff b η (fun a => ∑ j, c j * x j a) = ∑ j, c j * torusCoeff b η (x j) := by
  simp only [← torusCoeff_const_mul]
  simp only [torusCoeff, torusTwist, Finset.mul_sum]
  exact integral_finsetSum _ fun j _ =>
    integrableOn_unitCube (continuous_torusTwist (continuous_const.mul (hx j)))

/-- A product with a character shifts the coefficients. -/
theorem torusCoeff_character_mul (s : Dual ℝ V) :
    torusCoeff b η (fun a => cexp (I * s a) * x a) = torusCoeff b (η - s) x := by
  simp only [torusCoeff, torusTwist, ← mul_assoc, ← Complex.exp_add, LinearMap.sub_apply,
    ofReal_sub]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  congr 2
  ring

section Periodic

variable (hη : ∀ k, cexp (I * η (b k)) = ψ (b k)) (hx : ∀ k a, x (a + b k) = ψ (b k) * x a)

include hη hx

/-- The quotient by a character with the same factors is periodic. -/
theorem isPeriodic_torusTwist : IsPeriodic (torusTwist b η x) := by
  classical
  refine isPeriodic_of_forall_single fun k t => ?_
  have h1 : b.equivFunL.symm (t + Pi.single k 1) = b.equivFunL.symm t + b k := by
    rw [map_add]
    refine congrArg _ (b.equivFunL.symm_apply_eq.2 (funext fun j => ?_))
    rw [Basis.equivFunL_apply, Basis.repr_self, Finsupp.single_eq_pi_single]
  rw [torusTwist, h1, hx, map_add, ofReal_add, mul_add, neg_add, Complex.exp_add, ← hη k,
    Complex.exp_neg (I * η (b k)), torusTwist]
  field_simp [Complex.exp_ne_zero]

/-- **The coefficients of a derivative.** -/
theorem torusCoeff_fderiv (hd : ContDiff ℝ 1 x) (v : V) :
    torusCoeff b η (fun a => fderiv ℝ x a v) = I * η v * torusCoeff b η x := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  set T := b.equivFunL.symm.toContinuousLinearMap with hT
  set ηL : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap η with hηL
  have h1 : ∀ t, HasFDerivAt (torusTwist b η x) _ t := fun t =>
    ((((ofRealCLM.comp (ηL.comp T)).hasFDerivAt (x := t)).const_mul I).neg.cexp).mul
      (((hd.differentiable one_ne_zero (T t)).hasFDerivAt).comp t T.hasFDerivAt)
  have h2 : ∀ t, fderiv ℝ (torusTwist b η x) t (b.equivFunL v) =
      torusTwist b η (fun a => fderiv ℝ x a v) t - I * η v * torusTwist b η x t := fun t => by
    rw [(h1 t).fderiv]
    simp [torusTwist, hT, hηL]
    ring
  have hc : ContDiff ℝ 1 (torusTwist b η x) :=
    (contDiff_const.mul ((ofRealCLM.comp (ηL.comp T)).contDiff)).neg.cexp.mul (hd.comp T.contDiff)
  have h3 := integral_fderiv_apply_eq_zero (isPeriodic_torusTwist hη hx) hc (b.equivFunL v)
  simp only [h2] at h3
  rw [integral_sub, integral_const_mul, sub_eq_zero] at h3
  · exact h3
  · exact integrableOn_unitCube (continuous_torusTwist
      ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  · exact (integrableOn_unitCube (continuous_torusTwist hd.continuous)).const_mul _

/-- A further factor of a function is one of the characters with a coefficient. -/
theorem exp_eq_of_torusCoeff_ne_zero {l : V} {c : ℂ} (hl : ∀ a, x (a + l) = c * x a)
    (h0 : torusCoeff b η x ≠ 0) : cexp (I * η l) = c := by
  have h1 := integral_translate (isPeriodic_torusTwist hη hx) (b.equivFunL l)
  have h2 : ∀ t, torusTwist b η x (t + b.equivFunL l) =
      cexp (-(I * η l)) * c * torusTwist b η x t := fun t => by
    rw [torusTwist, map_add, b.equivFunL.symm_apply_apply, hl, map_add, ofReal_add, mul_add,
      neg_add, Complex.exp_add, torusTwist]
    ring
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  have h3 : cexp (-(I * η l)) * c = 1 := mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)
  rw [Complex.exp_neg] at h3
  exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).1 h3

end Periodic

omit [Fintype κ] in
/-- Two characters with the same factors differ by an integral one. -/
theorem exists_int_of_exp_eq {η' : Dual ℝ V} (hη : ∀ k, cexp (I * η (b k)) = ψ (b k))
    (hη' : ∀ k, cexp (I * η' (b k)) = ψ (b k)) :
    ∃ n : κ → ℤ, ∀ k, η' (b k) = η (b k) + n k * (2 * Real.pi) := by
  have h : ∀ k, ∃ n : ℤ, η' (b k) = η (b k) + n * (2 * Real.pi) := fun k => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hη' k).trans (hη k).symm)
    refine ⟨n, ?_⟩
    have h1 : I * (η' (b k) : ℂ) = I * ((η (b k) + n * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hn]
      push_cast
      ring
    exact ofReal_injective (mul_left_cancel₀ I_ne_zero h1)
  exact ⟨fun k => (h k).choose, fun k => (h k).choose_spec⟩

/-- The coefficients as those of one periodic function. -/
theorem torusCoeff_eq_coeff {η' : Dual ℝ V} {n : κ → ℤ}
    (h : ∀ k, η' (b k) = η (b k) + n k * (2 * Real.pi)) :
    torusCoeff b η' x = coeff (torusTwist b η x) n := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h1 : ∀ ζ : Dual ℝ V, ζ (b.equivFunL.symm t) = ∑ k, t k * ζ (b k) := fun ζ => by
    rw [show b.equivFunL.symm t = ∑ k, t k • b k from b.equivFun_symm_apply t, map_sum]
    simp
  simp only [torusTwist, character, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [h1, h1]
  simp only [h, mul_add, Finset.sum_add_distrib, ofReal_add, neg_add]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp
  ring

/-- **The inequality of Bessel.** -/
theorem sum_norm_torusCoeff_sq_le (hxc : Continuous x) {F : Finset (Dual ℝ V)}
    (hF : ∀ η ∈ F, ∀ k, cexp (I * η (b k)) = ψ (b k)) :
    ∑ η ∈ F, ‖torusCoeff b η x‖ ^ 2 ≤ ∫ t in unitCube κ, ‖x (b.equivFunL.symm t)‖ ^ 2 := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨η₀, h₀⟩
  · simpa using integral_nonneg fun _ => by positivity
  choose! n hn using fun η hη => exists_int_of_exp_eq (hF η₀ h₀) (hF η hη)
  have h1 := hasSum_sq_norm_coeff
    (memLp_two_of_continuous (continuous_torusTwist (b := b) (η := η₀) hxc))
  have h2 : Set.InjOn n F := fun η hη η' hη' e => b.ext fun k => by
    rw [hn η hη, hn η' hη', e]
  have h3 : ∀ t, ‖torusTwist b η₀ x t‖ = ‖x (b.equivFunL.symm t)‖ := fun t => by
    rw [torusTwist, norm_mul, ← mul_neg, ← ofReal_neg, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
  simp only [h3] at h1
  refine le_trans (le_of_eq ?_) (sum_le_hasSum (F.image n) (fun _ _ => by positivity) h1)
  rw [Finset.sum_image h2]
  exact Finset.sum_congr rfl fun η hη => by rw [torusCoeff_eq_coeff (hn η hη)]

/-- **The coefficients determine the function.** -/
theorem eq_zero_of_torusCoeff (hψ : ∀ k, ‖ψ (b k)‖ = 1)
    (hx : ∀ k a, x (a + b k) = ψ (b k) * x a) (hxc : Continuous x)
    (h0 : ∀ η, (∀ k, cexp (I * η (b k)) = ψ (b k)) → torusCoeff b η x = 0) : x = 0 := by
  set η₀ : Dual ℝ V := b.constr ℝ fun k => arg (ψ (b k)) with hη₀
  have h1 : ∀ k, cexp (I * η₀ (b k)) = ψ (b k) := fun k => by
    have h2 := norm_mul_exp_arg_mul_I (ψ (b k))
    rw [hψ, ofReal_one, one_mul] at h2
    rw [hη₀, b.constr_basis, mul_comm, h2]
  have h2 : coeff (torusTwist b η₀ x) = 0 := funext fun n => by
    set η : Dual ℝ V := b.constr ℝ fun k => η₀ (b k) + n k * (2 * Real.pi) with hη
    have h3 : ∀ k, η (b k) = η₀ (b k) + n k * (2 * Real.pi) := fun k => b.constr_basis _ _ _
    rw [← torusCoeff_eq_coeff h3]
    refine h0 η fun k => ?_
    rw [h3, ← h1 k]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n k, ?_⟩
    push_cast
    ring
  funext a
  have h3 := tsum_character_smul_coeff (isPeriodic_torusTwist h1 hx) (continuous_torusTwist hxc)
    (by simp [h2]) (b.equivFunL a)
  simp only [h2, Pi.zero_apply, smul_zero, tsum_zero, torusTwist,
    b.equivFunL.symm_apply_apply] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left (Complex.exp_ne_zero _)

/-- There are finitely many bounded characters with given factors. -/
theorem finite_setOf_exp_eq (b : Basis κ ℝ V) (ψ : V → ℂ) (M : ℝ) :
    {η : Dual ℝ V | ∀ k, cexp (I * η (b k)) = ψ (b k) ∧ |η (b k)| ≤ M}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty
    {η : Dual ℝ V | ∀ k, cexp (I * η (b k)) = ψ (b k) ∧ |η (b k)| ≤ M} with h | ⟨η₀, h₀⟩
  · exact h ▸ finite_empty
  choose! n hn using fun (η : Dual ℝ V)
    (hη : η ∈ {η : Dual ℝ V | ∀ k, cexp (I * η (b k)) = ψ (b k) ∧ |η (b k)| ≤ M}) =>
    exists_int_of_exp_eq (fun k => (h₀ k).1) fun k => (hη k).1
  refine Set.Finite.of_finite_image (f := n) ?_ fun η hη η' hη' e => b.ext fun k => by
    rw [hn η hη, hn η' hη', e]
  refine (Set.Finite.pi fun _ : κ => Set.finite_Icc (-⌈M⌉) ⌈M⌉).subset ?_
  rintro _ ⟨η, hη, rfl⟩ k -
  have h2 : (n η k : ℝ) * (2 * Real.pi) = η (b k) - η₀ (b k) := by rw [hn η hη]; ring
  have h3 := abs_sub (η (b k)) (η₀ (b k))
  rw [← h2, abs_mul, abs_of_pos Real.two_pi_pos] at h3
  have h1 : |(n η k : ℝ)| ≤ ⌈M⌉ := by
    nlinarith [Real.two_le_pi, abs_nonneg (n η k : ℝ), Int.le_ceil M, (hη k).2, (h₀ k).2]
  exact abs_le.1 (by exact_mod_cast h1)

/-- **Derivatives in a parameter** are taken under the coefficients. -/
theorem fderiv_torusCoeff {F : V → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ U)) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ (fun w => torusCoeff b η fun a => F a w) z ∧
      ∀ v, fderiv ℝ (fun w => torusCoeff b η fun a => F a w) z v =
        torusCoeff b η fun a => fderiv ℝ (F a) z v := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  set T := b.equivFunL.symm.toContinuousLinearMap with hT
  set ηL : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap η with hηL
  set f : ℂ × (κ → ℝ) → ℂ := fun p => torusTwist b η (fun a => F a p.1) p.2 with hf
  have hfc : ContDiffOn ℝ ∞ f (U ×ˢ univ) := by
    refine ContDiffOn.mul (ContDiff.contDiffOn ?_) (hF.comp
      (f := fun p : ℂ × (κ → ℝ) => (T p.2, p.1)) (by fun_prop) fun p hp => ⟨mem_univ _, hp.1⟩)
    exact (contDiff_const.mul ((ofRealCLM.comp (ηL.comp T)).contDiff.comp contDiff_snd)).neg.cexp
  have hK : IsCompact (Icc (0 : κ → ℝ) 1) := isCompact_Icc
  have hint : ∀ g : (κ → ℝ) → ℂ, ∫ t in unitCube κ, g t = ∫ t in Icc (0 : κ → ℝ) 1, (1 : ℝ) • g t :=
    fun g => by
      simp only [one_smul]
      exact setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc
  have h1 : (fun w => torusCoeff b η fun a => F a w) =
      fun w => ∫ t in Icc (0 : κ → ℝ) 1, (1 : ℝ) • f (w, t) := funext fun w => hint _
  rw [h1]
  refine ⟨(ParametricSetIntegral.hasFDerivAt_setIntegral hU uniqueDiffOn_univ hK (subset_univ _)
    continuousOn_const (hfc.of_le (by simp)) hz).differentiableAt, fun v => ?_⟩
  rw [ParametricSetIntegral.fderiv_setIntegral_apply hU uniqueDiffOn_univ hK (subset_univ _)
    continuousOn_const (hfc.of_le (by simp)) hz, torusCoeff, hint]
  refine integral_congr_ae (.of_forall fun t => congrArg _ ?_)
  have hUo : IsOpen (U ×ˢ (univ : Set (κ → ℝ))) := hU.prod isOpen_univ
  have h2 := (hfc.contDiffAt (hUo.mem_nhds (mk_mem_prod hz (mem_univ t)))).differentiableAt
    (by simp)
  have h3 : DifferentiableAt ℝ (F (T t)) z :=
    (((hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ (T t), hz⟩)).differentiableAt
      (by simp)).comp z (hasFDerivAt_prodMk_right (T t) z).differentiableAt)
  have h4 := (HasFDerivAt.comp (f := fun w => (w, t)) z h2.hasFDerivAt
    (hasFDerivAt_prodMk_left z t)).unique (h3.hasFDerivAt.const_mul (cexp (-(I * η (T t)))))
  rw [fderivWithin_of_isOpen hUo (mk_mem_prod hz (mem_univ t))]
  exact DFunLike.congr_fun h4 v

end FurtherTheory.Faithful
