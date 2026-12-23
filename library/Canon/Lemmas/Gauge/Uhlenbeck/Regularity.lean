/-
Regularity of gauge transformations to Coulomb gauge on the four-torus.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Linearised

/-!
# Regularity of a gauge transformation to Coulomb gauge

Let `u` and `v` be inverse to each other, of finite mass of weight one, and let `c` be the
transform `v (du + b u)` of a form `b` all of whose masses are finite.  If `c` is divergence
free, then all masses of `u`, `v` and `c` are finite: if they are finite of weight `s + 1`,
`s + 1` and `s`, then the differential of `c` has finite mass of weight `s`, so that `c`, being
divergence free, gains one derivative, and so do `u` and `v` by their equations.

## Main results

* `Gauge.Uhlenbeck.Wiener.mass_ne_top_of_coulomb`: all masses are finite.
-/

open scoped ENNReal NNReal Real

noncomputable section

namespace Gauge.Uhlenbeck.Wiener

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- The symbol of a derivative is additive. -/
theorem derivSymbol_add_sub (i : Fin 4) (a n : Fin 4 → ℤ) :
    derivSymbol i a + derivSymbol i (n - a) = derivSymbol i n := by
  simp only [derivSymbol, Pi.sub_apply, Int.cast_sub]
  ring

/-- The terms of the convolution of two absolutely summable families are summable. -/
theorem summable_conv_terms {f g : (Fin 4 → ℤ) → 𝔹} (hf : mass 0 f ≠ ⊤) (hg : mass 0 g ≠ ⊤)
    (n : Fin 4 → ℤ) : Summable fun a => f a * g (n - a) := by
  have hsf := summable_norm_of_mass_ne_top le_rfl hf
  have hsg := summable_norm_of_mass_ne_top le_rfl hg
  refine Summable.of_norm_bounded (g := fun a => ‖f a‖ * ∑' b, ‖g b‖) (hsf.mul_right _) fun a => ?_
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (hsg.le_tsum (n - a) fun b _ => norm_nonneg _) (norm_nonneg _))

/-- A mass of lower weight is at most a mass of higher weight. -/
theorem mass_mono {z z' : ℤ} (h : z ≤ z') (f : (Fin 4 → ℤ) → 𝔹) : mass z f ≤ mass z' f :=
  ENNReal.tsum_le_tsum fun n => mul_le_mul'
    (ENNReal.coe_le_coe.2 (zpow_le_zpow_right₀ (one_le_wt n) h)) le_rfl

/-- The weight is at most one plus a multiple of the symbols of the derivatives. -/
theorem wt_le_one_add_sum (n : Fin 4 → ℤ) : wt n ≤ 1 + ∑ i, ‖derivSymbol i n‖₊ := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖n j‖₊) Finset.univ_nonempty
  rw [wt]
  gcongr
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ j))
  refine le_trans (pi_nnnorm_le_iff.2 fun k => hj k (Finset.mem_univ k)) ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
  simp only [derivSymbol, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast,
    Int.norm_eq_abs]
  nlinarith [Real.pi_gt_three, abs_nonneg (n j : ℝ)]

/-- A mass of weight `z + 1` is bounded by those of weight `z` of the family and of its
derivatives. -/
theorem mass_succ_le (z : ℤ) (f : (Fin 4 → ℤ) → 𝔹) :
    mass (z + 1) f ≤ mass z f + ∑ i, mass z fun n => derivSymbol i n • f n := by
  simp only [mass]
  rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have h : ((wt n ^ (z + 1) : ℝ≥0) : ℝ≥0∞) ≤
      (↑(wt n ^ z) : ℝ≥0∞) * (1 + ∑ i, (‖derivSymbol i n‖₊ : ℝ≥0∞)) := by
    rw [zpow_add₀ (wt_ne_zero n), zpow_one, ENNReal.coe_mul]
    refine mul_le_mul' le_rfl ?_
    exact_mod_cast wt_le_one_add_sum n
  refine (mul_le_mul' h le_rfl).trans_eq ?_
  rw [mul_add, mul_one, add_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [enorm_smul, enorm_eq_nnnorm (derivSymbol i n)]
  ring

/-- The derivative of a family of finite mass of weight `z + 1` has finite mass of weight `z`. -/
theorem mass_derivSymbol_smul_ne_top {z : ℤ} {f : (Fin 4 → ℤ) → 𝔹} (hf : mass (z + 1) f ≠ ⊤)
    (i : Fin 4) : mass z (fun n => derivSymbol i n • f n) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) <|
    mass_smul_le (C := 2 * NNReal.pi) (fun n => by
      rw [zpow_add₀ (wt_ne_zero n), zpow_one]
      calc wt n ^ z * ‖derivSymbol i n‖₊ ≤ wt n ^ z * (2 * NNReal.pi * wt n) :=
            mul_le_mul' le_rfl (nnnorm_derivSymbol_le i n)
        _ = _ := by ring) f

/-- A convolution of families of finite mass of weight `s` has finite mass of weight `s`. -/
theorem mass_conv_ne_top {s : ℕ} {f g : (Fin 4 → ℤ) → 𝔹} (hf : mass s f ≠ ⊤) (hg : mass s g ≠ ⊤) :
    mass s (conv f g) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hf hg) (mass_conv_le (wt_pow_add_le s) f g)

/-- The sum of two families of finite mass has finite mass. -/
theorem mass_add_ne_top {z : ℤ} {f g : (Fin 4 → ℤ) → 𝔹} (hf : mass z f ≠ ⊤) (hg : mass z g ≠ ⊤) :
    mass z (f + g) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (mass_add_le z f g)

/-- The difference of two families of finite mass has finite mass. -/
theorem mass_sub_ne_top {z : ℤ} {f g : (Fin 4 → ℤ) → 𝔹} (hf : mass z f ≠ ⊤) (hg : mass z g ≠ ⊤) :
    mass z (f - g) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (mass_sub_le z f g)

/-- A family gains one weight if all its derivatives have finite mass. -/
theorem mass_succ_ne_top {z : ℤ} {f : (Fin 4 → ℤ) → 𝔹} (hf : mass z f ≠ ⊤)
    (h : ∀ i, mass z (fun n => derivSymbol i n • f n) ≠ ⊤) : mass (z + 1) f ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, ENNReal.sum_ne_top.2 fun i _ => h i⟩)
    (mass_succ_le z f)

/-- The differential of `v (du + p)` involves no second derivative of `u`. -/
theorem curl_conv_eq {v u : (Fin 4 → ℤ) → 𝔹} {p : Fin 4 → (Fin 4 → ℤ) → 𝔹} (hv : mass 1 v ≠ ⊤)
    (hu : mass 1 u ≠ ⊤) (hp : ∀ j, mass 1 (p j) ≠ ⊤) (i j : Fin 4) :
    (fun n => derivSymbol i n • conv v ((fun m => derivSymbol j m • u m) + p j) n -
      derivSymbol j n • conv v ((fun m => derivSymbol i m • u m) + p i) n) =
    (conv (fun a => derivSymbol i a • v a) ((fun m => derivSymbol j m • u m) + p j) -
      conv (fun a => derivSymbol j a • v a) ((fun m => derivSymbol i m • u m) + p i)) +
    (conv v (fun m => derivSymbol i m • p j m) - conv v fun m => derivSymbol j m • p i m) := by
  have hv0 : mass 0 v ≠ ⊤ := ne_top_of_le_ne_top hv (mass_mono zero_le_one v)
  have hw : ∀ k, mass 0 ((fun m => derivSymbol k m • u m) + p k) ≠ ⊤ := fun k =>
    mass_add_ne_top (mass_derivSymbol_smul_ne_top (z := 0) hu k)
      (ne_top_of_le_ne_top (hp k) (mass_mono zero_le_one _))
  have hdv : ∀ k, mass 0 (fun a => derivSymbol k a • v a) ≠ ⊤ :=
    mass_derivSymbol_smul_ne_top (z := 0) hv
  have hdp : ∀ k l, mass 0 (fun m => derivSymbol k m • p l m) ≠ ⊤ := fun k l =>
    mass_derivSymbol_smul_ne_top (z := 0) (hp l) k
  funext n
  have s1 := summable_conv_terms (hdv i) (hw j) n
  have s2 := summable_conv_terms (hdv j) (hw i) n
  have s3 := summable_conv_terms hv0 (hdp i j) n
  have s4 := summable_conv_terms hv0 (hdp j i) n
  have t1 := summable_conv_terms hv0 (hw j) n
  have t2 := summable_conv_terms hv0 (hw i) n
  simp only [Pi.add_apply, Pi.sub_apply, conv] at s1 s2 s3 s4 t1 t2 ⊢
  rw [← t1.tsum_const_smul, ← t2.tsum_const_smul,
    ← (t1.const_smul _).tsum_sub (t2.const_smul _), ← s1.tsum_sub s2, ← s3.tsum_sub s4,
    ← (s1.sub s2).tsum_add (s3.sub s4)]
  refine tsum_congr fun a => ?_
  rw [← derivSymbol_add_sub i a n, ← derivSymbol_add_sub j a n]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, smul_add]
  module

/-- A divergence free family gains one weight over its differential. -/
theorem mass_succ_ne_top_of_div_eq_zero {z : ℤ} {c : Fin 4 → (Fin 4 → ℤ) → 𝔹}
    (hc : ∀ i, mass z (c i) ≠ ⊤) (hdiv : ∀ n, ∑ i, derivSymbol i n • c i n = 0)
    (hD : ∀ i j, mass z (fun n => derivSymbol i n • c j n - derivSymbol j n • c i n) ≠ ⊤)
    (i : Fin 4) : mass (z + 1) (c i) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hc i, ENNReal.sum_ne_top.2 fun j _ => hD j i⟩)
    (b := mass z (c i) +
      ∑ j, mass z fun n => derivSymbol j n • c i n - derivSymbol i n • c j n) ?_
  simp only [mass]
  rw [← Summable.tsum_finsetSum fun j _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  set D : Fin 4 → 𝔹 := fun j => derivSymbol j n • c i n - derivSymbol i n • c j n with hDdef
  have hid : (∑ j, derivSymbol j n * derivSymbol j n) • c i n = ∑ j, derivSymbol j n • D j := by
    simp only [hDdef, smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.sum_smul]
    have h0 : ∑ j, (derivSymbol j n * derivSymbol i n) • c j n = 0 := by
      simp only [mul_comm _ (derivSymbol i n), mul_smul, ← Finset.smul_sum, hdiv, smul_zero]
    rw [h0, sub_zero]
  have hsq : (∑ j, derivSymbol j n * derivSymbol j n) =
      ((-(2 * π) ^ 2 * ∑ j, (n j : ℝ) ^ 2 : ℝ) : ℂ) := by
    simp only [derivSymbol]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring_nf
    simp [Complex.I_sq]
  have hbound : (2 * π) ^ 2 * ‖n‖ ^ 2 * ‖c i n‖ ≤ 2 * π * ‖n‖ * ∑ j, ‖D j‖ := by
    calc (2 * π) ^ 2 * ‖n‖ ^ 2 * ‖c i n‖
        ≤ (2 * π) ^ 2 * (∑ j, (n j : ℝ) ^ 2) * ‖c i n‖ := by
          gcongr; exact sq_norm_le_sum_sq n
      _ = ‖∑ j, derivSymbol j n • D j‖ := by
          rw [← hid, hsq, norm_smul, Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg,
            abs_of_nonneg (by positivity)]
      _ ≤ ∑ j, 2 * π * ‖n‖ * ‖D j‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => by
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          simp only [derivSymbol, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
          gcongr
          simpa [Int.norm_eq_abs] using norm_le_pi_norm n j
      _ = _ := by rw [Finset.mul_sum]
  have hle : ‖n‖ * ‖c i n‖ ≤ ∑ j, ‖D j‖ := by
    rcases (norm_nonneg n).eq_or_lt with h | h
    · rw [← h, zero_mul]; positivity
    · have hπ : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      have h2 : 2 * π * ‖n‖ * ‖c i n‖ ≤ ∑ j, ‖D j‖ :=
        le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 * π * ‖n‖)
      refine le_trans ?_ h2
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h.le hπ) (norm_nonneg _)
  have hle' : (wt n : ℝ≥0∞) * ‖c i n‖ₑ ≤ ‖c i n‖ₑ + ∑ j, ‖D j‖ₑ := by
    simp only [enorm_eq_nnnorm, wt, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul,
      ← ENNReal.coe_mul, ← ENNReal.ofNNReal_finsetSum]
    gcongr
    rw [← NNReal.coe_le_coe]
    simpa using hle
  calc (↑(wt n ^ (z + 1)) : ℝ≥0∞) * ‖c i n‖ₑ = ↑(wt n ^ z) * (↑(wt n) * ‖c i n‖ₑ) := by
        rw [zpow_add₀ (wt_ne_zero n), zpow_one, ENNReal.coe_mul, mul_assoc]
    _ ≤ ↑(wt n ^ z) * (‖c i n‖ₑ + ∑ j, ‖D j‖ₑ) := mul_le_mul' le_rfl hle'
    _ = _ := by rw [mul_add, Finset.mul_sum]

/-- **Regularity of a gauge transformation to Coulomb gauge.**  If `u` and `v` are inverse to
each other, `c` is the transform of `b` by `u`, divergence free, and all masses of `b` are finite,
then all masses of `u`, `v` and `c` are finite. -/
theorem mass_ne_top_of_coulomb {u v : Wiener 𝔹 1} {c b : Fin 4 → Wiener 𝔹 0}
    (hb : ∀ i (s : ℕ), mass s (coef (b i)) ≠ ⊤)
    (hu : ∀ i, deriv i u = incl u * c i - b i * incl u)
    (hv : ∀ i, deriv i v = incl v * b i - c i * incl v) (hvu : v * u = 1)
    (hdiv : ∀ n, ∑ i, derivSymbol i n • coef (c i) n = 0) (s : ℕ) :
    mass s (coef u) ≠ ⊤ ∧ mass s (coef v) ≠ ⊤ ∧ ∀ i, mass s (coef (c i)) ≠ ⊤ := by
  have hu' : ∀ i, (fun n => derivSymbol i n • coef u n) =
      conv (coef u) (coef (c i)) - conv (coef (b i)) (coef u) := fun i => by
    rw [← coef_deriv, hu, coef_sub, coef_mul, coef_mul, coef_incl]
  have hv' : ∀ i, (fun n => derivSymbol i n • coef v n) =
      conv (coef v) (coef (b i)) - conv (coef (c i)) (coef v) := fun i => by
    rw [← coef_deriv, hv, coef_sub, coef_mul, coef_mul, coef_incl]
  have hc' : ∀ j, coef (c j) =
      conv (coef v) ((fun n => derivSymbol j n • coef u n) + conv (coef (b j)) (coef u)) := by
    intro j
    have h1 : c j = incl v * (deriv j u + b j * incl u) := by
      rw [hu j, sub_add_cancel, ← mul_assoc, ← incl_mul, hvu, incl_one, one_mul]
    rw [h1, coef_mul, coef_incl, coef_add, coef_deriv, coef_mul, coef_incl]
  suffices H : ∀ k : ℕ, mass ((k : ℤ) + 1) (coef u) ≠ ⊤ ∧ mass ((k : ℤ) + 1) (coef v) ≠ ⊤ ∧
      ∀ i, mass (k : ℤ) (coef (c i)) ≠ ⊤ from
    ⟨ne_top_of_le_ne_top (H s).1 (mass_mono (by omega) _),
      ne_top_of_le_ne_top (H s).2.1 (mass_mono (by omega) _), (H s).2.2⟩
  intro k
  induction k with
  | zero =>
    exact ⟨by simpa using mass_coef_ne_top u, by simpa using mass_coef_ne_top v,
      fun i => mass_coef_ne_top (c i)⟩
  | succ k ih =>
    obtain ⟨iu, iv, ic⟩ := ih
    have hb1 : ∀ i, mass ((k : ℤ) + 1) (coef (b i)) ≠ ⊤ := fun i => by
      simpa using hb i (k + 1)
    have hp : ∀ j, mass ((k : ℤ) + 1) (conv (coef (b j)) (coef u)) ≠ ⊤ := fun j => by
      have := mass_conv_ne_top (s := k + 1) (by simpa using hb1 j) (by simpa using iu)
      simpa using this
    have hk : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
    have iv0 : mass k (coef v) ≠ ⊤ := ne_top_of_le_ne_top iv (mass_mono (by omega) _)
    have hw : ∀ j, mass k ((fun n => derivSymbol j n • coef u n) +
        conv (coef (b j)) (coef u)) ≠ ⊤ := fun j =>
      mass_add_ne_top (mass_derivSymbol_smul_ne_top iu j)
        (ne_top_of_le_ne_top (hp j) (mass_mono (by omega) _))
    -- the divergence free form gains one weight
    have hD : ∀ i j, mass k (fun n => derivSymbol i n • coef (c j) n -
        derivSymbol j n • coef (c i) n) ≠ ⊤ := by
      intro i j
      rw [hc' i, hc' j, curl_conv_eq (ne_top_of_le_ne_top iv (mass_mono hk _))
        (ne_top_of_le_ne_top iu (mass_mono hk _))
        (fun l => ne_top_of_le_ne_top (hp l) (mass_mono hk _)) i j]
      exact mass_add_ne_top
        (mass_sub_ne_top (mass_conv_ne_top (mass_derivSymbol_smul_ne_top iv i) (hw j))
          (mass_conv_ne_top (mass_derivSymbol_smul_ne_top iv j) (hw i)))
        (mass_sub_ne_top (mass_conv_ne_top iv0 (mass_derivSymbol_smul_ne_top (hp j) i))
          (mass_conv_ne_top iv0 (mass_derivSymbol_smul_ne_top (hp i) j)))
    have hc1 : ∀ i, mass ((k : ℤ) + 1) (coef (c i)) ≠ ⊤ :=
      mass_succ_ne_top_of_div_eq_zero ic hdiv hD
    -- and so do the transformation and its inverse
    have hconv : ∀ f g : (Fin 4 → ℤ) → 𝔹, mass ((k : ℤ) + 1) f ≠ ⊤ →
        mass ((k : ℤ) + 1) g ≠ ⊤ → mass ((k : ℤ) + 1) (conv f g) ≠ ⊤ := fun f g hf hg => by
      have := mass_conv_ne_top (s := k + 1) (f := f) (g := g) (by simpa using hf)
        (by simpa using hg)
      simpa using this
    push_cast
    refine ⟨mass_succ_ne_top iu fun i => ?_, mass_succ_ne_top iv fun i => ?_, hc1⟩
    · rw [hu' i]
      exact mass_sub_ne_top (hconv _ _ iu (hc1 i)) (hconv _ _ (hb1 i) iu)
    · rw [hv' i]
      exact mass_sub_ne_top (hconv _ _ iv (hb1 i)) (hconv _ _ (hc1 i) iv)

end Gauge.Uhlenbeck.Wiener
