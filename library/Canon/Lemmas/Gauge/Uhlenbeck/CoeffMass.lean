/-
Weighted sums of families indexed by `ℤ⁴` with values in a normed algebra, and their convolutions.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.FourierSeries
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Weighted masses of families over `ℤ⁴`

For a family `c` over `ℤ⁴` with values in a normed algebra and the weight `wt n = 1 + ‖n‖`, the
mass `Gauge.Uhlenbeck.mass z c` is the weighted sum `∑ (wt n) ^ z ‖c n‖` and
`Gauge.Uhlenbeck.sqMass k c` is the weighted sum of squares `∑ ((wt n) ^ k ‖c n‖) ^ 2`.

## Main results

* `Gauge.Uhlenbeck.mass_conv_le`: the weighted mass of a convolution.
* `Gauge.Uhlenbeck.sqMass_conv_le`, `Gauge.Uhlenbeck.sqMass_conv_le'`: Young's inequality for a
  summable and a square summable factor.
* `Gauge.Uhlenbeck.sq_mass_le_mul_sqMass`: the Cauchy-Schwarz bound of a mass by a sum of
  squares with a larger weight.
* `Gauge.Uhlenbeck.mass_smul_le`, `Gauge.Uhlenbeck.sqMass_smul_le`: multipliers of negative
  order gain weight.
-/

open scoped ENNReal NNReal

noncomputable section

namespace Gauge.Uhlenbeck

variable {ι : Type*} {R : Type*} [NormedRing R]

/-- Twice a product of two extended nonnegative numbers is at most the sum of the squares. -/
theorem two_mul_le_sq_add_sq (x y : ℝ≥0∞) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h <;> obtain ⟨d, rfl⟩ := exists_add_of_le h <;>
  · ring_nf
    exact le_self_add

/-- The Cauchy-Schwarz inequality for sums of extended nonnegative numbers. -/
theorem sq_tsum_mul_le (f g : ι → ℝ≥0∞) :
    (∑' a, f a * g a) ^ 2 ≤ (∑' a, f a ^ 2) * ∑' a, g a ^ 2 := by
  have h2 : 2 * (∑' a, f a * g a) ^ 2 ≤ 2 * ((∑' a, f a ^ 2) * ∑' a, g a ^ 2) := by
    calc 2 * (∑' a, f a * g a) ^ 2 = ∑' a, ∑' b, 2 * (f a * g b * (f b * g a)) := by
          rw [sq, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun a => ?_
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun b => by ring
      _ ≤ ∑' a, ∑' b, ((f a * g b) ^ 2 + (f b * g a) ^ 2) :=
          ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => two_mul_le_sq_add_sq _ _
      _ = 2 * ((∑' a, f a ^ 2) * ∑' a, g a ^ 2) := by
          simp only [ENNReal.tsum_add, two_mul, mul_pow]
          congr 1
          · rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun a => ENNReal.tsum_mul_left
          · rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun a => ENNReal.tsum_mul_right
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- The square of a weighted sum is at most the total weight times the weighted sum of squares. -/
theorem sq_tsum_mul_le_mul_tsum (f g : ι → ℝ≥0∞) :
    (∑' a, f a * g a) ^ 2 ≤ (∑' a, f a) * ∑' a, f a * g a ^ 2 := by
  have h2 : 2 * (∑' a, f a * g a) ^ 2 ≤ 2 * ((∑' a, f a) * ∑' a, f a * g a ^ 2) := by
    calc 2 * (∑' a, f a * g a) ^ 2 = ∑' a, ∑' b, f a * f b * (2 * (g a * g b)) := by
          rw [sq, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun a => ?_
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun b => by ring
      _ ≤ ∑' a, ∑' b, f a * f b * (g a ^ 2 + g b ^ 2) :=
          ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b =>
            mul_le_mul' le_rfl (two_mul_le_sq_add_sq _ _)
      _ = 2 * ((∑' a, f a) * ∑' a, f a * g a ^ 2) := by
          simp only [mul_add, ENNReal.tsum_add, two_mul]
          congr 1
          · rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun a => ?_
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun b => by ring
          · rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun a => ?_
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun b => by ring
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- The weight `1 + ‖n‖` on `ℤ⁴`. -/
def wt (n : Fin 4 → ℤ) : ℝ≥0 :=
  1 + ‖n‖₊

/-- The weight is at least one. -/
theorem one_le_wt (n : Fin 4 → ℤ) : 1 ≤ wt n :=
  le_self_add

/-- The weight is not zero. -/
theorem wt_ne_zero (n : Fin 4 → ℤ) : wt n ≠ 0 :=
  (zero_lt_one.trans_le (one_le_wt n)).ne'

/-- The weight is submultiplicative. -/
theorem wt_add_le (a b : Fin 4 → ℤ) : wt (a + b) ≤ wt a * wt b := by
  refine le_trans (b := wt a + ‖b‖₊) ?_ ?_
  · rw [wt, wt, add_assoc]
    gcongr
    exact nnnorm_add_le a b
  · rw [wt, wt, mul_add, mul_one]
    exact add_le_add le_rfl (le_mul_of_one_le_left zero_le le_self_add)

/-- A natural power of the weight is submultiplicative. -/
theorem wt_pow_add_le (s : ℕ) (a b : Fin 4 → ℤ) :
    wt (a + b) ^ (s : ℤ) ≤ wt a ^ (s : ℤ) * wt b ^ (s : ℤ) := by
  simp only [zpow_natCast, ← mul_pow]
  gcongr
  exact wt_add_le a b

/-- The inverse of the weight grows at most like the weight under translations. -/
theorem wt_inv_add_le (a b : Fin 4 → ℤ) :
    wt (a + b) ^ (-1 : ℤ) ≤ wt a ^ (1 : ℤ) * wt b ^ (-1 : ℤ) := by
  rw [zpow_neg_one, zpow_neg_one, zpow_one, ← div_eq_mul_inv,
    inv_le_iff_one_le_mul₀ (pos_iff_ne_zero.2 (wt_ne_zero _)), div_mul_eq_mul_div,
    one_le_div (pos_iff_ne_zero.2 (wt_ne_zero _))]
  refine le_trans (le_of_eq ?_) ((wt_add_le (-a) (a + b)).trans_eq ?_)
  · rw [neg_add_cancel_left]
  · rw [show wt (-a) = wt a by simp [wt]]

/-- The weighted mass `∑ (wt n) ^ z ‖c n‖`. -/
def mass (z : ℤ) (c : (Fin 4 → ℤ) → R) : ℝ≥0∞ :=
  ∑' n, (↑(wt n ^ z) : ℝ≥0∞) * ‖c n‖ₑ

/-- The weighted sum of squares `∑ ((wt n) ^ k ‖c n‖) ^ 2`. -/
def sqMass (k : ℕ) (c : (Fin 4 → ℤ) → R) : ℝ≥0∞ :=
  ∑' n, ((↑(wt n ^ k) : ℝ≥0∞) * ‖c n‖ₑ) ^ 2

/-- The convolution of two families. -/
def conv (f g : (Fin 4 → ℤ) → R) (n : Fin 4 → ℤ) : R :=
  ∑' a, f a * g (n - a)

/-- The norm of a product is at most the product of the norms. -/
theorem enorm_mul_le_mul (x y : R) : ‖x * y‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  simpa only [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using nnnorm_mul_le x y

/-- The norm of a convolution is at most the convolution of the norms. -/
theorem enorm_conv_le (f g : (Fin 4 → ℤ) → R) (n : Fin 4 → ℤ) :
    ‖conv f g n‖ₑ ≤ ∑' a, ‖f a‖ₑ * ‖g (n - a)‖ₑ :=
  enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun _ => enorm_mul_le_mul _ _)

/-- The weighted mass of a convolution is at most the product of the masses, for weights which
are compatible with addition. -/
theorem mass_conv_le {z p q : ℤ} (h : ∀ a b, wt (a + b) ^ z ≤ wt a ^ p * wt b ^ q)
    (f g : (Fin 4 → ℤ) → R) : mass z (conv f g) ≤ mass p f * mass q g := by
  calc mass z (conv f g)
      ≤ ∑' n, ∑' a, (↑(wt a ^ p) * ‖f a‖ₑ) * (↑(wt (n - a) ^ q) * ‖g (n - a)‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (mul_le_mul' le_rfl (enorm_conv_le f g n)).trans ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        have := h a (n - a)
        rw [add_sub_cancel, ← ENNReal.coe_le_coe, ENNReal.coe_mul] at this
        refine (mul_le_mul' this le_rfl).trans_eq ?_
        ring
    _ = mass p f * mass q g := by
        rw [ENNReal.tsum_comm, mass, mass, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun a => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.subRight a).tsum_eq fun b => ↑(wt b ^ q) * ‖g b‖ₑ

/-- Young's inequality: a square summable family convolved with a summable one. -/
theorem sqMass_conv_le (k : ℕ) (f g : (Fin 4 → ℤ) → R) :
    sqMass k (conv f g) ≤ mass k f ^ 2 * sqMass k g := by
  set F : (Fin 4 → ℤ) → ℝ≥0∞ := fun a => ↑(wt a ^ (k : ℤ)) * ‖f a‖ₑ with hF
  set G : (Fin 4 → ℤ) → ℝ≥0∞ := fun b => (↑(wt b ^ k) : ℝ≥0∞) * ‖g b‖ₑ with hG
  calc sqMass k (conv f g) ≤ ∑' n, (∑' a, F a * G (n - a)) ^ 2 := by
        refine ENNReal.tsum_le_tsum fun n => pow_le_pow_left' ?_ 2
        refine (mul_le_mul' le_rfl (enorm_conv_le f g n)).trans ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        have := wt_pow_add_le k a (n - a)
        rw [add_sub_cancel, ← ENNReal.coe_le_coe, ENNReal.coe_mul] at this
        simp only [zpow_natCast] at this
        refine (mul_le_mul' this le_rfl).trans_eq ?_
        simp only [hF, hG, zpow_natCast]
        ring
    _ ≤ ∑' n, (∑' a, F a) * ∑' a, F a * G (n - a) ^ 2 :=
        ENNReal.tsum_le_tsum fun n => sq_tsum_mul_le_mul_tsum _ _
    _ = mass k f ^ 2 * sqMass k g := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left]
        have hshift : ∀ a, (∑' n, G (n - a) ^ 2) = sqMass k g := fun a =>
          (Equiv.subRight a).tsum_eq fun b => G b ^ 2
        simp only [hshift, ENNReal.tsum_mul_right]
        rw [sq, mul_assoc]
        rfl

/-- The convolution with the factors in the other order, as a sum over the first index. -/
theorem conv_eq_tsum_sub (f g : (Fin 4 → ℤ) → R) (n : Fin 4 → ℤ) :
    conv f g n = ∑' a, f (n - a) * g a := by
  rw [conv, ← (Equiv.subLeft n).tsum_eq fun a => f a * g (n - a)]
  simp

/-- Young's inequality with the summable factor on the right. -/
theorem sqMass_conv_le' (k : ℕ) (f g : (Fin 4 → ℤ) → R) :
    sqMass k (conv f g) ≤ sqMass k f * mass k g ^ 2 := by
  set F : (Fin 4 → ℤ) → ℝ≥0∞ := fun a => ↑(wt a ^ (k : ℤ)) * ‖g a‖ₑ with hF
  set G : (Fin 4 → ℤ) → ℝ≥0∞ := fun b => (↑(wt b ^ k) : ℝ≥0∞) * ‖f b‖ₑ with hG
  calc sqMass k (conv f g) ≤ ∑' n, (∑' a, F a * G (n - a)) ^ 2 := by
        refine ENNReal.tsum_le_tsum fun n => pow_le_pow_left' ?_ 2
        rw [conv_eq_tsum_sub]
        refine (mul_le_mul' le_rfl (enorm_tsum_le_tsum_enorm.trans
          (ENNReal.tsum_le_tsum fun a => enorm_mul_le_mul _ _))).trans ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        have := wt_pow_add_le k a (n - a)
        rw [add_sub_cancel, ← ENNReal.coe_le_coe, ENNReal.coe_mul] at this
        simp only [zpow_natCast] at this
        refine (mul_le_mul' this le_rfl).trans_eq ?_
        simp only [hF, hG, zpow_natCast]
        ring
    _ ≤ ∑' n, (∑' a, F a) * ∑' a, F a * G (n - a) ^ 2 :=
        ENNReal.tsum_le_tsum fun n => sq_tsum_mul_le_mul_tsum _ _
    _ = sqMass k f * mass k g ^ 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left]
        have hshift : ∀ a, (∑' n, G (n - a) ^ 2) = sqMass k f := fun a =>
          (Equiv.subRight a).tsum_eq fun b => G b ^ 2
        simp only [hshift, ENNReal.tsum_mul_right]
        rw [sq, mul_comm, ← mul_assoc]
        simp only [mass, hF]
        ring

/-- The Cauchy-Schwarz bound of a mass by a sum of squares with a larger weight. -/
theorem sq_mass_le_mul_sqMass (z : ℤ) (k : ℕ) (c : (Fin 4 → ℤ) → R) :
    mass z c ^ 2 ≤
      (∑' n, (↑(wt n ^ (2 * (z - k))) : ℝ≥0∞)) * sqMass k c := by
  have h : ∀ n : Fin 4 → ℤ, (↑(wt n ^ (z - k)) : ℝ≥0∞) * (↑(wt n ^ k) * ‖c n‖ₑ) =
      ↑(wt n ^ z) * ‖c n‖ₑ := fun n => by
    rw [← mul_assoc, ← ENNReal.coe_mul, ← zpow_natCast (wt n) k, ← zpow_add₀ (wt_ne_zero n),
      sub_add_cancel]
  have := sq_tsum_mul_le (fun n : Fin 4 → ℤ => (↑(wt n ^ (z - k)) : ℝ≥0∞))
    fun n => ↑(wt n ^ k) * ‖c n‖ₑ
  simp only [h] at this
  refine this.trans_eq ?_
  congr 1
  refine tsum_congr fun n => ?_
  rw [← ENNReal.coe_pow, mul_comm (2 : ℤ) (z - k), zpow_mul]
  rfl

/-- The weights to a power below `-4` are summable over `ℤ⁴`. -/
theorem tsum_wt_zpow_ne_top {e : ℤ} (he : e < -4) :
    (∑' n : Fin 4 → ℤ, (↑(wt n ^ e) : ℝ≥0∞)) ≠ ∞ := by
  set L : Submodule ℤ (Fin 4 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))) with hL
  have hrank : Module.finrank ℤ L = 4 := by
    rw [ZLattice.rank ℝ L]
    simp
  have hmem : ∀ m : Fin 4 → ℤ, (fun j => (m j : ℝ)) ∈ L := fun m => by
    rw [hL, (Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ]
    exact fun i => ⟨m i, by simp⟩
  have hinj : Function.Injective fun m : Fin 4 → ℤ => (⟨fun j => (m j : ℝ), hmem m⟩ : L) :=
    fun m m' h => funext fun j => Int.cast_injective (congrFun (congrArg Subtype.val h) j)
  have hnorm : ∀ m : Fin 4 → ℤ, ‖(⟨fun j => (m j : ℝ), hmem m⟩ : L)‖ = ‖m‖ := fun m => by
    show ‖fun j => (m j : ℝ)‖ = ‖m‖
    simp only [Pi.norm_def]
    rfl
  have h1 : Summable fun m : Fin 4 → ℤ =>
      ‖(⟨fun j => (m j : ℝ), hmem m⟩ : L)‖ ^ e + if m = 0 then (1 : ℝ) else 0 :=
    ((ZLattice.summable_norm_zpow L e (by rw [hrank]; exact_mod_cast he)).comp_injective hinj).add
      (hasSum_ite_eq (0 : Fin 4 → ℤ) (1 : ℝ)).summable
  refine ENNReal.tsum_coe_ne_top_iff_summable.2 ?_
  rw [← NNReal.summable_coe]
  refine Summable.of_nonneg_of_le (fun n => NNReal.coe_nonneg _) (fun n => ?_) h1
  have h : ((wt n : ℝ≥0) : ℝ) = 1 + ‖n‖ := by simp [wt]
  rw [NNReal.coe_zpow, h, hnorm]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [norm_zero, zero_zpow _ (by omega), add_zero, one_zpow, if_pos rfl, zero_add]
  · rw [if_neg hn, add_zero, ← neg_neg e, zpow_neg, zpow_neg (‖n‖)]
    exact inv_anti₀ (zpow_pos (norm_pos_iff.2 hn) _)
      (zpow_le_zpow_left₀ (by omega) (norm_nonneg n) (by linarith))

/-- A sum of squares is at most the square of the mass. -/
theorem sqMass_le_sq_mass (k : ℕ) (c : (Fin 4 → ℤ) → R) : sqMass k c ≤ mass k c ^ 2 := by
  rw [sq, mass, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [sq, zpow_natCast]
  refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) (ENNReal.le_tsum n))
  rw [zpow_natCast]

/-- The mass of a sum is at most the sum of the masses. -/
theorem mass_add_le (z : ℤ) (f g : (Fin 4 → ℤ) → R) : mass z (f + g) ≤ mass z f + mass z g := by
  rw [mass, mass, mass, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← mul_add]
  exact mul_le_mul' le_rfl (enorm_add_le _ _)

/-- The sum of squares of a sum is at most twice the sum of the sums of squares. -/
theorem sqMass_add_le (k : ℕ) (f g : (Fin 4 → ℤ) → R) :
    sqMass k (f + g) ≤ 2 * (sqMass k f + sqMass k g) := by
  rw [sqMass, sqMass, sqMass, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  refine (pow_le_pow_left' (mul_le_mul' le_rfl (enorm_add_le _ _)) 2).trans ?_
  rw [mul_add, add_sq, mul_add, two_mul ((_ : ℝ≥0∞) ^ 2), two_mul ((_ : ℝ≥0∞) ^ 2), mul_assoc 2,
    add_add_add_comm]
  calc _ = (↑(wt n ^ k) * ‖f n‖ₑ) ^ 2 + (↑(wt n ^ k) * ‖g n‖ₑ) ^ 2 +
        2 * (↑(wt n ^ k) * ‖f n‖ₑ * (↑(wt n ^ k) * ‖g n‖ₑ)) := by ring
    _ ≤ (↑(wt n ^ k) * ‖f n‖ₑ) ^ 2 + (↑(wt n ^ k) * ‖g n‖ₑ) ^ 2 +
        ((↑(wt n ^ k) * ‖f n‖ₑ) ^ 2 + (↑(wt n ^ k) * ‖g n‖ₑ) ^ 2) := by
        gcongr
        exact two_mul_le_sq_add_sq _ _
    _ = _ := by ring

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R]

/-- A multiplier of order `z' - z` carries the mass of weight `z` to that of weight `z'`. -/
theorem mass_smul_le {σ : (Fin 4 → ℤ) → 𝕜} {C : ℝ≥0} {z z' : ℤ}
    (hσ : ∀ n, ↑(wt n ^ z') * ‖σ n‖₊ ≤ C * wt n ^ z) (c : (Fin 4 → ℤ) → R) :
    mass z' (fun n => σ n • c n) ≤ C * mass z c := by
  rw [mass, mass, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [enorm_smul, ← mul_assoc, ← mul_assoc, ← ENNReal.coe_mul]
  refine mul_le_mul' ?_ le_rfl
  rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact hσ n

/-- A multiplier of order `k' - k` carries the sum of squares of weight `k` to that of weight
`k'`. -/
theorem sqMass_smul_le {σ : (Fin 4 → ℤ) → 𝕜} {C : ℝ≥0} {k k' : ℕ}
    (hσ : ∀ n, wt n ^ k' * ‖σ n‖₊ ≤ C * wt n ^ k) (c : (Fin 4 → ℤ) → R) :
    sqMass k' (fun n => σ n • c n) ≤ (C : ℝ≥0∞) ^ 2 * sqMass k c := by
  rw [sqMass, sqMass, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [enorm_smul, ← mul_pow, ← mul_assoc, ← mul_assoc, ← ENNReal.coe_mul]
  refine pow_le_pow_left' (mul_le_mul' ?_ le_rfl) 2
  rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact hσ n

end Gauge.Uhlenbeck
