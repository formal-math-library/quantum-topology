/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.AlmostIdempotent
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Almost idempotents measured by a representation

Let `Φ` be a multiplicative bounded linear map of a Banach algebra into a normed algebra, bounded
below.  Smallness of `Φ (q² - q)` makes `q` almost idempotent, whatever the norm of the algebra,
and bounds the distance of `Φ` of its idempotent from `Φ q`.  Two idempotents with intertwining
elements that are inverse to each other up to a small error in this measure are exactly
equivalent, by elements that are fixed by every endomorphism fixing the data.

## Main results

* `KTheory.IsNormRepresentation`: a multiplicative map bounded below.
* `KTheory.IsNormRepresentation.isAlmostIdempotent`: smallness gives almost idempotents.
* `KTheory.IsNormRepresentation.exists_equivalence`: almost inverse elements become inverse.
* `KTheory.spectralIdempotent_mul`: the idempotent of a product with a commuting idempotent.
-/

open Filter
open scoped Topology

namespace KTheory

variable {M T : Type*} [NormedRing M] [NormedAlgebra ℂ M] [NormedRing T] [NormedAlgebra ℂ T]

/-- A bounded linear map of normed algebras that is multiplicative and bounded below. -/
structure IsNormRepresentation (Φ : M →L[ℂ] T) : Prop where
  /-- The map is multiplicative. -/
  map_mul : ∀ a b, Φ (a * b) = Φ a * Φ b
  /-- The map is bounded below. -/
  exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖a‖ ≤ C * ‖Φ a‖

variable {Φ : M →L[ℂ] T} (hΦ : IsNormRepresentation Φ)

include hΦ

/-- The norm of a power in the representation. -/
theorem IsNormRepresentation.norm_map_pow_le (a : M) {k : ℕ} (hk : k ≠ 0) :
    ‖Φ (a ^ k)‖ ≤ ‖Φ a‖ ^ k := by
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk'
    · simp
    · rw [pow_succ, pow_succ, hΦ.map_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ih hk') (norm_nonneg _))

/-- A power of `c a` has small norm when `c ‖Φ a‖ < 1`. -/
theorem IsNormRepresentation.exists_pow_lt (a : M) {c : ℝ} (hc : 0 ≤ c) (h : c * ‖Φ a‖ < 1) :
    ∃ m : ℕ, m ≠ 0 ∧ c ^ m * ‖a ^ m‖ < 1 := by
  obtain ⟨C, hC0, hC⟩ := hΦ.exists_bound
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (C + 1) by positivity) h
  refine ⟨m + 1, Nat.succ_ne_zero m, ?_⟩
  calc c ^ (m + 1) * ‖a ^ (m + 1)‖ ≤ c ^ (m + 1) * (C * ‖Φ a‖ ^ (m + 1)) := by
        gcongr
        exact (hC _).trans
          (mul_le_mul_of_nonneg_left (hΦ.norm_map_pow_le a (Nat.succ_ne_zero m)) hC0)
    _ = C * ((c * ‖Φ a‖) ^ m * (c * ‖Φ a‖)) := by rw [← pow_succ, mul_pow]; ring
    _ ≤ C * (1 / (C + 1) * 1) := by gcongr
    _ < 1 := by rw [mul_one, mul_one_div, div_lt_one (by positivity)]; linarith

/-- Smallness in the representation makes an element almost idempotent. -/
theorem IsNormRepresentation.isAlmostIdempotent {q : M} (h : 4 * ‖Φ (q * q - q)‖ < 1) :
    IsAlmostIdempotent q := by
  obtain ⟨m, hm, hlt⟩ := hΦ.exists_pow_lt (q * q - q) (by norm_num) h
  exact isAlmostIdempotent_of_norm_pow_lt hm hlt

variable [CompleteSpace M]

/-- The idempotent of an almost idempotent element is near it in the representation. -/
theorem IsNormRepresentation.norm_map_spectralIdempotent_sub_le {q : M}
    (h : 4 * ‖Φ (q * q - q)‖ < 1) :
    ‖Φ (spectralIdempotent q - q)‖ ≤
      ‖Φ (q - (1 / 2 : ℂ) • 1)‖ *
        (4 * ‖Φ (q * q - q)‖ / (1 - 4 * ‖Φ (q * q - q)‖)) := by
  set r := 4 * ‖Φ (q * q - q)‖
  have hsum := (hΦ.isAlmostIdempotent h).summable_norm.of_norm
  have hle : ∀ k, ‖Φ (correctionTerm q (k + 1))‖ ≤ r ^ k * r := fun k => by
    rw [correctionTerm, map_smul, norm_smul, ← pow_succ, mul_pow]
    refine mul_le_mul ?_ (hΦ.norm_map_pow_le _ (Nat.succ_ne_zero k)) (norm_nonneg _)
      (by positivity)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    exact_mod_cast Nat.centralBinom_le_four_pow _
  have hgeo : HasSum (fun k => r ^ k * r) ((1 - r)⁻¹ * r) :=
    (hasSum_geometric_of_lt_one (by positivity) h).mul_right r
  have hs : ‖Φ (correction q - 1)‖ ≤ r / (1 - r) := by
    rw [correction, hsum.tsum_eq_zero_add,
      show correctionTerm q 0 = 1 by simp [correctionTerm], add_sub_cancel_left,
      Φ.map_tsum ((summable_nat_add_iff 1).2 hsum)]
    exact (tsum_of_norm_bounded hgeo hle).trans_eq (inv_mul_eq_div _ _)
  have heq : spectralIdempotent q - q = (q - (1 / 2 : ℂ) • 1) * (correction q - 1) := by
    rw [spectralIdempotent, mul_sub, mul_one]
    abel
  rw [heq, hΦ.map_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

omit [CompleteSpace M] in
/-- An idempotent that is small in the representation is zero. -/
theorem IsNormRepresentation.eq_zero_of_norm_lt_one {p : M} (hp : IsIdempotentElem p)
    (h : ‖Φ p‖ < 1) : p = 0 := by
  obtain ⟨C, -, hC⟩ := hΦ.exists_bound
  have h1 : ‖Φ p‖ ≤ ‖Φ p‖ * ‖Φ p‖ := by
    conv_lhs => rw [← hp.eq, hΦ.map_mul]
    exact norm_mul_le _ _
  have h2 : ‖Φ p‖ = 0 := by nlinarith [norm_nonneg (Φ p)]
  have h3 := hC p
  rw [h2, mul_zero] at h3
  exact norm_le_zero_iff.1 h3

/-- A small element gives an invertible element `1 - x`, whose inverse differs little from `1`
in the representation. -/
theorem IsNormRepresentation.exists_inverse {x : M} (h : ‖Φ x‖ < 1) :
    ∃ y : M, y * (1 - x) = 1 ∧ (1 - x) * y = 1 ∧
      ‖Φ (y * x)‖ ≤ ‖Φ x‖ / (1 - ‖Φ x‖) := by
  obtain ⟨m, hm, hlt⟩ := hΦ.exists_pow_lt x zero_le_one (by rwa [one_mul])
  rw [one_pow, one_mul] at hlt
  have hu : IsUnit (1 - x ^ m) := (Units.oneSub (x ^ m) hlt).isUnit
  obtain ⟨U, hU⟩ : IsUnit (1 - x) := by
    have hc : Commute (1 - x) (∑ i ∈ Finset.range m, x ^ i) :=
      Commute.sum_right _ _ _ fun i _ =>
        ((Commute.one_left x).sub_left (Commute.refl x)).pow_right i
    rw [← mul_neg_geom_sum x m] at hu
    exact (hc.isUnit_mul_iff.1 hu).1
  refine ⟨(↑U⁻¹ : M), by rw [← hU, U.inv_mul], by rw [← hU, U.mul_inv], ?_⟩
  have hy : (↑U⁻¹ : M) * x = x + (↑U⁻¹ : M) * x * x := by
    have h1 : (↑U⁻¹ : M) * (1 - x) = 1 := by rw [← hU, U.inv_mul]
    rw [mul_sub, mul_one, sub_eq_iff_eq_add] at h1
    nth_rw 1 [h1]
    rw [add_mul, one_mul]
  have hle : ‖Φ ((↑U⁻¹ : M) * x)‖ ≤ ‖Φ x‖ + ‖Φ ((↑U⁻¹ : M) * x)‖ * ‖Φ x‖ := by
    conv_lhs => rw [hy, map_add, hΦ.map_mul ((↑U⁻¹ : M) * x) x]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
  rw [le_div_iff₀ (by linarith)]
  linear_combination hle

/-- Elements that are inverse to each other between two idempotents up to a small error in the
representation give elements that are exactly inverse, fixed by every endomorphism that fixes
the data. -/
theorem IsNormRepresentation.exists_equivalence {e f u v : M} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) {B δ : ℝ} (hB : 1 ≤ B) (hBe : ‖Φ e‖ ≤ B) (hBf : ‖Φ f‖ ≤ B)
    (hBu : ‖Φ u‖ ≤ B) (hBv : ‖Φ v‖ ≤ B) (hvu : ‖Φ (v * u - e)‖ ≤ δ)
    (huv : ‖Φ (u * v - f)‖ ≤ δ) (hδ : 40 * B ^ 14 * δ < 1) :
    ∃ u' v' : M, v' * u' = e ∧ u' * v' = f ∧
      ∀ τ : M →ₐ[ℂ] M, τ e = e → τ f = f → τ u = u → τ v = v → τ u' = u' ∧ τ v' = v' := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hvu
  have hmul : ∀ {a b : M} {s t : ℝ}, ‖Φ a‖ ≤ s → ‖Φ b‖ ≤ t → ‖Φ (a * b)‖ ≤ s * t :=
    fun {a b s t} ha hb => by
      rw [hΦ.map_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have hadd : ∀ {a b : M} {s t : ℝ}, ‖Φ a‖ ≤ s → ‖Φ b‖ ≤ t → ‖Φ (a + b)‖ ≤ s + t :=
    fun {a b s t} ha hb => by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add ha hb)
  have hneg : ∀ {a : M} {s : ℝ}, ‖Φ a‖ ≤ s → ‖Φ (-a)‖ ≤ s := fun ha => by
    rwa [map_neg, norm_neg]
  have hB0 : (0 : ℝ) ≤ B := by linarith
  set w := f * u * e
  set z := e * v * f
  have hw : ‖Φ w‖ ≤ B ^ 3 := (hmul (hmul hBf hBu) hBe).trans_eq (by ring)
  have hz : ‖Φ z‖ ≤ B ^ 3 := (hmul (hmul hBe hBv) hBf).trans_eq (by ring)
  have hew : w * e = w ∧ f * w = w := by
    constructor
    · simp only [w, mul_assoc, he.eq]
    · simp only [w, ← mul_assoc, hf.eq]
  have hfz : z * f = z ∧ e * z = z := by
    constructor
    · simp only [z, mul_assoc, hf.eq]
    · simp only [z, ← mul_assoc, he.eq]
  -- the error at `e`
  set x := e - z * w
  have hx : x = -(e * (v * (f - u * v) * u + ((v * u - e) * (v * u) + e * (v * u - e))) * e) := by
    simp only [x, z, w, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, he.eq,
      show ∀ t, f * (f * t) = f * t from fun t => by rw [← mul_assoc, hf.eq],
      show ∀ t, e * (e * t) = e * t from fun t => by rw [← mul_assoc, he.eq]]
    abel
  have hxle : ‖Φ x‖ ≤ 4 * B ^ 4 * δ := by
    rw [hx]
    refine hneg ((hmul (hmul hBe (hadd (hmul (hmul hBv
      (show ‖Φ (f - u * v)‖ ≤ δ by rwa [← norm_neg, ← map_neg, neg_sub])) hBu)
      (hadd (hmul hvu (hmul hBv hBu)) (hmul hBe hvu)))) hBe).trans ?_)
    have h1 : B ^ 3 * δ ≤ B ^ 4 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) hδ0
    have h2 : (0 : ℝ) ≤ B ^ 4 * δ := by positivity
    linear_combination h1 + h2
  have hxlt : ‖Φ x‖ < 1 / 2 := by
    refine hxle.trans_lt ?_
    have : B ^ 4 * δ ≤ B ^ 14 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) hδ0
    linarith
  obtain ⟨y, hy1, hy2, hy3⟩ := hΦ.exists_inverse (x := x) (by linarith)
  have hex : e * x = x ∧ x * e = x := by
    constructor
    · rw [mul_sub, ← mul_assoc, hfz.2, he.eq]
    · rw [sub_mul, mul_assoc, hew.1, he.eq]
  have hzw : z * w = (1 - x) * e := by
    rw [sub_mul, one_mul, hex.2, sub_sub_cancel]
  -- the exact pair
  refine ⟨w, y * z, ?_, ?_, ?_⟩
  · rw [mul_assoc, hzw, ← mul_assoc, hy1, one_mul]
  · have hp : IsIdempotentElem (w * (y * z)) := by
      calc w * (y * z) * (w * (y * z)) = w * (y * (z * w)) * (y * z) := by simp only [mul_assoc]
        _ = w * (y * z) := by rw [hzw, ← mul_assoc y, hy1, one_mul, hew.1]
    have hfp : f * (w * (y * z)) = w * (y * z) := by rw [← mul_assoc, hew.2]
    have hpf : w * (y * z) * f = w * (y * z) := by rw [mul_assoc w, mul_assoc y, hfz.1]
    have hq : IsIdempotentElem (f - w * (y * z)) := by
      rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, hf.eq, hfp, hpf, hp.eq, sub_self, sub_zero]
    refine (sub_eq_zero.1 (hΦ.eq_zero_of_norm_lt_one hq ?_)).symm
    have hy : y = 1 + y * x := by
      rw [mul_sub, mul_one, sub_eq_iff_eq_add] at hy1
      exact hy1
    have hrw : f - w * (y * z) =
        -(f * (u * (e - v * u) * v + ((u * v - f) * (u * v) + f * (u * v - f))) * f) -
          w * (y * x) * z + f * (u * (e * e - e) * v) * f := by
      conv_lhs => rw [hy]
      simp only [z, w, he.eq, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, one_mul,
        show ∀ t, f * (f * t) = f * t from fun t => by rw [← mul_assoc, hf.eq],
        show ∀ t, e * (e * t) = e * t from fun t => by rw [← mul_assoc, he.eq], hf.eq]
      abel
    rw [hrw, he.eq, sub_self, mul_zero, zero_mul, mul_zero, zero_mul, add_zero, sub_eq_add_neg]
    have hyx : ‖Φ (y * x)‖ ≤ 8 * B ^ 4 * δ := by
      refine hy3.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (Φ x), (show (0 : ℝ) ≤ 8 * B ^ 4 * δ by positivity)]
    refine lt_of_le_of_lt (hadd (hneg (hmul (hmul hBf (hadd (hmul (hmul hBu
      (show ‖Φ (e - v * u)‖ ≤ δ by rwa [← norm_neg, ← map_neg, neg_sub])) hBv)
      (hadd (hmul huv (hmul hBu hBv)) (hmul hBf huv)))) hBf))
      (hneg (hmul (hmul hw hyx) hz))) ?_
    have h1 : B ^ 3 * δ ≤ B ^ 14 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) hδ0
    have h2 : B ^ 4 * δ ≤ B ^ 14 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) hδ0
    have h3 : B ^ 10 * δ ≤ B ^ 14 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) hδ0
    calc _ = 2 * (B ^ 4 * δ) + B ^ 3 * δ + 8 * (B ^ 10 * δ) := by ring
      _ < 1 := by linarith
  · intro τ te tf tu tv
    have tw : τ w = w := by rw [show w = f * u * e from rfl, _root_.map_mul, _root_.map_mul, te, tf, tu]
    have tz : τ z = z := by rw [show z = e * v * f from rfl, _root_.map_mul, _root_.map_mul, te, tf, tv]
    have tx : τ x = x := by rw [show x = e - z * w from rfl, map_sub, _root_.map_mul, te, tw, tz]
    have h1 : τ y * (1 - x) = 1 := by
      have := congrArg τ hy1
      rwa [_root_.map_mul, map_sub, map_one, tx] at this
    have ty : τ y = y := left_inv_eq_right_inv h1 hy2
    exact ⟨tw, by rw [_root_.map_mul, ty, tz]⟩

/-- Almost idempotents with elements that are almost inverse to each other between them have
exactly equivalent idempotents, by elements fixed by every continuous endomorphism fixing the
data. -/
theorem IsNormRepresentation.exists_equivalence_spectral {p q u v : M} {B ε : ℝ} (hB : 1 ≤ B)
    (hB1 : ‖Φ 1‖ ≤ B) (hBp : ‖Φ p‖ ≤ B) (hBq : ‖Φ q‖ ≤ B) (hBu : ‖Φ u‖ ≤ B) (hBv : ‖Φ v‖ ≤ B)
    (hp : ‖Φ (p * p - p)‖ ≤ ε) (hq : ‖Φ (q * q - q)‖ ≤ ε) (hvu : ‖Φ (v * u - p)‖ ≤ ε)
    (huv : ‖Φ (u * v - q)‖ ≤ ε) (hε : 20000000 * B ^ 15 * ε < 1) :
    IsAlmostIdempotent p ∧ IsAlmostIdempotent q ∧ ∃ u' v' : M,
      v' * u' = spectralIdempotent p ∧ u' * v' = spectralIdempotent q ∧
        ∀ τ : M →ₐ[ℂ] M, Continuous τ → τ p = p → τ q = q → τ u = u → τ v = v →
          τ u' = u' ∧ τ v' = v' := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hp
  have hεB : B * ε ≤ B ^ 15 * ε :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by norm_num)) hε0
  have hεε : ε ≤ B * ε := le_mul_of_one_le_left hε0 hB
  have key : ∀ {x : M}, ‖Φ x‖ ≤ B → ‖Φ (x * x - x)‖ ≤ ε →
      IsAlmostIdempotent x ∧ ‖Φ (spectralIdempotent x - x)‖ ≤ 16 * B * ε ∧
        ‖Φ (spectralIdempotent x)‖ ≤ 2 * B := by
    intro x hx hxx
    have hr : 4 * ‖Φ (x * x - x)‖ < 1 := by linarith
    have hhalf : ‖Φ (x - (1 / 2 : ℂ) • 1)‖ ≤ 2 * B := by
      rw [map_sub, map_smul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_div, norm_one, Complex.norm_two]
      linarith [norm_nonneg (Φ 1)]
    have hd : ‖Φ (spectralIdempotent x - x)‖ ≤ 16 * B * ε := by
      refine (hΦ.norm_map_spectralIdempotent_sub_le hr).trans ?_
      calc _ ≤ 2 * B * (8 * ε) := by
            refine mul_le_mul hhalf ?_ (div_nonneg (by positivity) (by linarith)) (by positivity)
            rw [div_le_iff₀ (by linarith)]
            nlinarith [norm_nonneg (Φ (x * x - x))]
        _ = 16 * B * ε := by ring
    refine ⟨hΦ.isAlmostIdempotent hr, hd, ?_⟩
    rw [← sub_add_cancel (spectralIdempotent x) x, map_add]
    refine (norm_add_le _ _).trans ?_
    linarith
  obtain ⟨hp', hpd, hpB⟩ := key hBp hp
  obtain ⟨hq', hqd, hqB⟩ := key hBq hq
  have hclose : ∀ {a x y : M}, ‖Φ (a - x)‖ ≤ ε → ‖Φ (y - x)‖ ≤ 16 * B * ε →
      ‖Φ (a - y)‖ ≤ 17 * B * ε := fun {a x y} h1 h2 => by
    rw [← sub_sub_sub_cancel_right a y x, map_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  have hsmall : 40 * (2 * B) ^ 14 * (17 * B * ε) < 1 := by
    have : 0 ≤ B ^ 15 * ε := by positivity
    calc 40 * (2 * B) ^ 14 * (17 * B * ε) = 11141120 * (B ^ 15 * ε) := by ring
      _ < 1 := by linarith
  obtain ⟨u', v', h1, h2, h3⟩ := hΦ.exists_equivalence hp'.isIdempotentElem hq'.isIdempotentElem
    (u := u) (v := v) (B := 2 * B) (δ := 17 * B * ε) (by linarith) hpB hqB (by linarith)
    (by linarith) (hclose hvu hpd) (hclose huv hqd) hsmall
  exact ⟨hp', hq', u', v', h1, h2, fun τ hτ tp tq tu tv =>
    h3 τ (map_spectralIdempotent_eq_self hp' τ hτ tp) (map_spectralIdempotent_eq_self hq' τ hτ tq)
      tu tv⟩

omit hΦ in
/-- The idempotent near the product of an almost idempotent element with a commuting
idempotent. -/
theorem spectralIdempotent_mul {q p : M} (hq : IsAlmostIdempotent q) (hp : IsIdempotentElem p)
    (hc : Commute q p) :
    IsAlmostIdempotent (q * p) ∧ spectralIdempotent (q * p) = spectralIdempotent q * p := by
  have hh : q * p * (q * p) - q * p = (q * q - q) * p := by
    rw [hc.symm.mul_mul_mul_comm, hp.eq, sub_mul]
  have hcq : Commute (q * q - q) p := (hc.mul_left hc).sub_left hc
  have hpow : ∀ k, ((q * q - q) * p) ^ (k + 1) = (q * q - q) ^ (k + 1) * p := fun k => by
    rw [hcq.mul_pow, hp.pow_succ_eq k]
  have hsum : IsAlmostIdempotent (q * p) := by
    have hq' : Summable fun k : ℕ =>
        ((k + 1).centralBinom : ℝ) * ‖(q * q - q) ^ (k + 1)‖ := (summable_nat_add_iff 1).2 hq
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => ?_) (hq'.mul_right ‖p‖))
    rw [hh, hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
  refine ⟨hsum, ?_⟩
  have hterm : ∀ k, correctionTerm (q * p) k =
      (if k = 0 then 1 - p else 0) + correctionTerm q k * p := by
    rintro (_ | k)
    · simp [correctionTerm]
    · simp [correctionTerm, hh, hpow]
  have hite : HasSum (fun k : ℕ => if k = 0 then 1 - p else (0 : M)) (1 - p) :=
    hasSum_ite_eq 0 (1 - p)
  have hcorr : correction (q * p) = (1 - p) + correction q * p := by
    have h1 := hite.add (hq.summable_norm.of_norm.hasSum.mul_right p)
    simp only [← hterm] at h1
    exact h1.tsum_eq
  have hcp : Commute p (correction q) :=
    Commute.tsum_right _ fun k => (hcq.symm.pow_right k).smul_right _
  rw [spectralIdempotent, spectralIdempotent, hcorr]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, smul_mul_assoc, one_mul, mul_assoc,
    hp.eq]
  rw [← mul_assoc p (correction q) p, hcp.eq, mul_assoc, hp.eq]
  abel

end KTheory
