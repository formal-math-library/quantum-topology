/-
The moments of the coloured sum of the trefoil and their recurrences.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.QProperShifted
import Canon.Lemmas.QHolonomic.ProperBinomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The moments of the coloured sum of the trefoil

Let `f i = ∏ t < i, (a v ^ (t - 1) - a⁻¹ v ^ (1 - t)) / {i}!`.  For the trefoil the sum over the
two-row partitions of the cube of the eigenvalue times the quantum dimension is a multiple of the
moment `H 1 = ∑ i + j = 2 n + 1, (-1) ^ j v ^ (-3 i j + 2 i) f i f j`.  The recursion of `f` links
the moments of total `m` and `m + 1`; with the symmetry of the moments two of them for odd and two
for even totals form a closed system, and eliminating gives a recurrence of order two with
coefficients polynomial in `v ^ (2 n)`.  No telescoping certificate is needed.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.torusMoment_succ`, `Homfly.SymColour.torusMoment_neg`;
* `Homfly.SymColour.trefoilSeq_recurrence`.
-/

noncomputable section

open Finset QHolonomic

namespace Homfly.SymColour

section Coefficients

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The coefficient without shift of the recurrence of the trefoil. -/
def trefoilC₀ (a q x : R) : R :=
  (a ^ 2 * x - 1) * (a ^ 2 * q ^ 6 * x ^ 2 - 1)

/-- The coefficient of the single shift of the recurrence of the trefoil, times `a`. -/
def trefoilC₁ (a q x : R) : R :=
  (a ^ 2 * q ^ 4 * x ^ 2 - 1) * (q - a ^ 2 * q * x + (-(a ^ 2 * q ^ 3) - a ^ 2 * q ^ 7 +
    a ^ 4 * q + a ^ 4 * q ^ 3) * x ^ 2 - a ^ 4 * q ^ 5 * x ^ 3 + a ^ 4 * q ^ 9 * x ^ 4)

/-- The coefficient of the double shift of the recurrence of the trefoil. -/
def trefoilC₂ (a q x : R) : R :=
  -(a ^ 4 * q ^ 6) * x ^ 3 * (q ^ 4 * x - 1) * (a ^ 2 * q ^ 2 * x ^ 2 - 1)

/-- The coefficient without shift under a ring homomorphism. -/
theorem map_trefoilC₀ (φ : R →+* S) (a q x : R) :
    φ (trefoilC₀ a q x) = trefoilC₀ (φ a) (φ q) (φ x) := by
  simp [trefoilC₀]

/-- The coefficient of the single shift under a ring homomorphism. -/
theorem map_trefoilC₁ (φ : R →+* S) (a q x : R) :
    φ (trefoilC₁ a q x) = trefoilC₁ (φ a) (φ q) (φ x) := by
  simp [trefoilC₁]

/-- The coefficient of the double shift under a ring homomorphism. -/
theorem map_trefoilC₂ (φ : R →+* S) (a q x : R) :
    φ (trefoilC₂ a q x) = trefoilC₂ (φ a) (φ q) (φ x) := by
  simp [trefoilC₂]

end Coefficients

variable {K : Type*} [Field K] (a v : Kˣ)

/-- The weight `∏ t < i, (a v ^ (t - 1) - a⁻¹ v ^ (1 - t)) / {i}!` of a row of `i` cells. -/
def torusFactor (i : ℕ) : K :=
  shiftProd (a * v ^ (-1 : ℤ)) v i * qFactInv v i

/-- The moment `∑ (-1) ^ j v ^ (-3 i j + e i) f i f j` over `i + j = m`. -/
def torusMoment (m : ℕ) (e : ℤ) : K :=
  ∑ p ∈ antidiagonal m, (-1) ^ p.2 *
    ((v ^ (-3 * (p.1 : ℤ) * p.2 + e * p.1) : Kˣ) : K) * torusFactor a v p.1 * torusFactor a v p.2

variable {a v}

/-- The recursion of the weights. -/
theorem brc_mul_torusFactor_succ (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (i : ℕ) :
    brc v ((i : ℤ) + 1) * torusFactor a v (i + 1) =
      shiftBrc a v ((i : ℤ) - 1) * torusFactor a v i := by
  have h0 : brc v ((i : ℤ) + 1) ≠ 0 := by
    simpa using brc_ne_zero v hv one_ne_zero (n := (i : ℤ) + 1) (by omega)
  simp only [torusFactor, Nat.cast_succ]
  rw [shiftProd_succ _ _ (Int.natCast_nonneg i), shiftBrc_mul_zpow, neg_add_eq_sub,
    qFactInv_of_nonneg v (by positivity), qFactInv_of_nonneg v (Int.natCast_nonneg i),
    qFact_succ v (Int.natCast_nonneg i), mul_inv]
  field_simp

/-- **The relation between the moments of the totals `m` and `m + 1`.** -/
theorem torusMoment_succ (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (m : ℕ) (e : ℤ) :
    torusMoment a v (m + 1) (e + 1) - torusMoment a v (m + 1) (e - 1) =
      ((v ^ (e - 3 * m) : Kˣ) : K) *
        ((a : K) * ((v⁻¹ : Kˣ) : K) * torusMoment a v m (e + 4) -
          ((a⁻¹ : Kˣ) : K) * (v : K) * torusMoment a v m (e + 2)) := by
  rw [torusMoment, torusMoment, ← sum_sub_distrib, Finset.Nat.sum_antidiagonal_succ]
  have h0 : ∀ j : ℕ, ((-1 : K) ^ j *
      ((v ^ (-3 * ((0 : ℕ) : ℤ) * j + (e + 1) * ((0 : ℕ) : ℤ)) : Kˣ) : K) * torusFactor a v 0 *
        torusFactor a v j -
      (-1) ^ j * ((v ^ (-3 * ((0 : ℕ) : ℤ) * j + (e - 1) * ((0 : ℕ) : ℤ)) : Kˣ) : K) *
        torusFactor a v 0 * torusFactor a v j) = 0 := fun j => by simp
  rw [h0, zero_add, torusMoment, torusMoment, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  rw [mem_antidiagonal] at hp
  dsimp only at hp ⊢
  subst hp
  have h1 := brc_mul_torusFactor_succ (a := a) hv i
  simp only [brc, shiftBrc, mul_inv, ← zpow_neg, Units.val_mul] at h1
  simp only [Units.val_zpow_eq_zpow_val] at h1 ⊢
  push_cast at h1 ⊢
  have hne : (v : K) ≠ 0 := v.ne_zero
  have e1 : (v : K) ^ (-3 * ((i : ℤ) + 1) * j + (e + 1) * ((i : ℤ) + 1)) =
      (v : K) ^ ((-3 * ((i : ℤ) + 1) * j + e * ((i : ℤ) + 1))) * (v : K) ^ ((i : ℤ) + 1) := by
    rw [← zpow_add₀ hne]
    ring_nf
  have e2 : (v : K) ^ (-3 * ((i : ℤ) + 1) * j + (e - 1) * ((i : ℤ) + 1)) =
      (v : K) ^ ((-3 * ((i : ℤ) + 1) * j + e * ((i : ℤ) + 1))) * (v : K) ^ (-((i : ℤ) + 1)) := by
    rw [← zpow_add₀ hne]
    ring_nf
  have e3 : (v : K) ^ (e - 3 * ((i : ℤ) + j)) * (v : K)⁻¹ *
      (v : K) ^ (-3 * (i : ℤ) * j + (e + 4) * i) =
      (v : K) ^ (-3 * ((i : ℤ) + 1) * j + e * ((i : ℤ) + 1)) * (v : K) ^ ((i : ℤ) - 1) := by
    rw [← zpow_neg_one, ← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
    ring_nf
  have e4 : (v : K) ^ (e - 3 * ((i : ℤ) + j)) * (v : K) *
      (v : K) ^ (-3 * (i : ℤ) * j + (e + 2) * i) =
      (v : K) ^ (-3 * ((i : ℤ) + 1) * j + e * ((i : ℤ) + 1)) * (v : K) ^ (-((i : ℤ) - 1)) := by
    rw [← zpow_add_one₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
    ring_nf
  rw [e1, e2]
  linear_combination ((-1 : K) ^ j * torusFactor a v j *
      (v : K) ^ (-3 * ((i : ℤ) + 1) * j + e * ((i : ℤ) + 1))) * h1 -
    ((-1 : K) ^ j * torusFactor a v i * torusFactor a v j * (a : K)) * e3 +
    ((-1 : K) ^ j * torusFactor a v i * torusFactor a v j * (a : K)⁻¹) * e4

/-- **The symmetry of the moments.** -/
theorem torusMoment_neg (m : ℕ) (e : ℤ) :
    torusMoment a v m (-e) = (-1) ^ m * ((v ^ (-e * m) : Kˣ) : K) * torusMoment a v m e := by
  rw [torusMoment, ← Finset.Nat.sum_antidiagonal_swap, torusMoment, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  rw [mem_antidiagonal] at hp
  dsimp only at hp
  subst hp
  have h1 : ((-1 : K) ^ i) = (-1) ^ (i + j) * (-1) ^ j := by
    rw [← pow_add, show i + j + j = i + 2 * j by ring, pow_add, pow_mul]
    simp
  have h2 : v ^ (-3 * (j : ℤ) * i + -e * j) =
      v ^ (-e * ((i + j : ℕ) : ℤ)) * v ^ (-3 * (i : ℤ) * j + e * i) := by
    rw [← zpow_add]
    congr 1
    push_cast
    ring
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [h1, h2, Units.val_mul]
  ring

/-- The middle moment vanishes for odd totals. -/
theorem torusMoment_zero_of_odd (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : Odd m) :
    torusMoment a v m 0 = 0 := by
  have h := torusMoment_neg (a := a) (v := v) m 0
  rw [neg_zero, hm.neg_one_pow, zero_mul, zpow_zero, Units.val_one, mul_one, neg_one_mul] at h
  exact (mul_eq_zero.1
    (show (2 : K) * torusMoment a v m 0 = 0 by linear_combination h)).resolve_left h2

variable (a v)

/-- The unreduced invariant of the trefoil coloured by `n` boxes, as a moment. -/
def trefoilSeq (n : ℕ) : K :=
  ((a ^ (-3 * (n : ℤ)) * v ^ ((n : ℤ) - 1) : Kˣ) : K) / shiftBrc a v (-1) *
    torusMoment a v (2 * n + 1) 2

variable {a v}

/-- The middle moments of even totals, the first equation. -/
theorem trefoil_step_one (h2 : (2 : K) ≠ 0) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    ((v : K) ^ 2 * ((v : K) ^ n) ^ 2 - 1) * ((v : K) ^ n) ^ 4 * (v : K) ^ 2 * (a : K) *
        torusMoment a v (2 * n + 2) 1 =
      (a : K) ^ 2 * torusMoment a v (2 * n + 1) 4 -
        (v : K) ^ 2 * torusMoment a v (2 * n + 1) 2 ∧
    torusMoment a v (2 * n + 2) 3 =
      (v : K) ^ 4 * ((v : K) ^ n) ^ 4 * torusMoment a v (2 * n + 2) 1 -
      (a : K) * torusMoment a v (2 * n + 1) 2 := by
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have ha0 : (a : K) ≠ 0 := a.ne_zero
  have hA := torusMoment_succ (a := a) hv (2 * n + 1) 0
  have hB := torusMoment_succ (a := a) hv (2 * n + 1) (-2)
  rw [zero_sub, torusMoment_neg, show 2 * n + 1 + 1 = 2 * n + 2 by rfl] at hA
  rw [show (-2 : ℤ) + 1 = -1 by rfl, show (-2 : ℤ) - 1 = -3 by rfl,
    show (-2 : ℤ) + 4 = 2 by rfl, show (-2 : ℤ) + 2 = 0 by rfl, torusMoment_neg, torusMoment_neg,
    torusMoment_zero_of_odd h2 ⟨n, rfl⟩, show 2 * n + 1 + 1 = 2 * n + 2 by rfl] at hB
  have hpar : ((-1 : K) ^ (2 * n + 2)) = 1 := by simp [pow_add, pow_mul]
  simp only [hpar, one_mul, zero_add, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val] at hA hB
  rw [show -(1 : ℤ) * ((2 * n + 2 : ℕ) : ℤ) = -((2 * n + 2 : ℕ) : ℤ) by ring,
    show (0 : ℤ) - 3 * ((2 * n + 1 : ℕ) : ℤ) = -((6 * n + 3 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at hA
  rw [show -(1 : ℤ) * ((2 * n + 2 : ℕ) : ℤ) = -((2 * n + 2 : ℕ) : ℤ) by ring,
    show -(3 : ℤ) * ((2 * n + 2 : ℕ) : ℤ) = -((6 * n + 6 : ℕ) : ℤ) by push_cast; ring,
    show (-2 : ℤ) - 3 * ((2 * n + 1 : ℕ) : ℤ) = -((6 * n + 5 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at hB
  simp only [pow_add, pow_mul', mul_zero, sub_zero] at hA hB ⊢
  have hz : (v : K) ^ n ≠ 0 := pow_ne_zero _ hv0
  refine ⟨?_, ?_⟩
  · field_simp at hA
    linear_combination hA
  · field_simp at hB
    linear_combination -hB

/-- The odd moments from the even ones. -/
theorem trefoil_step_two (h2 : (2 : K) ≠ 0) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    (a : K) * (v : K) ^ 2 * ((v : K) ^ n) ^ 2 * torusMoment a v (2 * n + 3) 2 =
      (a : K) ^ 2 * torusMoment a v (2 * n + 2) 3 -
        (v : K) ^ 2 * torusMoment a v (2 * n + 2) 1 ∧
    (a : K) * torusMoment a v (2 * n + 3) 4 =
      (a : K) * (v : K) ^ 6 * ((v : K) ^ n) ^ 4 * torusMoment a v (2 * n + 3) 2 +
        (v : K) ^ 2 * ((a : K) ^ 2 * ((v : K) ^ n) ^ 2 - 1) * torusMoment a v (2 * n + 2) 1 := by
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have ha0 : (a : K) ≠ 0 := a.ne_zero
  have hC := torusMoment_succ (a := a) hv (2 * n + 2) (-1)
  have hD := torusMoment_succ (a := a) hv (2 * n + 2) (-3)
  rw [show (-1 : ℤ) + 1 = 0 by rfl, show (-1 : ℤ) - 1 = -2 by rfl,
    show (-1 : ℤ) + 4 = 3 by rfl, show (-1 : ℤ) + 2 = 1 by rfl, torusMoment_neg,
    show 2 * n + 2 + 1 = 2 * n + 3 by rfl, torusMoment_zero_of_odd h2 ⟨n + 1, by ring⟩] at hC
  rw [show (-3 : ℤ) + 1 = -2 by rfl, show (-3 : ℤ) - 1 = -4 by rfl,
    show (-3 : ℤ) + 4 = 1 by rfl, show (-3 : ℤ) + 2 = -1 by rfl, torusMoment_neg, torusMoment_neg,
    torusMoment_neg, show 2 * n + 2 + 1 = 2 * n + 3 by rfl] at hD
  have hpar : ((-1 : K) ^ (2 * n + 2)) = 1 := by simp [pow_add, pow_mul]
  have hpar' : ((-1 : K) ^ (2 * n + 3)) = -1 := by
    rw [pow_succ, hpar, one_mul]
  simp only [hpar, hpar', one_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val] at hC hD
  rw [show -(2 : ℤ) * ((2 * n + 3 : ℕ) : ℤ) = -((4 * n + 6 : ℕ) : ℤ) by push_cast; ring,
    show (-1 : ℤ) - 3 * ((2 * n + 2 : ℕ) : ℤ) = -((6 * n + 7 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at hC
  rw [show -(2 : ℤ) * ((2 * n + 3 : ℕ) : ℤ) = -((4 * n + 6 : ℕ) : ℤ) by push_cast; ring,
    show -(4 : ℤ) * ((2 * n + 3 : ℕ) : ℤ) = -((8 * n + 12 : ℕ) : ℤ) by push_cast; ring,
    show -(1 : ℤ) * ((2 * n + 2 : ℕ) : ℤ) = -((2 * n + 2 : ℕ) : ℤ) by ring,
    show (-3 : ℤ) - 3 * ((2 * n + 2 : ℕ) : ℤ) = -((6 * n + 9 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg,
    zpow_natCast] at hD
  simp only [pow_add, pow_mul'] at hC hD ⊢
  have hz : (v : K) ^ n ≠ 0 := pow_ne_zero _ hv0
  refine ⟨?_, ?_⟩
  · field_simp at hC
    linear_combination hC
  · field_simp at hD
    linear_combination hD

/-- **The recurrence of the trefoil.** -/
theorem trefoilSeq_recurrence (h2 : (2 : K) ≠ 0) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    (a : K) * trefoilC₀ (a : K) v ((v : K) ^ (2 * n)) * trefoilSeq a v n +
        trefoilC₁ (a : K) v ((v : K) ^ (2 * n)) * trefoilSeq a v (n + 1) +
        (a : K) * trefoilC₂ (a : K) v ((v : K) ^ (2 * n)) * trefoilSeq a v (n + 2) = 0 := by
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have ha0 : (a : K) ≠ 0 := a.ne_zero
  obtain ⟨-, hr⟩ := trefoil_step_one (a := a) h2 hv n
  obtain ⟨hu, hw⟩ := trefoil_step_two (a := a) h2 hv n
  obtain ⟨hp', hr'⟩ := trefoil_step_one (a := a) h2 hv (n + 1)
  obtain ⟨hu', -⟩ := trefoil_step_two (a := a) h2 hv (n + 1)
  simp only [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, show 2 * (n + 1) + 2 = 2 * n + 4 by ring,
    show 2 * (n + 1) + 3 = 2 * n + 5 by ring, pow_succ (v : K) n] at hp' hr' hu'
  set z := (v : K) ^ n with hz
  set u₀ := torusMoment a v (2 * n + 1) 2 with hu₀
  set p₀ := torusMoment a v (2 * n + 2) 1 with hp₀
  set r₀ := torusMoment a v (2 * n + 2) 3 with hr₀
  set u₁ := torusMoment a v (2 * n + 3) 2 with hu₁
  set w₁ := torusMoment a v (2 * n + 3) 4 with hw₁
  set p₁ := torusMoment a v (2 * n + 4) 1 with hp₁
  set r₁ := torusMoment a v (2 * n + 4) 3 with hr₁
  set u₂ := torusMoment a v (2 * n + 5) 2 with hu₂
  have key : (a : K) ^ 6 * trefoilC₀ (a : K) v (z ^ 2) * u₀ +
      (a : K) ^ 2 * (v : K) * trefoilC₁ (a : K) v (z ^ 2) * u₁ +
        (v : K) ^ 2 * trefoilC₂ (a : K) v (z ^ 2) * u₂ = 0 := by
    have hC : (a : K) * (v : K) ^ 2 * z ^ 2 * u₁ =
        ((a : K) ^ 2 * (v : K) ^ 4 * z ^ 4 - (v : K) ^ 2) * p₀ - (a : K) ^ 3 * u₀ := by
      rw [hu, hr]
      ring
    have hA : ((v : K) ^ 4 * z ^ 2 - 1) * z ^ 4 * (v : K) ^ 6 * (a : K) * p₁ =
        ((a : K) ^ 2 * (v : K) ^ 6 * z ^ 4 - (v : K) ^ 2) * u₁ +
          (a : K) * (v : K) ^ 2 * ((a : K) ^ 2 * z ^ 2 - 1) * p₀ := by
      linear_combination hp' + (a : K) * hw
    have hC' : (a : K) * (v : K) ^ 4 * z ^ 2 * u₂ =
        ((a : K) ^ 2 * (v : K) ^ 8 * z ^ 4 - (v : K) ^ 2) * p₁ - (a : K) ^ 3 * u₁ := by
      linear_combination hu' + (a : K) ^ 2 * hr'
    simp only [trefoilC₀, trefoilC₁, trefoilC₂]
    linear_combination
      ((a : K) ^ 3 * (((a : K) ^ 2 * z ^ 2 - 1) *
          ((a : K) ^ 2 * (v : K) ^ 6 * z ^ 4 - 1))) * hC -
        ((a : K) ^ 3 * (v : K) ^ 4 * z ^ 4 * ((a : K) ^ 2 * (v : K) ^ 2 * z ^ 4 - 1) *
          ((v : K) ^ 4 * z ^ 2 - 1)) * hC' -
        ((a : K) ^ 2 * ((a : K) ^ 2 * (v : K) ^ 2 * z ^ 4 - 1) *
          ((a : K) ^ 2 * (v : K) ^ 6 * z ^ 4 - 1)) * hA
  have hP : ∀ k : ℕ, trefoilSeq a v (n + k) =
      ((a : K) ^ (-3 * (n : ℤ)) * (v : K) ^ ((n : ℤ) - 1) / shiftBrc a v (-1)) *
        (((v : K) ^ k) / (a : K) ^ (3 * k) * torusMoment a v (2 * n + (2 * k + 1)) 2) := by
    intro k
    have e1 : (a : K) ^ (-3 * ((n + k : ℕ) : ℤ)) =
        (a : K) ^ (-3 * (n : ℤ)) / (a : K) ^ (3 * k) := by
      rw [← zpow_natCast (a : K) (3 * k), ← zpow_sub₀ ha0]
      push_cast
      ring_nf
    have e2 : (v : K) ^ (((n + k : ℕ) : ℤ) - 1) = (v : K) ^ ((n : ℤ) - 1) * (v : K) ^ k := by
      rw [← zpow_natCast (v : K) k, ← zpow_add₀ hv0]
      push_cast
      ring_nf
    rw [trefoilSeq, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, e1, e2,
      show 2 * (n + k) + 1 = 2 * n + (2 * k + 1) by ring]
    ring
  have hP0 := hP 0
  simp only [add_zero, mul_zero, zero_add, pow_zero, div_one, one_mul] at hP0
  rw [hP0, hP 1, hP 2, pow_mul', ← hz, show 2 * n + (2 * 1 + 1) = 2 * n + 3 by ring,
    show 2 * n + (2 * 2 + 1) = 2 * n + 5 by ring, ← hu₀, ← hu₁, ← hu₂]
  calc _ = ((a : K) ^ (-3 * (n : ℤ)) * (v : K) ^ ((n : ℤ) - 1) / shiftBrc a v (-1)) /
        (a : K) ^ 5 * ((a : K) ^ 6 * trefoilC₀ (a : K) v (z ^ 2) * u₀ +
          (a : K) ^ 2 * (v : K) * trefoilC₁ (a : K) v (z ^ 2) * u₁ +
          (v : K) ^ 2 * trefoilC₂ (a : K) v (z ^ 2) * u₂) := by
        field_simp
        ring
    _ = 0 := by rw [key, mul_zero]

end Homfly.SymColour

end
