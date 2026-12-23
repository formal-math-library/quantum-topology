/-
A product with alternating signs is not the motivic series of the quiver with one loop.
-/
import Canon.Lemmas.KnotsQuivers.NormalForm
import Canon.Lemmas.QuiverSeries.Plethystic
import Mathlib.Algebra.Field.NegOnePow
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The product decomposition has no alternating signs

The exponential of `Ω_{d,j} (-q) ^ j x ^ d / (q⁻¹ - q)` is the product over `k` of the factors
`1 - q ^ (j + 2 k + 1) x ^ d`, to the power `-(-1) ^ j Ω_{d,j}`. With the sign inside the factor
instead, `1 - (-1) ^ j q ^ (j + 2 k + 1) x ^ d` to the power `-Ω_{d,j}`, the product is another
series, and the quiver with one vertex and one loop has no such decomposition
(`KnotsQuivers.not_signed_product`).
-/

noncomputable section

namespace KnotsQuivers

open PowerSeries QuiverSeries

/-- The terms of order one and two of the logarithm of a product of two series with constant term
one. -/
private theorem log_mul {K : Type*} [CommRing K] {G H : K⟦X⟧} (hG : coeff 0 G = 1)
    (hH : coeff 0 H = 1) : coeff 0 (G * H) = 1 ∧ coeff 1 (G * H) = coeff 1 G + coeff 1 H ∧
      2 * coeff 2 (G * H) - coeff 1 (G * H) ^ 2 =
        (2 * coeff 2 G - coeff 1 G ^ 2) + (2 * coeff 2 H - coeff 1 H ^ 2) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
    coeff i G * coeff j H, Finset.sum_range_succ, Finset.sum_range_zero, hG, hH, Nat.sub_self,
    Nat.sub_zero, Nat.add_one_sub_one]
  refine ⟨by ring, by ring, by ring⟩

/-- The same for finite products of powers. -/
private theorem log_prod {K ι : Type*} [CommRing K] (s : Finset ι) (F : ι → K⟦X⟧) (m : ι → ℕ)
    (h : ∀ i ∈ s, coeff 0 (F i) = 1) :
    coeff 0 (∏ i ∈ s, F i ^ m i) = 1 ∧
    coeff 1 (∏ i ∈ s, F i ^ m i) = ∑ i ∈ s, m i * coeff 1 (F i) ∧
    2 * coeff 2 (∏ i ∈ s, F i ^ m i) - coeff 1 (∏ i ∈ s, F i ^ m i) ^ 2 =
      ∑ i ∈ s, m i * (2 * coeff 2 (F i) - coeff 1 (F i) ^ 2) := by
  classical
  have hpow : ∀ (G : K⟦X⟧) (n : ℕ), coeff 0 G = 1 → coeff 0 (G ^ n) = 1 ∧
      coeff 1 (G ^ n) = n * coeff 1 G ∧ 2 * coeff 2 (G ^ n) - coeff 1 (G ^ n) ^ 2 =
        n * (2 * coeff 2 G - coeff 1 G ^ 2) := by
    intro G n hG
    induction n with
    | zero => simp [coeff_one]
    | succ n ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      obtain ⟨k0, k1, k2⟩ := log_mul h0 hG
      rw [pow_succ, k2, h2, k1, h1]
      refine ⟨k0, ?_, ?_⟩ <;> push_cast <;> ring
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i s hi ih =>
    obtain ⟨h0, h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨p0, p1, p2⟩ := hpow (F i) (m i) (h i (Finset.mem_insert_self i s))
    obtain ⟨k0, k1, k2⟩ := log_mul p0 h0
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, k2, h2, p2, k1, h1, p1]
    exact ⟨k0, rfl, rfl⟩

/-- The Laurent polynomial `∑ a_j (-1) ^ j q ^ (j + 1)` at a unit. -/
private theorem exists_evalAt_eq (a : ℤ →₀ ℤ) : ∃ p : LaurentPolynomial ℤ,
    ∀ (K : Type) [Field K] (x : Kˣ),
      evalAt x p = ∑ j ∈ a.support, (a j : K) * ((-1) ^ j * ((x : K) ^ j * x)) := by
  refine ⟨∑ j ∈ a.support, (a j * j.negOnePow) • LaurentPolynomial.T (j + 1), fun K _ x => ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul, map_mul, evalAt_T, map_intCast, zpow_add_one]
  push_cast
  rw [Int.cast_negOnePow, mul_assoc]

/-- **The quiver with one loop has no product decomposition with the sign inside the factors**:
no integers `Ω_{d,j}`, finitely many for each dimension `d`, make the motivic series the product
over `d`, `j` and `k` of `1 - (-1) ^ j q ^ (j + 2 k + 1) x ^ d` to the power `-Ω_{d,j}`. The product
over `k` is the `q`-exponential, and negative powers are cleared. -/
theorem not_signed_product (Ω : ℕ → ℤ →₀ ℤ) :
    ¬ ∀ n e : ℕ, e ≤ n →
      coeff e ((motivicSeries (1 : Matrix Unit Unit ℤ) : (RatFunc ℚ)⟦X⟧) *
        ∏ d ∈ Finset.Icc 1 n, ∏ j ∈ (Ω d).support,
          ((mk fun k => ((-1 : RatFunc ℚ) ^ j * (RatFunc.X ^ j * RatFunc.X)) ^ k /
            qPochhammerSelf (RatFunc.X ^ 2 : RatFunc ℚ) k).subst
              (X ^ d : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⟦X⟧) ^ (-Ω d j).toNat) =
      coeff e (∏ d ∈ Finset.Icc 1 n, ∏ j ∈ (Ω d).support,
          ((mk fun k => ((-1 : RatFunc ℚ) ^ j * (RatFunc.X ^ j * RatFunc.X)) ^ k /
            qPochhammerSelf (RatFunc.X ^ 2 : RatFunc ℚ) k).subst
              (X ^ d : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⟦X⟧) ^ (Ω d j).toNat) := by
  intro h
  have h1 := h 2 1 one_le_two
  have h2 := h 2 2 le_rfl
  clear h
  set F : (_ : ℕ) × ℤ → (RatFunc ℚ)⟦X⟧ := fun x =>
    (mk fun k => ((-1 : RatFunc ℚ) ^ x.2 * (RatFunc.X ^ x.2 * RatFunc.X)) ^ k /
      qPochhammerSelf (RatFunc.X ^ 2 : RatFunc ℚ) k).subst (X ^ x.1 : (RatFunc ℚ)⟦X⟧) with hF
  set P : (RatFunc ℚ)⟦X⟧ := motivicSeries (1 : Matrix Unit Unit ℤ) with hP
  set s := (Finset.Icc 1 2).sigma fun d => (Ω d).support with hs
  have hprod : ∀ ε : ℤ → ℕ, ∏ d ∈ Finset.Icc 1 2, ∏ j ∈ (Ω d).support,
      ((mk fun k => ((-1 : RatFunc ℚ) ^ j * (RatFunc.X ^ j * RatFunc.X)) ^ k /
        qPochhammerSelf (RatFunc.X ^ 2 : RatFunc ℚ) k).subst
          (X ^ d : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⟦X⟧) ^ ε (Ω d j) =
      ∏ x ∈ s, F x ^ ε (Ω x.1 x.2) := fun ε => by
    rw [hs, Finset.prod_sigma]
  have hsum : ∀ g : ℕ → ℤ → RatFunc ℚ, ∑ x ∈ s, g x.1 x.2 =
      ∑ j ∈ (Ω 1).support, g 1 j + ∑ j ∈ (Ω 2).support, g 2 j := fun g => by
    rw [hs, Finset.sum_sigma, show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide)]
  have hne : ∀ n, n ≠ 0 → (1 - RatFunc.X ^ n : RatFunc ℚ) ≠ 0 := fun n hn =>
    sub_ne_zero.2 (Ne.symm (ratFuncX_pow_ne_one hn))
  have e2 := hne 2 two_ne_zero
  have e4 := hne 4 four_ne_zero
  have q0 : qPochhammerSelf (RatFunc.X ^ 2 : RatFunc ℚ) 0 = 1 := by simp [qPochhammerSelf]
  have q1 : qPochhammerSelf (RatFunc.X ^ 2 : RatFunc ℚ) 1 = 1 - RatFunc.X ^ 2 := by
    simp [qPochhammerSelf]
  have q2 : qPochhammerSelf (RatFunc.X ^ 2 : RatFunc ℚ) 2 =
      (1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4) := by
    rw [qPochhammerSelf, Finset.prod_Icc_succ_top (by decide)]
    simp [← pow_mul]
  have hc : ∀ x ∈ s, coeff 0 (F x) = 1 ∧
      coeff 1 (F x) = (if x.1 = 1 then (-1 : RatFunc ℚ) ^ x.2 * (RatFunc.X ^ x.2 * RatFunc.X) /
        (1 - RatFunc.X ^ 2) else 0) ∧
      2 * coeff 2 (F x) - coeff 1 (F x) ^ 2 =
        (if x.1 = 1 then ((-1 : RatFunc ℚ) ^ x.2 * (RatFunc.X ^ x.2 * RatFunc.X)) ^ 2 /
          (1 - RatFunc.X ^ 4) else 2 * ((-1 : RatFunc ℚ) ^ x.2 * (RatFunc.X ^ x.2 * RatFunc.X) /
            (1 - RatFunc.X ^ 2))) := by
    rintro ⟨d, j⟩ hx
    have hd : d = 1 ∨ d = 2 := by
      have := Finset.mem_Icc.1 (Finset.mem_sigma.1 hx).1
      dsimp only at this
      omega
    simp only [hF]
    rcases hd with rfl | rfl
    · rw [coeff_subst_X_pow one_ne_zero, coeff_subst_X_pow one_ne_zero,
        coeff_subst_X_pow one_ne_zero]
      simp only [one_dvd, if_true, Nat.div_one, coeff_mk, q0, q1, q2, pow_zero, pow_one,
        Algebra.algebraMap_self, RingHom.id_apply, div_one, true_and]
      field_simp
      ring
    · rw [coeff_subst_X_pow two_ne_zero, coeff_subst_X_pow two_ne_zero,
        coeff_subst_X_pow two_ne_zero]
      simp [q0, q1]
  have hPn : ∀ n : ℕ, coeff n P = (-RatFunc.X : RatFunc ℚ) ^ (n * n) /
      qPochhammerSelf (RatFunc.X ^ 2 : RatFunc ℚ) n * RatFunc.X ^ n := fun n => by
    refine (coeff_motivicSeries (1 : Matrix Unit Unit ℤ) (Finsupp.single () n)).trans ?_
    rw [show quadraticForm (1 : Matrix Unit Unit ℤ) (Finsupp.single () n) = ((n * n : ℕ) : ℤ) by
      simp [quadraticForm, dotProduct], zpow_natCast]
    simp
  have hP0 : coeff 0 P = 1 := by simp [hPn, q0]
  have hP1 : coeff 1 P = -RatFunc.X ^ 2 / (1 - RatFunc.X ^ 2) := by
    rw [hPn, q1]
    ring
  have hP2 : 2 * coeff 2 P - coeff 1 P ^ 2 = -RatFunc.X ^ 4 / (1 - RatFunc.X ^ 4) := by
    rw [hP1, hPn, q2]
    field_simp
    ring
  have hl := log_prod s F (fun x => (-Ω x.1 x.2).toNat) fun x hx => (hc x hx).1
  have hr := log_prod s F (fun x => (Ω x.1 x.2).toNat) fun x hx => (hc x hx).1
  obtain ⟨-, m1, m2⟩ := log_mul hP0 hl.1
  rw [hprod fun z => (-z).toNat, hprod fun z => z.toNat] at h1 h2
  have hz : ∀ z : ℤ, ((z.toNat : ℕ) : RatFunc ℚ) - (((-z).toNat : ℕ) : RatFunc ℚ) = z :=
    fun z => by
      rw [← Int.cast_natCast z.toNat, ← Int.cast_natCast (-z).toNat, ← Int.cast_sub]
      congr 1
      omega
  have k1 : ∑ x ∈ s, (Ω x.1 x.2 : RatFunc ℚ) * coeff 1 (F x) = coeff 1 P := by
    rw [Finset.sum_congr rfl fun x _ => by rw [← hz, sub_mul], Finset.sum_sub_distrib, ← hr.2.1,
      ← hl.2.1, ← h1, m1, add_sub_cancel_right]
  have k2 : ∑ x ∈ s, (Ω x.1 x.2 : RatFunc ℚ) * (2 * coeff 2 (F x) - coeff 1 (F x) ^ 2) =
      2 * coeff 2 P - coeff 1 P ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => by rw [← hz, sub_mul], Finset.sum_sub_distrib, ← hr.2.2,
      ← hl.2.2, ← h1, ← h2, m2, add_sub_cancel_right]
  rw [Finset.sum_congr rfl fun x hx => by rw [(hc x hx).2.1], hP1,
    hsum fun d j => (Ω d j : RatFunc ℚ) * (if d = 1 then (-1 : RatFunc ℚ) ^ j *
      (RatFunc.X ^ j * RatFunc.X) / (1 - RatFunc.X ^ 2) else 0)] at k1
  rw [Finset.sum_congr rfl fun x hx => by rw [(hc x hx).2.2], hP2,
    hsum fun d j => (Ω d j : RatFunc ℚ) * (if d = 1 then ((-1 : RatFunc ℚ) ^ j *
      (RatFunc.X ^ j * RatFunc.X)) ^ 2 / (1 - RatFunc.X ^ 4) else 2 * ((-1 : RatFunc ℚ) ^ j *
        (RatFunc.X ^ j * RatFunc.X) / (1 - RatFunc.X ^ 2)))] at k2
  simp only [if_true, show ¬ (2 = 1) by decide, if_false, mul_zero, Finset.sum_const_zero,
    add_zero] at k1 k2
  obtain ⟨p, hp⟩ := exists_evalAt_eq (Ω 1)
  obtain ⟨r, hr'⟩ := exists_evalAt_eq (Ω 2)
  have a1 : p = -LaurentPolynomial.T 2 := by
    refine evalAt_ratFuncX_injective ?_
    rw [hp, map_neg, evalAt_T]
    refine (div_left_inj' e2).1 ?_
    rw [Finset.sum_div]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _) (k1.trans ?_)
    simp [ratFuncX]
  have a2 : ∑ j ∈ (Ω 1).support, (Ω 1 j : RatFunc ℚ) * ((-1 : RatFunc ℚ) ^ j *
      (RatFunc.X ^ j * RatFunc.X)) ^ 2 = RatFunc.X ^ 4 := by
    have h := hp (RatFunc ℚ) (-ratFuncX ^ 2)
    rw [a1, map_neg, evalAt_T] at h
    have hX : ((-ratFuncX ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = -1 * RatFunc.X ^ 2 := by
      simp [ratFuncX]
    rw [← neg_inj, ← Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h.symm.trans ?_)
    · rw [hX, mul_zpow, show (RatFunc.X ^ 2 : RatFunc ℚ) ^ j = (RatFunc.X ^ j) ^ 2 by
        rw [pow_two, pow_two, mul_zpow]]
      ring
    · rw [Units.val_zpow_eq_zpow_val, hX, zpow_ofNat]
      ring
  have a3 : r * (1 + LaurentPolynomial.T 2) = -LaurentPolynomial.T 4 := by
    refine evalAt_ratFuncX_injective ?_
    rw [map_mul, hr', map_neg, evalAt_T, map_add, evalAt_T, map_one]
    have k3 : (∑ j ∈ (Ω 1).support, (Ω 1 j : RatFunc ℚ) * ((-1 : RatFunc ℚ) ^ j *
        (RatFunc.X ^ j * RatFunc.X)) ^ 2) / (1 - RatFunc.X ^ 4) +
        2 * (∑ j ∈ (Ω 2).support, (Ω 2 j : RatFunc ℚ) * ((-1 : RatFunc ℚ) ^ j *
          (RatFunc.X ^ j * RatFunc.X))) / (1 - RatFunc.X ^ 2) =
        -RatFunc.X ^ 4 / (1 - RatFunc.X ^ 4) := by
      rw [← k2, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
      refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => by ring)
        (Finset.sum_congr rfl fun j _ => by ring)
    rw [a2] at k3
    simp only [ratFuncX, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_mk0]
    generalize ∑ j ∈ (Ω 2).support, (Ω 2 j : RatFunc ℚ) * ((-1 : RatFunc ℚ) ^ j *
      (RatFunc.X ^ j * RatFunc.X)) = y at k3 ⊢
    rw [show (1 - RatFunc.X ^ 4 : RatFunc ℚ) = (1 - RatFunc.X ^ 2) * (1 + RatFunc.X ^ 2) by ring]
      at k3 e4
    have e5 := (mul_ne_zero_iff.1 e4).2
    field_simp at k3
    linear_combination k3 / 2
  have h := congrArg (evalAt (Units.mk0 Complex.I Complex.I_ne_zero)) a3
  rw [map_mul, map_neg, map_add, map_one, evalAt_T, evalAt_T] at h
  simp at h

end KnotsQuivers
