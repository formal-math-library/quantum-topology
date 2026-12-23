/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.TwoBridgeLink
import Canon.KnotsQuivers.Specialization
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Models.StatementNotions.TrefoilInvariants
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Quivers of rational knots: framing zero

The right trefoil is the rational knot `b(3, -1)`. Its invariants coloured by `S^r` have a pole of
quadratic order in `r` at `q = 0`, while the series of a quiver without negative numbers of arrows
has poles of linear order. So in framing zero it has no quiver, and the theorem on the quivers of
rational knots needs a shift of the framing.

## Main results

* `FurtherTheorems.StosicWedrich.specializedSeries_ne_rightTrefoil`: no matrix without negative
  entries gives the invariants of the right trefoil.
* `FurtherTheorems.StosicWedrich.not_forall_exists_quiver`: so a rational knot need not have a quiver
  in framing zero.
-/

noncomputable section

namespace FurtherTheorems.StosicWedrich

open Homfly Homfly.AQField KnotsQuivers StatementNotions
open scoped Manifold

open scoped Polynomial in
/-- The order of vanishing at `q = 0` is a valuation of `ℚ(a, q)`. -/
theorem exists_valuation : ∃ v : Valuation AQField (WithZero (Multiplicative ℤ)),
    v (q : AQField) < 1 ∧ v (a : AQField) = 1 ∧ v (1 - ((a : AQField) ^ 2)⁻¹) = 1 := by
  let R := MvPolynomial (Fin 1) ℚ
  let L := FractionRing R
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] R[X] :=
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv ℚ 1)
  let j : MvPolynomial (Fin 2) ℚ →+* L[X] :=
    (Polynomial.mapRingHom (algebraMap R L)).comp (e : MvPolynomial (Fin 2) ℚ →+* R[X])
  have hj : Function.Injective j :=
    (Polynomial.map_injective _ (IsFractionRing.injective R L)).comp e.injective
  let φ : AQField →+* RatFunc L := IsFractionRing.map hj
  have hφ (i : Fin 2) : φ (var i) = algebraMap L[X] (RatFunc L) (j (MvPolynomial.X i)) :=
    IsLocalization.map_eq _ _
  have h₀ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X 0) = (Polynomial.X : R[X]) :=
    MvPolynomial.finSuccEquiv_X_zero
  have h₁ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X 1) =
      (Polynomial.C (MvPolynomial.X 0) : R[X]) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  have hjq : j (MvPolynomial.X 1) = Polynomial.X := by
    simp [j, e, h₀]
  have hja : j (MvPolynomial.X 0) = Polynomial.C (algebraMap R L (MvPolynomial.X 0)) := by
    simp [j, e, h₁]
  have hq : φ q = RatFunc.X := by
    rw [q, hφ, hjq, RatFunc.algebraMap_X]
  have ha : φ a = RatFunc.C (algebraMap R L (MvPolynomial.X 0)) := by
    rw [a, hφ, hja, RatFunc.algebraMap_C]
  let w := (Polynomial.idealX L).valuation (RatFunc L)
  have hC {c : L} (hc : c ≠ 0) : w (RatFunc.C c) = 1 := by
    have h (d : L) : w (RatFunc.C d) ≤ 1 := by
      rw [← RatFunc.algebraMap_C]
      exact (Polynomial.idealX L).valuation_le_one _
    refine le_antisymm (h c) ?_
    have h' := h c⁻¹
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using hc)] at h'
  have hX : algebraMap R L (MvPolynomial.X 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R L)).2 (MvPolynomial.X_ne_zero 0)
  refine ⟨w.comap φ, ?_, ?_, ?_⟩
  · rw [Valuation.comap_apply, hq, Polynomial.valuation_X_eq_neg_one]
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  · rw [Valuation.comap_apply, ha, hC hX]
  · rw [Valuation.comap_apply, map_sub, map_one, map_inv₀, map_pow, ha, ← map_pow, ← map_inv₀,
      ← map_one RatFunc.C, ← map_sub, hC]
    rw [sub_ne_zero, ne_comm, inv_ne_one, ← map_pow]
    refine fun h => zero_ne_one (α := ℚ) ?_
    simpa using congrArg (MvPolynomial.eval 0)
      (IsFractionRing.injective R L (h.trans (map_one (algebraMap R L)).symm))

/-- The valuation of the sums of the trefoil at `w = x ^ k`, where `v x > 1` and `v Z = 1 / v x`. -/
theorem valuation_trefoilSum {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {x Z : K} (hx : 1 < v x) (hZ : v (Z * x) = 1) (h₁ : v (1 + Z * x) = 1)
    (s : ℕ) : ∀ k, s + 2 ≤ k →
      v (trefoilSum Z x (s + 2) (x ^ k)) = v x ^ (k * (s + 2) + (s + 1).choose 2) := by
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hv (n : ℕ) : v (Z * x ^ (n + 1)) = v x ^ n := by
    rw [pow_succ', ← mul_assoc, map_mul, hZ, one_mul, map_pow]
  induction s with
  | zero =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have e : trefoilSum Z x 2 (x ^ (k + 2)) = x ^ (2 * k + 4) * (1 + Z * x) +
        (1 + x ^ (k + 2) + x ^ (k + 3) + Z * x ^ (k + 1 + 1) + Z * x ^ (k + 2 + 1) +
          Z * x ^ (2 * k + 3 + 1) + (Z * x) * (Z * x ^ (2 * k + 3 + 1))) := by
      simp only [trefoilSum]
      field_simp
      ring
    have hlt {n : ℕ} (hn : n < 2 * k + 4) : v x ^ n < v x ^ (2 * k + 4) := pow_lt_pow_right₀ hx hn
    rw [e, Valuation.map_add_eq_of_lt_left, map_mul, h₁, mul_one, map_pow]
    · congr 1
      simp
      ring
    · rw [map_mul, h₁, mul_one, map_pow]
      refine v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
        ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · simpa using hlt (n := 0) (by omega)
      · simpa using hlt (n := k + 2) (by omega)
      · simpa using hlt (n := k + 3) (by omega)
      · exact (hv _).trans_lt (hlt (by omega))
      · exact (hv _).trans_lt (hlt (by omega))
      · exact (hv _).trans_lt (hlt (by omega))
      · rw [map_mul, hZ, one_mul, hv]
        exact hlt (by omega)
  | succ s ih =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have e : trefoilSum Z x (s + 1 + 2) (x ^ (k + (s + 1 + 2))) =
        (1 + Z * x ^ (k + 2 * s + 4 + 1)) * trefoilSum Z x (s + 2) (x ^ (k + s + 3)) +
          x ^ (k + 2 * s + 5) * trefoilSum Z x (s + 2) (x ^ (k + s + 2)) := by
      rw [show s + 1 + 2 = (s + 2) + 1 by omega, trefoilSum,
        show x ^ (k + (s + 2 + 1)) / x = x ^ (k + s + 2) by field_simp; ring]
      ring_nf
    have hf : v (1 + Z * x ^ (k + 2 * s + 4 + 1)) = v x ^ (k + 2 * s + 4) := by
      rw [Valuation.map_add_eq_of_lt_right, hv]
      rw [map_one, hv]
      exact one_lt_pow₀ hx (by omega)
    have hc : (s + 1 + 1).choose 2 = s + 1 + (s + 1).choose 2 := by
      rw [Nat.choose_succ_succ' (s + 1) 1, Nat.choose_one_right]
    rw [e, Valuation.map_add_eq_of_lt_left, map_mul, hf, ih _ (by omega), ← pow_add, hc]
    · congr 1
      ring
    · rw [map_mul, map_mul, hf, ih _ (by omega), ih _ (by omega), map_pow, ← pow_add, ← pow_add]
      refine pow_lt_pow_right₀ hx ?_
      nlinarith

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation AQField Γ)
  (hq : v (q : AQField) < 1) (ha : v (a : AQField) = 1)
include hq

/-- The products `(1 - q²) ⋯ (1 - q ^ (2 n))` have valuation one. -/
theorem valuation_qPochhammerSelf (n : ℕ) : v (qPochhammerSelf ((q : AQField) ^ 2) n) = 1 := by
  rw [qPochhammerSelf, map_prod]
  refine Finset.prod_eq_one fun i hi => v.map_one_sub_of_lt ?_
  rw [← pow_mul, map_pow]
  exact pow_lt_one₀ zero_le hq (by simp at hi; omega)

include ha

/-- If no entry of `C` is negative, the coefficients of the specialised series have poles of at most
linear order at `q = 0`. -/
theorem valuation_coeff_specializedSeries_le {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ}
    (hC : ∀ i j, 0 ≤ C i j) (α β : Fin m → ℤ) (r : ℕ) :
    v (PowerSeries.coeff r (specializedSeries C fun i =>
      (((-1) ^ (C i i + β i) * a ^ α i * q ^ β i : AQFieldˣ) : AQField))) ≤
        (v (q : AQField))⁻¹ ^ ((∑ i, (β i).natAbs) * r) := by
  have hq₀ : 0 < v (q : AQField) := (Valuation.pos_iff v).2 q.ne_zero
  have hq₁ : 1 ≤ (v (q : AQField))⁻¹ := (one_le_inv₀ hq₀).2 hq.le
  have hc (i : Fin m) : v (((-1) ^ (C i i + β i) * a ^ α i * q ^ β i : AQFieldˣ) : AQField) ≤
      (v (q : AQField))⁻¹ ^ ∑ i, (β i).natAbs := by
    have h1 : v (-1 : AQField) = 1 := by rw [Valuation.map_neg, map_one]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, map_mul,
      map_zpow₀, h1, ha, one_zpow, one_mul]
    have h2 : -((∑ i, (β i).natAbs : ℕ) : ℤ) ≤ β i := by
      have := Finset.single_le_sum (f := fun i => (β i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    rw [← zpow_natCast, inv_zpow']
    exact zpow_le_zpow_right_of_le_one₀ hq₀ hq.le h2
  rw [specializedSeries, PowerSeries.coeff_mk]
  refine v.map_sum_le fun d hd => ?_
  have hd' : ∑ i, d i = r := (Finset.mem_finsuppAntidiag.1 (by convert hd)).1
  have hCd : 0 ≤ quadraticForm C d := by
    rw [quadraticForm, dotProduct]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) ?_
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hC i j) (Int.natCast_nonneg _)
  rw [map_div₀, map_mul, map_zpow₀, Valuation.map_neg, map_prod, map_prod,
    Finset.prod_congr rfl fun i _ => valuation_qPochhammerSelf v hq (d i), Finset.prod_const_one,
    div_one, ← hd', Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_of_le_one_of_le (zpow_le_one₀ hq₀ hq.le hCd) ?_
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [map_pow, pow_mul]
  exact pow_le_pow_left' (hc i) _

end Valuation

/-- **In framing zero the right trefoil has no quiver**: no matrix without negative entries, of any
size, gives its invariants. -/
theorem Sanity.specializedSeries_ne_rightTrefoil {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ}
    (hC : ∀ i j, 0 ≤ C i j) (α β : Fin m → ℤ) :
    specializedSeries C (fun i =>
      (((-1) ^ (C i i + β i) * a ^ α i * q ^ β i : AQFieldˣ) : AQField)) ≠
        PowerSeries.mk fun j => trefoilReduced j / qPochhammerSelf ((q : AQField) ^ 2) j := by
  intro h
  obtain ⟨v, hq, ha, h₁⟩ := exists_valuation
  have hq₀ : v (q : AQField) ≠ 0 := (Valuation.ne_zero_iff v).2 q.ne_zero
  have hu : 1 < (v (q : AQField))⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hq₀)).2 hq
  set B := ∑ i, (β i).natAbs
  have hle := valuation_coeff_specializedSeries_le v hq ha hC α β (B + 2)
  have hx : v ((q : AQField) ^ 2)⁻¹ = (v (q : AQField))⁻¹ ^ 2 := by
    rw [map_inv₀, map_pow, inv_pow]
  have hZ : -((q : AQField) ^ 2 / (a : AQField) ^ 2) * ((q : AQField) ^ 2)⁻¹ =
      -((a : AQField) ^ 2)⁻¹ := by
    field_simp
  rw [h, PowerSeries.coeff_mk, map_div₀, valuation_qPochhammerSelf v hq, div_one, trefoilReduced,
    map_mul, valuation_trefoilSum v (by rw [hx]; exact one_lt_pow₀ hu two_ne_zero)
      (by rw [hZ, Valuation.map_neg, map_inv₀, map_pow, ha, one_pow, inv_one])
      (by rwa [hZ, ← sub_eq_add_neg]) B (B + 2 + 1) (by omega), hx, map_pow, map_div₀, map_pow,
    map_pow, ha, one_pow, div_one, ← pow_mul, ← pow_mul] at hle
  have h₂ := mul_le_mul_right hle ((v (q : AQField))⁻¹ ^ (2 * (B + 2)))
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq₀, one_pow, one_mul, ← pow_add,
    pow_le_pow_iff_right₀ hu] at h₂
  have h₃ : (B + 2 + 1) * (B + 2) ≤ (B + 2) * (B + 2) := by
    change 2 * _ ≤ 2 * (B + 2) + B * (B + 2) at h₂
    nlinarith
  exact absurd (Nat.le_of_mul_le_mul_right h₃ (by omega)) (by omega)

open Diagram PD in
/-- The right trefoil is the two-bridge link `b(3, -1)`. -/
theorem isTwoBridgeLink_rightTrefoil :
    Knot.IsTwoBridgeLink 3 (-1) Knot.rightTrefoil.toSphere := by
  have h : (Example.trefoilCode true).mirror.IsIsoVia (numerator (rationalTangle [-3]))
      (finCongr (by decide)) (fun _ => 2) := by
    unfold PD.IsIsoVia; decide
  obtain ⟨L, hL, D, hP, hD⟩ := isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere
  exact ⟨isCoprime_one_right.neg_right, [-3], by simp [HasValue, fraction], _, L, hL, D,
    h.presents hP, hD⟩

/-- **A rational knot need not have a quiver in framing zero**: the right trefoil, the rational knot
of `3 / -1`, has none, so that the theorem on the quivers of rational knots needs the shift of the
framing. -/
theorem not_forall_exists_quiver : ¬ ∀ (p : ℕ) (s : ℤ)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), Knot.IsTwoBridgeLink p s K.toSphere →
      ∀ P, IsReducedSymmetricColouredHomfly K P →
        ∃ (C : Matrix (Fin p) (Fin p) ℤ) (α β : Fin p → ℤ), C.IsSymm ∧ (∀ i j, 0 ≤ C i j) ∧
          specializedSeries C
              (fun i => (((-1) ^ (C i i + β i) * a ^ α i * q ^ β i : AQFieldˣ) : AQField)) =
            PowerSeries.mk fun j => P j / qPochhammerSelf ((q : AQField) ^ 2) j := fun h => by
  obtain ⟨C, α, β, -, hC, h⟩ := h 3 (-1) Knot.rightTrefoil isTwoBridgeLink_rightTrefoil _
    isReducedSymmetricColouredHomfly_rightTrefoil
  exact Sanity.specializedSeries_ne_rightTrefoil hC α β h

end FurtherTheorems.StosicWedrich

end
