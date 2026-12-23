/-
Normal forms of the reduced coloured Jones polynomials of an adequate link, and their tail.
-/
import Canon.ColoredJones.Tail.Proofs.Armond
import Canon.Knot.AAdequate
import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.ColoredJones.Tail.LowestNormalisation
import Canon.Lemmas.ColoredJones.Tail.VertexSharp
import Canon.Lemmas.FurtherTheorems.JonesTail.Evaluation
import Canon.Lemmas.FurtherTheorems.JonesTail.Ratio

/-!
# The reduced tail of an adequate link

The unnormalised coloured Jones polynomial of an `A`-adequate link agrees with its tail in the first
`n + 1` coefficients for the colour of dimension `n + 1`.  The reduced polynomial, with the value
`1` on the unknot, is its quotient by `1 + q + ... + q ^ n`, and `1 - q` times the tail is the tail
of the reduced polynomials, with the same rate.

## Main results

* `FurtherTheorems.JonesTail.isNormalForm_coloredJonesSeries`: the normal form of a reduced polynomial.
* `FurtherTheorems.JonesTail.exists_isNormalForm`: the reduced tail and its rate.
* `FurtherTheorems.JonesTail.IsNormalForm.unique`: normal forms are unique.
-/

open scoped Manifold
open Finset HahnSeries LinkPoly

namespace FurtherTheorems.JonesTail

/-- A polynomial in `q` as a series. -/
theorem eval₂_single_one (J : Polynomial ℤ) :
    J.eval₂ (Int.castRingHom (HahnSeries ℚ ℚ)) (single 1 1) =
      ofPowerSeries ℚ ℚ (J.map (Int.castRingHom ℚ) : Polynomial ℚ) := by
  induction J using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow,
      ofPowerSeries_C, ofPowerSeries_X, eq_intCast, eq_intCast, map_intCast]

/-- The constant term of `1 + q + ... + q ^ n`. -/
theorem constantCoeff_geom (n : ℕ) :
    PowerSeries.constantCoeff (∑ i ∈ range (n + 1), PowerSeries.X ^ i : PowerSeries ℚ) = 1 := by
  rw [map_sum, sum_range_succ', sum_eq_zero fun i _ => by simp]
  simp

/-- A sign does not change the normal form. -/
theorem IsNormalForm.neg_one_pow_mul {P : HahnSeries ℚ ℚ} {P' : PowerSeries ℚ}
    (h : IsNormalForm P P') (m : ℕ) : IsNormalForm ((-1) ^ m * P) P' := by
  obtain ⟨h0, ε, s, hP⟩ := h
  rcases neg_one_pow_eq_or (HahnSeries ℚ ℚ) m with e | e
  · exact ⟨h0, ε, s, by rw [e, one_mul, hP]⟩
  · exact ⟨h0, -ε, s, by
      rw [e, hP, Units.val_neg, Int.cast_neg, single_neg, neg_one_mul, neg_mul_neg]⟩

/-- **The normal form of the reduced coloured Jones polynomial**, from that of the unreduced one. -/
theorem isNormalForm_coloredJonesSeries {D : Diagram.PD} {o : D.Orientation} {n : ℕ}
    {J : Polynomial ℤ} (h : IsLowestNormalisation (toRatFunc (coloredJones D o (n + 1))) J) :
    IsNormalForm (coloredJonesSeries D o (n + 1))
      ((J.map (Int.castRingHom ℚ) : Polynomial ℚ) *
        (∑ i ∈ range (n + 1), PowerSeries.X ^ i : PowerSeries ℚ)⁻¹) := by
  obtain ⟨h0, ε, m, hm⟩ := h
  have ha : (-(1 / 4) : ℚ) ≠ 0 := by norm_num
  set φ := atPower ha
  have hX : ∀ j : ℤ, φ (RatFunc.X ^ j) = single (-(j / 4) : ℚ) 1 := fun j => by
    rw [atPower_X_zpow]
    congr 2
    ring
  have hg := constantCoeff_geom n
  set g : PowerSeries ℚ := ∑ i ∈ range (n + 1), PowerSeries.X ^ i with hgdef
  have hround : φ (toRatFunc (∑ k ∈ range (n + 1),
      LaurentPolynomial.T (2 * (((n + 1 : ℕ) : ℤ) - 1) - 4 * (k : ℤ)))) =
        single (-(n / 2) : ℚ) 1 * ofPowerSeries ℚ ℚ g := by
    rw [map_sum, map_sum, map_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [toRatFunc_T, hX, ofPowerSeries_X_pow, single_mul_single, one_mul]
    congr 2
    push_cast
    ring
  have hJ : φ (toRatFunc (coloredJones D o (n + 1))) = single (-(m / 4) : ℚ) ((ε : ℤ) : ℚ) *
      ofPowerSeries ℚ ℚ (J.map (Int.castRingHom ℚ) : Polynomial ℚ) := by
    rw [hm, map_mul, map_mul, hX, map_intCast, Polynomial.hom_eval₂, hX, ← eval₂_single_one,
      RingHom.ext_int (φ.comp (Int.castRingHom (RatFunc ℚ))) (Int.castRingHom _),
      ← map_intCast (C : ℚ →+* HahnSeries ℚ ℚ), C_apply, single_mul_single, zero_add, mul_one]
    norm_num
  rw [coloredJonesSeries_succ]
  refine IsNormalForm.neg_one_pow_mul ⟨?_, ε, m / 4 - n / 2, ?_⟩ _
  · rw [map_mul, PowerSeries.constantCoeff_inv, hg, inv_one, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_map,
      h0]
    simp
  · have hε : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    have hgg : ofPowerSeries ℚ ℚ g⁻¹ * ofPowerSeries ℚ ℚ g = 1 := by
      rw [← map_mul, PowerSeries.inv_mul_cancel _ (by rw [hg]; exact one_ne_zero), map_one]
    rw [← atPower_apply ha, coloredJonesRatio_eq_div, map_div₀, hround, hJ, map_mul,
      mul_div_mul_comm, single_div_single, div_one, ← mul_assoc, single_mul_single, hε,
      eq_inv_of_mul_eq_one_left hgg,
      show (m : ℚ) / 4 - n / 2 + (-(m / 4) - -(n / 2)) = 0 by ring, single_zero_one, one_mul,
      div_eq_mul_inv]

/-- **The reduced tail of an adequate link**: the normal form of the polynomial of colour `n + 1`
agrees with one power series in the first `n + 1` coefficients. -/
theorem exists_isNormalForm {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L.IsAAdequate) :
    ∃ (P : ℕ → PowerSeries ℚ) (T : PowerSeries ℚ),
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
        IsNormalForm (coloredJonesSeries D o (n + 1)) (P n)) ∧
      ∀ n i : ℕ, i ≤ n → PowerSeries.coeff i (P n) = PowerSeries.coeff i T := by
  obtain ⟨D₁, o₁, h₁, hA⟩ := hL
  obtain ⟨τ, hτ⟩ := D₁.exists_isTurning
  have hst := Diagram.PD.IsStateTurning.of_isTurning D₁ hτ
  obtain ⟨t, ht⟩ := Diagram.PD.exists_tail_vertexTail hst hA
  choose J hJ using Diagram.PD.exists_coe_eq_vertexTail o₁ τ
  refine ⟨_, (1 - PowerSeries.X) * t.map (Int.castRingHom ℚ), fun D o hD n =>
    isNormalForm_coloredJonesSeries (J := J n) (isLowestNormalisation_of_topNormalised ?_ ?_),
    fun n i hi => ?_⟩
  · rw [topNormalised_coloredJones, topNormalised_decoratedBracket_eq hD h₁, hJ,
      Diagram.PD.topNormalised_decoratedBracket hτ hA]
  · rw [← Polynomial.coeff_coe, hJ, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Diagram.PD.constantCoeff_vertexTail hst hA]
  · set g : PowerSeries ℚ := ∑ i ∈ range (n + 1), PowerSeries.X ^ i
    set p := (((J n).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)
    set s : PowerSeries ℚ := t.map (Int.castRingHom ℚ)
    have hp : (PowerSeries.X : PowerSeries ℚ) ^ (n + 1) ∣ p - s :=
      PowerSeries.X_pow_dvd_iff.2 fun j hj => by
        rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_map, ← Polynomial.coeff_coe, hJ,
          PowerSeries.coeff_map, ht n j (by omega), sub_self]
    have hg : (1 - PowerSeries.X) * g = 1 - PowerSeries.X ^ (n + 1) := mul_neg_geom_sum _ _
    have hgg : g * g⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_geom]; exact one_ne_zero)
    have e : p * g⁻¹ - (1 - PowerSeries.X) * s =
        PowerSeries.X ^ (n + 1) * (p * g⁻¹) + (1 - PowerSeries.X) * (p - s) := by
      linear_combination (-(p * g⁻¹)) * hg + (1 - PowerSeries.X) * p * hgg
    rw [← sub_eq_zero, ← map_sub, e]
    exact PowerSeries.X_pow_dvd_iff.1 (dvd_add (dvd_mul_right _ _) (hp.mul_left _)) i (by omega)

/-- A power of `q` between power series, the second with a constant term, is not negative. -/
theorem nonneg_of_eq_single_mul {P P' : PowerSeries ℚ} {s a : ℚ} (ha : a ≠ 0)
    (h : PowerSeries.constantCoeff P ≠ 0)
    (e : ofPowerSeries ℚ ℚ P' = single s a * ofPowerSeries ℚ ℚ P) : 0 ≤ s := by
  by_contra hs
  have h1 := congrArg (fun x => x.coeff s) e
  have h2 := ofPowerSeries_apply_coeff (Γ := ℚ) P 0
  simp only [coeff_single_mul, sub_self] at h1
  rw [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
  rw [h2, ofPowerSeries_apply,
    embDomain_of_notMem_range fun ⟨n, hn⟩ => hs (hn ▸ Nat.cast_nonneg n)] at h1
  exact mul_ne_zero ha h h1.symm

/-- **Normal forms are unique.** -/
theorem IsNormalForm.unique {P : HahnSeries ℚ ℚ} {P' P'' : PowerSeries ℚ} (h : IsNormalForm P P')
    (h' : IsNormalForm P P'') : P' = P'' := by
  obtain ⟨h0, ε, s, hP⟩ := h
  obtain ⟨h0', ε', s', hP'⟩ := h'
  have key : ∀ (δ δ' : ℤˣ) (r r' : ℚ), single (r' - r) (((δ' * δ : ℤˣ) : ℤ) : ℚ) *
      (single r ((δ : ℤ) : ℚ) * P) = single r' ((δ' : ℤ) : ℚ) * P := fun δ δ' r r' => by
    rw [← mul_assoc, single_mul_single, sub_add_cancel, ← Int.cast_mul, ← Units.val_mul, mul_assoc,
      Int.units_mul_self, mul_one]
  have hne : ∀ δ : ℤˣ, ((δ : ℤ) : ℚ) ≠ 0 := fun δ => Int.cast_ne_zero.2 δ.ne_zero
  have e := key ε ε' s s'
  have e' := key ε' ε s' s
  rw [← hP, ← hP'] at e e'
  have hs := nonneg_of_eq_single_mul (hne _) h0.ne' e.symm
  have hs' := nonneg_of_eq_single_mul (hne _) h0'.ne' e'.symm
  obtain rfl : s' = s := by linarith
  rw [sub_self] at e
  rcases Int.units_eq_one_or (ε' * ε) with h1 | h1
  · rw [h1, Units.val_one, Int.cast_one, single_zero_one, one_mul] at e
    exact ofPowerSeries_injective e
  · rw [h1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, single_neg, single_zero_one,
      neg_one_mul, ← map_neg] at e
    rw [← ofPowerSeries_injective e, map_neg] at h0'
    linarith

end FurtherTheorems.JonesTail
