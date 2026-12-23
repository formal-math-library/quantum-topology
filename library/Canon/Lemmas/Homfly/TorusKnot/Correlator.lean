/-
The correlators of a torus knot as cumulants of framed products.
-/
import Canon.Lemmas.Homfly.TorusKnot.LogCumulant
import Canon.Lemmas.SymmetricFunction.PowerSumDual

/-!
# The correlators of a torus knot

The Adams operation takes `p_μ` to `p_(P μ)`, and `p_μ` expands in Schur functions by the
characters, so the derivatives of the generating series of the invariants at the origin are the
values of `s_V ↦ q^(f κ_V / 2) dim_q V`, `f = Q / P`, at products of power sums.

## Main results

* `Homfly.TorusKnot.derivAt_colouredTorusKnot`: the derivatives of the generating series.
* `Homfly.TorusKnot.orderedCorrelator_colouredTorusKnot`: the correlators as cumulants of the
  evaluated framed products, given their values.
-/

noncomputable section

open SymmetricFunction

namespace Homfly.TorusKnot

/-- The linear map `s_V ↦ q^(f κ_V / 2) dim_q V`. -/
def twistedDimension (f : ℂ) (l : ℂˣ) : MvPolynomial ℕ ℚ →ₗ[ℚ] LaurentSeries ℂ :=
  (schurBasis ℚ).constr ℚ fun V => qPow (f * (V.kappa : ℂ) / 2) * quantumDimension l V

/-- A rational multiple of a series. -/
theorem ratSMul_eq_C_mul (c : ℚ) (x : LaurentSeries ℂ) : c • x = HahnSeries.C (c : ℂ) * x := by
  rw [Rat.smul_def, map_ratCast]

/-- The invariant through the Adams operation. -/
theorem colouredTorusKnot_eq (P Q : ℕ) (l : ℂˣ) (R : YoungDiagram) :
    colouredTorusKnot P Q l R = HahnSeries.C ((l : ℂ) ^ (Q * R.cells.card)) *
      twistedDimension ((Q : ℂ) / P) l (adams P (schur ℚ R)) := by
  rw [twistedDimension, Module.Basis.constr_apply, colouredTorusKnot, adamsCoefficient,
    Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  simp only [ratSMul_eq_C_mul, map_mul]
  rw [show (Q : ℂ) / P * (V.kappa : ℂ) / 2 = (V.kappa : ℂ) * Q / (2 * P) by ring]
  ring

/-- The Adams operation on a power sum. -/
theorem adams_powerSum (P : ℕ) (w : ℕ+) :
    adams P (powerSum ℚ (w : ℕ)) = powerSum ℚ (P * w) := by
  obtain ⟨k, hk⟩ : ∃ k, (w : ℕ) = k + 1 := ⟨(w : ℕ) - 1, (Nat.sub_add_cancel w.2).symm⟩
  rw [hk]
  exact specializePowerSum_apply_powerSum _ k

/-- The degree of a monomial. -/
theorem weightedDegree_eq_weight (μ : ℕ →₀ ℕ) :
    weightedDegree μ = Finsupp.weight partWeight μ := by
  simp [weightedDegree, Finsupp.weight_apply, partWeight, mul_comm]

/-- The degree, the product of power sums and the centraliser of the monomial of a list. -/
theorem listExponent_facts (L : List ℕ+) :
    weightedDegree (listExponent (L.map fun w : ℕ+ => (w : ℕ) - 1)) =
        (L.map fun w : ℕ+ => (w : ℕ)).sum ∧
      ((listExponent (L.map fun w : ℕ+ => (w : ℕ) - 1)).prod fun j e => powerSum ℚ (j + 1) ^ e) =
        (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod ∧
      cycleTypeCentralizer (listExponent (L.map fun w : ℕ+ => (w : ℕ) - 1)) =
        ((listExponent (L.map fun w : ℕ+ => (w : ℕ) - 1)).prod fun _ k => k.factorial) *
          (L.map fun w : ℕ+ => (w : ℕ)).prod := by
  induction L with
  | nil => simp [listExponent, weightedDegree, cycleTypeCentralizer]
  | cons w L ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set ν := listExponent (L.map fun w : ℕ+ => (w : ℕ) - 1)
    have hμ : listExponent ((w :: L).map fun w : ℕ+ => (w : ℕ) - 1) =
        ν + Finsupp.single ((w : ℕ) - 1) 1 := by
      simp [listExponent, ν, add_comm]
    have hw : (w : ℕ) - 1 + 1 = w := Nat.sub_add_cancel w.2
    rw [hμ]
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [weightedDegree_eq_weight, map_add, ← weightedDegree_eq_weight, h1,
        Finsupp.weight_single]
      simp only [partWeight, smul_eq_mul, one_mul, hw]
      exact add_comm _ _
    · rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), h2,
        Finsupp.prod_single_index (h := fun j e => powerSum ℚ (j + 1) ^ e) (pow_zero _), pow_one,
        hw, mul_comm]
    · rw [cycleTypeCentralizer_add_single, prod_factorial_add_single, h3, hw]
      ring

/-- The product of the factors `l^(Q w) / w` of a list. -/
theorem prod_map_C_pow_div (Q : ℕ) (l : ℂ) (L : List ℕ+) :
    (L.map fun w : ℕ+ => HahnSeries.C (l ^ (Q * w) / ((w : ℕ) : ℂ))).prod =
      (HahnSeries.C (l ^ (Q * (L.map fun w : ℕ+ => (w : ℕ)).sum) /
        ((L.map fun w : ℕ+ => (w : ℕ)).prod : ℕ)) : LaurentSeries ℂ) := by
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.map_cons, List.prod_cons, ih, ← map_mul]
    congr 1
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    push_cast
    rw [mul_add, pow_add, div_mul_div_comm]

/-- The derivatives at the origin of the generating series of `W` are the values at products of
power sums of the linear map `s_R ↦ W R`, divided by the parts. -/
theorem derivAt_generatingFunction (W : YoungDiagram → LaurentSeries ℂ) (L : List ℕ+) :
    derivAt (L.map fun w : ℕ+ => (w : ℕ) - 1) (generatingFunction W) =
      HahnSeries.C (((L.map fun w : ℕ+ => (w : ℕ)).prod : ℂ)⁻¹) *
        (schurBasis ℚ).constr ℚ W (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod := by
  classical
  obtain ⟨-, hp, hz⟩ := listExponent_facts L
  set μ := listExponent (L.map fun w : ℕ+ => (w : ℕ) - 1)
  set z := cycleTypeCentralizer μ
  set T := μ.prod fun j e => powerSum ℚ (j + 1) ^ e
  set c := (schurBasis ℚ).repr T
  have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'
  have hE : ∀ R, MvPolynomial.coeff μ (specializePowerSum
      (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ)) (schur ℚ R)) = (z : ℚ)⁻¹ * c R :=
    fun R => by
      rw [show c R = _ from schurBasis_repr_prod_powerSum μ R, symmetricCharacter, ← mul_assoc,
        inv_mul_cancel₀ hz0, one_mul, powerSumExpansion]
  have hcard : ∀ R, c R ≠ 0 → R.cells.card = weightedDegree μ := fun R hR => by
    rw [weightedDegree_eq_weight]
    exact (weight_eq_card_of_coeff_ne_zero (A := R) (μ := μ)
      (by rw [powerSumExpansion, hE]; exact mul_ne_zero (inv_ne_zero hz0) hR)).symm
  have hcoeff : MvPowerSeries.coeff μ (generatingFunction W) =
      (z : ℚ)⁻¹ • (schurBasis ℚ).constr ℚ W T := by
    rw [MvPowerSeries.coeff_apply]
    simp only [generatingFunction]
    rw [finsum_eq_sum_of_support_subset _ (s := c.support) fun R hR => ?_]
    · rw [Module.Basis.constr_apply, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [finsum_eq_if, if_pos (hcard R (Finsupp.mem_support_iff.1 hR)), hE R, smul_smul,
        Algebra.smul_def, ratSMul_eq_C_mul, eq_ratCast, map_ratCast]
    · simp only [Function.mem_support, ne_eq] at hR
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      apply hR
      rw [finsum_eq_if]
      split_ifs
      · rw [hE R, h0, mul_zero, Algebra.smul_def, map_zero, zero_mul]
      · rfl
  rw [derivAt_eq, hcoeff, hp, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ratSMul_eq_C_mul]
  congr 2
  rw [hz, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2
    (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne'), one_mul]
  rw [Rat.cast_inv, Rat.cast_natCast]

/-- The derivatives at the origin of the generating series of the invariants. -/
theorem derivAt_colouredTorusKnot (P Q : ℕ) (l : ℂˣ) (L : List ℕ+) :
    derivAt (L.map fun w : ℕ+ => (w : ℕ) - 1) (generatingFunction (colouredTorusKnot P Q l)) =
      (L.map fun w : ℕ+ => HahnSeries.C ((l : ℂ) ^ (Q * w) / ((w : ℕ) : ℂ))).prod *
        twistedDimension ((Q : ℂ) / P) l
          (L.map fun w : ℕ+ => powerSum ℚ (P * w)).prod := by
  classical
  obtain ⟨hd, hp, -⟩ := listExponent_facts L
  set μ := listExponent (L.map fun w : ℕ+ => (w : ℕ) - 1)
  set Φ := twistedDimension ((Q : ℂ) / P) l
  set T := μ.prod fun j e => powerSum ℚ (j + 1) ^ e
  set c := (schurBasis ℚ).repr T
  have hcard : ∀ R, c R ≠ 0 → R.cells.card = weightedDegree μ := fun R hR => by
    rw [show c R = _ from schurBasis_repr_prod_powerSum μ R, symmetricCharacter] at hR
    rw [weightedDegree_eq_weight]
    exact (weight_eq_card_of_coeff_ne_zero (A := R) (μ := μ) (right_ne_zero_of_mul hR)).symm
  have hT : (schurBasis ℚ).constr ℚ (colouredTorusKnot P Q l) T =
      HahnSeries.C ((l : ℂ) ^ (Q * weightedDegree μ)) * Φ (adams P T) := by
    conv_rhs => rw [← (schurBasis ℚ).linearCombination_repr T, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_sum, Finset.mul_sum]
    rw [Module.Basis.constr_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [colouredTorusKnot_eq, hcard R (Finsupp.mem_support_iff.1 hR), schurBasis_apply, map_smul,
      map_smul, mul_smul_comm]
  have hA : adams P T = (L.map fun w : ℕ+ => powerSum ℚ (P * w)).prod := by
    rw [hp, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun w _ => adams_powerSum P w)
  rw [derivAt_generatingFunction, ← hp, hT, hA, hd, ← mul_assoc, ← map_mul, prod_map_C_pow_div,
    div_eq_inv_mul]

/-- If the derivatives of the generating series of `W` are, up to one factor `c` for each part,
the values of `G`, its correlators are the cumulants of `G` times the factors. -/
theorem orderedCorrelator_eq_cumulant_of_derivAt (W : YoungDiagram → LaurentSeries ℂ)
    (c : ℕ+ → ℂ) (k : ℕ+ → ℤ) (G : List ℤ → LaurentSeries ℂ) (hG : G [] = 1)
    (hW : ∀ S : List ℕ+, derivAt (S.map fun w : ℕ+ => (w : ℕ) - 1) (generatingFunction W) =
      (S.map fun w => HahnSeries.C (c w)).prod * G (S.map k))
    {h : ℕ} (w₀ : ℕ+) (w : Fin h → ℕ+) :
    orderedCorrelator W (Fin.cons w₀ w) =
      HahnSeries.C (∏ i, c ((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i)) *
        cumulant G (k w₀) (List.ofFn fun i => k (w i)) := by
  have h1 : MvPowerSeries.constantCoeff (generatingFunction W) = 1 := by
    simpa [hG] using hW []
  have hpush : List.ofFn (fun i => (w i : ℕ) - 1) =
      (List.ofFn w).map fun w : ℕ+ => (w : ℕ) - 1 := by
    rw [List.map_ofFn]; rfl
  have hpush' : List.ofFn (fun i => k (w i)) = (List.ofFn w).map k := by
    rw [List.map_ofFn]; rfl
  rw [orderedCorrelator_eq_cumulant _ h1, hpush, cumulant_map (fun w : ℕ+ => (w : ℕ) - 1) _
    (by simpa using h1), hpush', cumulant_map k G hG]
  simp only [hW]
  rw [cumulant_mul_prod _ _ (by simpa using hG)]
  congr 1
  rw [map_prod, Fin.prod_univ_succ, List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn]
  simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_def]

/-- **The correlators are the cumulants of the evaluated framed products**, given that
`s_V ↦ q^(f κ_V / 2) dim_q V` takes `∏ p_(m_i)` to their values. -/
theorem orderedCorrelator_colouredTorusKnot {P : ℕ} (Q : ℕ) (l : ℂˣ) (hP : 0 < P)
    (hΦ : ∀ L : List ℕ+, twistedDimension ((Q : ℂ) / P) l
      (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod =
        evalStar l (framedProduct ((Q : ℂ) / P) (L.map fun w : ℕ+ => ((w : ℕ) : ℤ))))
    {h : ℕ} (w₀ : ℕ+) (w : Fin h → ℕ+) :
    orderedCorrelator (colouredTorusKnot P Q l) (Fin.cons w₀ w) =
      HahnSeries.C (∏ i, (l : ℂ) ^ (Q * ((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ)) /
          (((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ) : ℂ)) *
        cumulant (fun L => evalStar l (framedProduct ((Q : ℂ) / P) L)) ((P : ℤ) * (w₀ : ℕ))
          (List.ofFn fun i => (P : ℤ) * (w i : ℕ)) := by
  refine orderedCorrelator_eq_cumulant_of_derivAt _
    (fun x : ℕ+ => (l : ℂ) ^ (Q * x) / ((x : ℕ) : ℂ)) (fun x : ℕ+ => (P : ℤ) * (x : ℕ)) _
    (by simp [framedProduct]) (fun S => ?_) w₀ w
  have := hΦ (S.map fun w => ⟨P, hP⟩ * w)
  have hc : ∀ x : ℕ+, (((⟨P, hP⟩ * x : ℕ+)) : ℕ) = P * x := fun _ => rfl
  simp only [List.map_map, Function.comp_def, hc, Nat.cast_mul] at this
  rw [derivAt_colouredTorusKnot, this]

end Homfly.TorusKnot
