/-
The framed vertex with one leg for large framing.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.FactorizationSeries
import Canon.Lemmas.TopologicalVertex.OneLeg.ChernVanishing

/-!
# Large framing

The framed products at the framing `F` are those at the framing `1` after `ħ ↦ F ħ`.  For large `F`
the values `-1 / ς(k)` of the power sums are small against that of `p_1`, so a coefficient of a
connected part is a power of `F` times a polynomial in `1 / F` whose constant term belongs to the
series of factorisations.

## Main definitions

* `GromovWitten.dilate`: the substitution `ħ ↦ c ħ`.

## Main results

* `GromovWitten.map_dilate_gPos`: the substitution in the framed products.
* `GromovWitten.exists_coeff_evalScaled_cumulant`: the connected parts at large framing.
-/

noncomputable section

open MvPolynomial SymmetricFunction Homfly.TorusKnot

namespace GromovWitten

/-- The substitution `ħ ↦ c ħ` in Laurent series. -/
def dilate (c : ℂˣ) : LaurentSeries ℂ →+* LaurentSeries ℂ where
  toFun x :=
    { coeff := fun n => (c : ℂ) ^ n * x.coeff n
      isPWO_support' := x.isPWO_support.mono fun n hn h => hn (by simp [h]) }
  map_one' := by
    ext n
    by_cases h : n = 0 <;> simp [HahnSeries.coeff_one, h]
  map_zero' := by
    ext n
    simp
  map_add' x y := by
    ext n
    simp [mul_add]
  map_mul' x y := by
    ext n
    rw [HahnSeries.coeff_mul]
    simp only [HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (Finset.ext fun ij => ?_) fun ij hij => ?_
    · simp [zpow_ne_zero]
    · rw [← (Finset.mem_antidiagonal.1 hij).2.2, zpow_add₀ c.ne_zero]
      ring

/-- The coefficients after the substitution. -/
theorem coeff_dilate (c : ℂˣ) (x : LaurentSeries ℂ) (n : ℤ) :
    (dilate c x).coeff n = (c : ℂ) ^ n * x.coeff n := rfl

/-- The substitution in `ς(a)`. -/
theorem dilate_varsigma (c : ℂˣ) (a : ℂ) : dilate c (varsigma a) = varsigma (c * a) := by
  have h : ∀ a, dilate c (expPow a) = expPow (c * a) := fun a => by
    ext n
    rw [coeff_dilate]
    rcases lt_or_ge n 0 with hn | hn
    · rw [expPow, expPow, HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, mul_zero] <;>
      · rintro ⟨j, hj⟩
        simp at hj
        omega
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeff_expPow, coeff_expPow, zpow_natCast, mul_pow]
      ring
  rw [varsigma, varsigma, map_sub, h, h, mul_neg, mul_smul_comm]

/-- The substitution in a shift. -/
theorem map_dilate_shift (c : ℂˣ) (a : ℂ) (H : MvPolynomial ℕ (LaurentSeries ℂ)) :
    (shift a H).map (map (dilate c)) = shift (c * a) (map (dilate c) H) := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [shift]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p j hp =>
    have hX : (shift a (X j)).map (map (dilate c)) = shift (c * a) (X j) := by
      simp only [shift, eval₂Hom_X', Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_X, map_C, dilate_varsigma, mul_left_comm]
    rw [(shift a).map_mul, Polynomial.map_mul, hp, hX, (map (dilate c)).map_mul, map_X,
      (shift (c * a)).map_mul]

/-- The substitution in a vertex operator. -/
theorem map_dilate_vertexOp (c : ℂˣ) (a : ℂ) (m : ℤ) (H : MvPolynomial ℕ (LaurentSeries ℂ)) :
    map (dilate c) (vertexOp a m H) = vertexOp (c * a) m (map (dilate c) H) := by
  have hv : ∀ n, map (dilate c) (vertexCoeffInt a n) = vertexCoeffInt (c * a) n := fun n => by
    rw [vertexCoeffInt, vertexCoeffInt]
    split_ifs
    · rw [vertexCoeff, vertexCoeff, ringHom_completeOfPowerSum
        (K := MvPolynomial ℕ (LaurentSeries ℂ)) (L := MvPolynomial ℕ (LaurentSeries ℂ))
        (map (dilate c))]
      refine completeOfPowerSum_congr (fun k _ => ?_) _
      simp [dilate_varsigma, mul_left_comm]
    · exact map_zero _
  show map (dilate c) (contract a m (shift a H)) =
    contract (c * a) m (shift (c * a) (map (dilate c) H))
  rw [← map_dilate_shift]
  induction shift a H using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial j x =>
    rw [Polynomial.map_monomial]
    show map (dilate c) (Polynomial.sum _ _) = Polynomial.sum _ _
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp),
      map_mul, hv]

/-- The framed products at the framing `c` are those at the framing `1` after `ħ ↦ c ħ`. -/
theorem map_dilate_gPos (c : ℂˣ) (K : List ℕ+) : map (dilate c) (gPos 1 K) = gPos c K := by
  induction K with
  | nil => exact map_one _
  | cons k K ih =>
    simp only [gPos, toInts, List.map_cons, framedProduct_cons, map_mul, map_C, map_inv₀,
      dilate_varsigma, map_dilate_vertexOp, one_mul] at ih ⊢
    rw [ih]

/-- The value of `p_(j+1)` in the inverse framing, over the framing to the power `j + 1`. -/
def inverseValue (j : ℕ) : LaurentSeries (Polynomial ℂ) :=
  -(HahnSeries.single (-1) (Polynomial.C ((j + 1 : ℕ) : ℂ)⁻¹ * Polynomial.X ^ j) *
    HahnSeries.ofPowerSeries ℤ _ (invSinh (((j + 1 : ℕ) : Polynomial ℂ) * Polynomial.X)))

/-- The value at a parameter. -/
theorem laurentMap_inverseValue (s : ℂ) (j : ℕ) :
    laurentMap (Polynomial.evalRingHom s) (inverseValue j) =
      -(HahnSeries.single (-1) (((j + 1 : ℕ) : ℂ)⁻¹ * s ^ j) *
        HahnSeries.ofPowerSeries ℤ _ (invSinh (((j + 1 : ℕ) : ℂ) * s))) := by
  have h : ∀ c : Polynomial ℂ, laurentMap (Polynomial.evalRingHom s) (HahnSeries.single (-1) c) =
      HahnSeries.single (-1) (c.eval s) := fun c => by
    ext n
    show (Polynomial.evalRingHom s) ((HahnSeries.single (-1) c).coeff n) = _
    by_cases hn : n = -1 <;> simp [hn]
  rw [inverseValue, map_neg, map_mul, laurentMap_ofPowerSeries_invSinh, h]
  simp

/-- The value at a framing. -/
theorem laurentMap_inverseValue_of_ne {s : ℂ} (hs : s ≠ 0) (j : ℕ) :
    laurentMap (Polynomial.evalRingHom s) (inverseValue j) =
      HahnSeries.C s ^ (j + 1) * -(varsigma (((j + 1 : ℕ) : ℂ) * s))⁻¹ := by
  have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.succ_ne_zero
  rw [laurentMap_inverseValue, inv_varsigma_eq (mul_ne_zero hj hs), mul_neg, ← mul_assoc, ← map_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
  congr 3
  field_simp
  ring

/-- The value for infinite framing. -/
theorem laurentMap_inverseValue_zero (j : ℕ) :
    laurentMap (Polynomial.evalRingHom 0) (inverseValue j) =
      (-HahnSeries.single (-1) 1) ^ (j + 1) * if j = 0 then 1 else 0 := by
  have h : invSinh (0 : ℂ) = 1 := by
    have h0 : PowerSeries.constantCoeff (sinhSeries (1 : ℚ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sinhSeries, PowerSeries.coeff_mk]
      norm_num
    rw [invSinh, PowerSeries.rescale_zero_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_inv, h0]
    simp
  rw [laurentMap_inverseValue, mul_zero, h, map_one, mul_one]
  split_ifs with hj
  · simp [hj]
  · simp [hj]

/-- The evaluation at the values in the inverse framing, at a parameter. -/
theorem laurentMap_eval_inverseValue (s : ℂ) (G : MvPolynomial ℕ (LaurentSeries ℂ)) :
    laurentMap (Polynomial.evalRingHom s) (eval inverseValue (mapCoeff Polynomial.C G)) =
      eval (fun j => laurentMap (Polynomial.evalRingHom s) (inverseValue j)) G := by
  induction G using MvPolynomial.induction_on with
  | C r =>
    rw [mapCoeff, map_C, eval_C, eval_C, laurentMap_laurentMap]
    ext n
    show (Polynomial.evalRingHom s) (Polynomial.C (r.coeff n)) = _
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul, mapCoeff, map_X, eval_X, eval_X]

/-- **A coefficient of the connected part is a power of the framing times a polynomial in its
inverse**, whose constant term belongs to the series of factorisations. -/
theorem exists_coeff_evalScaled_cumulant (m : ℕ+) (K : List ℕ+) {d : ℕ}
    (hd : (m : ℕ) + (K.map PNat.val).sum = d) (e : ℤ) :
    ∃ Q : Polynomial ℂ,
      (∀ F : ℂ, F ≠ 0 → (evalScaled 1 0 (cumulant (gPos F) m K)).coeff e =
        F ^ (e + d) * Q.eval F⁻¹) ∧
      Q.eval 0 = (-1) ^ d * (cumulant factorizationSeries m K).coeff (e + d) := by
  set G := cumulant (gPos 1) m K with hG
  have hdeg : IsWeightedHomogeneous partWeight G d := hd ▸ isWeightedHomogeneous_cumulant_gPos 1 m K
  have hcoeff : ∀ s : ℂ, ((eval inverseValue (mapCoeff Polynomial.C G)).coeff e).eval s =
      (eval (fun j => laurentMap (Polynomial.evalRingHom s) (inverseValue j)) G).coeff e :=
    fun s => by rw [← laurentMap_eval_inverseValue]; rfl
  refine ⟨(eval inverseValue (mapCoeff Polynomial.C G)).coeff e, fun F hF => ?_, ?_⟩
  · set c : ℂˣ := Units.mk0 F hF
    have hmap : map (dilate c) G = cumulant (gPos F) m K := by
      have h := map_connectedPart (C := MvPolynomial ℕ (LaurentSeries ℂ)) (map (dilate c))
        (fun S => gPos 1 (m :: S)) (gPos 1) rfl K
      simp only [map_dilate_gPos] at h
      exact h
    have hval : evalScaled 1 0 (map (dilate c) G) =
        dilate c (eval (fun j => -(varsigma (((j + 1 : ℕ) : ℂ) * F⁻¹))⁻¹) G) := by
      have hF' : ∀ j : ℕ, (c : ℂ) * (((j + 1 : ℕ) : ℂ) * F⁻¹) = ((j + 1 : ℕ) : ℂ) := fun j => by
        rw [Units.val_mk0]
        field_simp
      rw [eval, map_eval₂Hom, evalScaled, eval_map]
      refine congrArg (fun v => eval₂ (dilate c) v G) (funext fun j => ?_)
      rw [map_neg, map_inv₀, dilate_varsigma, hF']
      simp [div_eq_mul_inv]
    rw [hcoeff, ← hmap, hval, coeff_dilate]
    simp only [laurentMap_inverseValue_of_ne (inv_ne_zero hF)]
    rw [eval_pow_mul hdeg, ← map_pow, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      zpow_add₀ hF, zpow_natCast, inv_pow, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero d hF)]
    rfl
  · rw [hcoeff]
    simp only [laurentMap_inverseValue_zero]
    have hz : (-HahnSeries.single (-1) 1 : LaurentSeries ℂ) ^ d =
        HahnSeries.single (-(d : ℤ)) ((-1) ^ d) := by
      have h1 : -HahnSeries.single (-1 : ℤ) (1 : ℂ) = HahnSeries.single (-1) (-1) := by
        ext n
        by_cases hn : n = -1 <;> simp [hn]
      rw [h1, HahnSeries.single_pow]
      simp
    rw [eval_pow_mul hdeg, ← evalFirst_cumulant, hz, HahnSeries.coeff_single_mul, sub_neg_eq_add]
    rfl

end GromovWitten
