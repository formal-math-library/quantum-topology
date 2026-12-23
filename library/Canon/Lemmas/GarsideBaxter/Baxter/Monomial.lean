import Canon.Lemmas.GarsideBaxter.Baxter.PlusSeries

/-!
# Monomials through prefundamental ℓ-weights

The ℓ-weight of `Y_{i,a}` is `[ω_i] Ψ_{i,a q_i⁻¹} / Ψ_{i,a q_i}`. So the ℓ-weight of a monomial
times a high power of the product of the denominators is a constant ℓ-weight times positive
prefundamental ones.

## Main statements

* `GarsideBaxter.Baxter.monomialLWeight_single`
* `GarsideBaxter.Baxter.monomialLWeight_mul_prod`
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel

namespace GarsideBaxter.Baxter

open _root_.QuantumAffine (linearUnit constUnit variableSeries monomialSeries)

/-- The ℓ-weight of a positive prefundamental module at a node, as a power series. -/
theorem prefundamentalLWeight_apply {I : Type} [DecidableEq I] (i j : I) (a : ℂˣ) :
    prefundamentalLWeight i a 1 j =
      ((if i = j then linearUnit a else 1 : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  rcases eq_or_ne i j with rfl | h
  · simp [prefundamentalLWeight]
  · simp [prefundamentalLWeight, Function.update_of_ne h.symm, h]

/-- The ℓ-weight of a negative prefundamental module at a node, as a power series. -/
theorem prefundamentalLWeight_neg_apply {I : Type} [DecidableEq I] (i j : I) (a : ℂˣ) :
    prefundamentalLWeight i a (-1) j =
      ((if i = j then (linearUnit a)⁻¹ else 1 : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  rcases eq_or_ne i j with rfl | h
  · rw [prefundamentalLWeight, Function.update_self, if_neg (by decide), if_pos rfl]
    refine (Units.eq_inv_of_mul_eq_one_left ?_)
    ext (_ | n) <;> simp [sub_mul, mul_assoc, pow_succ']
  · simp [prefundamentalLWeight, Function.update_of_ne h.symm, h]

/-- The two prefundamental ℓ-weights at the same point are inverse to one another. -/
theorem prefundamentalLWeight_mul_neg {I : Type} [DecidableEq I] (i : I) (a : ℂˣ) :
    prefundamentalLWeight i a 1 * prefundamentalLWeight i a (-1) = 1 := by
  funext j
  rw [Pi.mul_apply, prefundamentalLWeight_apply, prefundamentalLWeight_neg_apply, ← Units.val_mul]
  split_ifs <;> simp

/-- In a commutative group `(c l / l')^u (l l')^N = c^u l^(N+u) l'^(N-u)` for `|u| ≤ N`. -/
theorem zpow_mul_pow_mul_pow {G : Type*} [CommGroup G] (c l l' : G) {u : ℤ} {N : ℕ}
    (hu : |u| ≤ N) :
    (c * l * l'⁻¹) ^ u * (l ^ N * l' ^ N) =
      c ^ u * (l ^ ((N : ℤ) + u).toNat * l' ^ ((N : ℤ) - u).toNat) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  simp only [← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ N + u by omega),
    Int.toNat_of_nonneg (show (0 : ℤ) ≤ N - u by omega), mul_zpow, inv_zpow', zpow_sub, zpow_add,
    zpow_neg]
  ac_rfl

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The ℓ-weight of the empty monomial is `1`. -/
theorem monomialLWeight_zero : monomialLWeight C q 0 = 1 := by
  funext i
  simp [monomialLWeight]

/-- The ℓ-weight of a product of monomials is the product of theirs. -/
theorem monomialLWeight_add (m m' : I × ℂˣ →₀ ℤ) :
    monomialLWeight C q (m + m') = monomialLWeight C q m * monomialLWeight C q m' := by
  funext i
  simp [monomialLWeight]

variable [DecidableEq I]

/-- The series at a node of a monomial with variables in `S`. -/
theorem monomialSeries_eq_prod {m : I × ℂˣ →₀ ℤ} {S : Finset (I × ℂˣ)}
    (hS : ∀ x, m x ≠ 0 → x ∈ S) (r : I → ℂˣ) (j : I) :
    (monomialSeries r j m).toMul =
      ∏ x ∈ S, (if x.1 = j then variableSeries (r j) x.2 else 1) ^ m x := by
  classical
  conv_lhs => rw [← Finsupp.sum_single m, Finsupp.sum_of_support_subset m
    (fun x hx => hS x (Finsupp.mem_support_iff.1 hx)) _ fun x _ => Finsupp.single_zero x]
  rw [map_sum, toMul_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [_root_.QuantumAffine.monomialSeries_single, toMul_zsmul, toMul_ofMul]
  split_ifs with h
  · rw [h]
  · rfl

/-- The ℓ-weight of `Y_{i,a}` is `[ω_i] Ψ_{i,a q_i⁻¹} Ψ_{i,a q_i}⁻¹`. -/
theorem monomialLWeight_single (i : I) (a : ℂˣ) :
    monomialLWeight C q (Finsupp.single (i, a) 1) =
      constantLWeight (weightCharacter C q (Pi.single i 1)) *
        prefundamentalLWeight i (a * (qPow C q i)⁻¹) 1 *
          prefundamentalLWeight i (a * qPow C q i) (-1) := by
  classical
  funext j
  rw [Pi.mul_apply, Pi.mul_apply, prefundamentalLWeight_apply, prefundamentalLWeight_neg_apply,
    monomialLWeight, _root_.QuantumAffine.monomialSeries_single, one_zsmul, toMul_ofMul]
  rcases eq_or_ne i j with rfl | h
  · simp [variableSeries, constantLWeight, weightCharacter]
  · simp [constantLWeight, weightCharacter, h]

/-- **Clearing denominators.** For a monomial with variables in `S` and exponents of absolute
value at most `N`, its ℓ-weight times the `N`-th powers of all `Ψ_{i,a q_i^{±1}}`, `(i, a) ∈ S`,
is the constant ℓ-weight of its weight times positive prefundamental ℓ-weights. -/
theorem monomialLWeight_mul_prod {m : I × ℂˣ →₀ ℤ} {S : Finset (I × ℂˣ)} {N : ℕ}
    (hS : ∀ x, m x ≠ 0 → x ∈ S) (hN : ∀ x, |m x| ≤ N) :
    monomialLWeight C q m *
        ∏ x ∈ S, prefundamentalLWeight x.1 (x.2 * (qPow C q x.1)⁻¹) 1 ^ N *
          prefundamentalLWeight x.1 (x.2 * qPow C q x.1) 1 ^ N =
      constantLWeight (weightCharacter C q fun i => ∑ x ∈ S, if x.1 = i then m x else 0) *
        ∏ x ∈ S, prefundamentalLWeight x.1 (x.2 * (qPow C q x.1)⁻¹) 1 ^ ((N : ℤ) + m x).toNat *
          prefundamentalLWeight x.1 (x.2 * qPow C q x.1) 1 ^ ((N : ℤ) - m x).toNat := by
  funext j
  have hc : constantLWeight (weightCharacter C q fun i => ∑ x ∈ S, if x.1 = i then m x else 0) j =
      ((∏ x ∈ S, (if x.1 = j then constUnit (qPow C q j) else 1) ^ m x : (PowerSeries ℂ)ˣ) :
        PowerSeries ℂ) := by
    have hpow : ∀ n : ℤ, constUnit (qPow C q j) ^ n = constUnit (qPow C q j ^ n) := fun n =>
      (map_zpow (Units.map (PowerSeries.C : ℂ →+* PowerSeries ℂ).toMonoidHom) _ n).symm
    rw [constantLWeight, weightCharacter, ← _root_.QuantumAffine.coe_constUnit, ← hpow]
    congr 1
    clear hS
    induction S using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]
      split_ifs <;> simp
  rw [Pi.mul_apply, Pi.mul_apply, Finset.prod_apply, Finset.prod_apply, hc, monomialLWeight,
    monomialSeries_eq_prod hS]
  simp only [Pi.mul_apply, Pi.pow_apply, prefundamentalLWeight_apply, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← Units.coe_prod, ← Finset.prod_mul_distrib]
  refine congrArg Units.val (Finset.prod_congr rfl fun x _ => ?_)
  split_ifs with h
  · rw [h, variableSeries]
    exact zpow_mul_pow_mul_pow _ _ _ (hN x)
  · simp

end GarsideBaxter.Baxter
