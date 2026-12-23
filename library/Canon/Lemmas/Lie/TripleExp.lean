import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.TripleCocycle

/-!
# The exponential of a triple tensor satisfies the pentagon relation exactly

For elements `a`, `b`, `d` of an abelian Lie algebra `g` over a commutative `ℚ`-algebra `k`, the
series `exp(ℏ a ⊗ b ⊗ d)` of the third tensor power of `U(g)` is invertible, has invariant
coefficients, satisfies the pentagon relation, and is sent to `1` by the counit in the middle
factor.
-/

namespace UniversalEnvelopingAlgebra

universe u v

open scoped TensorProduct

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The series `exp(ℏ c) = ∑ₙ ℏⁿ cⁿ / n!` is the series `exp(ℏ (2 c) / 2)`. -/
theorem mk_inv_factorial_smul_pow_eq_halfExp [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k A]
    (c : A) :
    PowerSeries.mk (fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) • c ^ n) =
      PowerSeries.halfExp k (2 • c) := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_halfExp, smul_pow, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul]
  congr 2
  have h : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp

/-- The series `exp(ℏ c / 2)` is invertible. -/
theorem isUnit_halfExp [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k A] (c : A) :
    IsUnit (PowerSeries.halfExp k c) :=
  ⟨⟨_, _, PowerSeries.halfExp_mul_neg k c, PowerSeries.halfExp_neg_mul k c⟩, rfl⟩

variable {k g} in
/-- Every element of a tensor power of the enveloping algebra of an abelian Lie algebra is
invariant. -/
theorem mem_invariants_of_isLieAbelian [IsLieAbelian g] {m : ℕ}
    (c : ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) : c ∈ invariants k g m := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  exact (commute_of_isLieAbelian _ _).eq

/-- The element `a ⊗ b ⊗ d` is a cocycle:
`(a ⊗ b ⊗ d)₂₃₄ + (id ⊗ Δ ⊗ id)(a ⊗ b ⊗ d) + (a ⊗ b ⊗ d)₁₂₃ =
  (id ⊗ id ⊗ Δ)(a ⊗ b ⊗ d) + (Δ ⊗ id ⊗ id)(a ⊗ b ⊗ d)`. -/
theorem cocycle_triple (a b d : g) :
    legs k g (Fin.succEmb 3) (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) +
        comulAt k g 1 (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) +
        legs k g Fin.castSuccEmb (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) =
      comulAt k g 2 (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) +
        comulAt k g 0 (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) := by
  have e10 : comulAt k g (1 : Fin 3) (legι k g 3 0 a) = legι k g 4 0 a := by
    rw [comulAt_legι_of_filter k g 1 0 a {0} (by decide), Finset.sum_singleton]
  have e11 : comulAt k g (1 : Fin 3) (legι k g 3 1 b) = legι k g 4 1 b + legι k g 4 2 b := by
    rw [comulAt_legι_of_filter k g 1 1 b {1, 2} (by decide), Finset.sum_pair (by decide)]
  have e12 : comulAt k g (1 : Fin 3) (legι k g 3 2 d) = legι k g 4 3 d := by
    rw [comulAt_legι_of_filter k g 1 2 d {3} (by decide), Finset.sum_singleton]
  have e20 : comulAt k g (2 : Fin 3) (legι k g 3 0 a) = legι k g 4 0 a := by
    rw [comulAt_legι_of_filter k g 2 0 a {0} (by decide), Finset.sum_singleton]
  have e21 : comulAt k g (2 : Fin 3) (legι k g 3 1 b) = legι k g 4 1 b := by
    rw [comulAt_legι_of_filter k g 2 1 b {1} (by decide), Finset.sum_singleton]
  have e22 : comulAt k g (2 : Fin 3) (legι k g 3 2 d) = legι k g 4 2 d + legι k g 4 3 d := by
    rw [comulAt_legι_of_filter k g 2 2 d {2, 3} (by decide), Finset.sum_pair (by decide)]
  have e00 : comulAt k g (0 : Fin 3) (legι k g 3 0 a) = legι k g 4 0 a + legι k g 4 1 a := by
    rw [comulAt_legι_of_filter k g 0 0 a {0, 1} (by decide), Finset.sum_pair (by decide)]
  have e01 : comulAt k g (0 : Fin 3) (legι k g 3 1 b) = legι k g 4 2 b := by
    rw [comulAt_legι_of_filter k g 0 1 b {2} (by decide), Finset.sum_singleton]
  have e02 : comulAt k g (0 : Fin 3) (legι k g 3 2 d) = legι k g 4 3 d := by
    rw [comulAt_legι_of_filter k g 0 2 d {3} (by decide), Finset.sum_singleton]
  simp only [map_mul, legs_apply_legι, e10, e11, e12, e20, e21, e22, e00, e01, e02]
  change legι k g 4 1 a * legι k g 4 2 b * legι k g 4 3 d +
      legι k g 4 0 a * (legι k g 4 1 b + legι k g 4 2 b) * legι k g 4 3 d +
      legι k g 4 0 a * legι k g 4 1 b * legι k g 4 2 d =
    legι k g 4 0 a * legι k g 4 1 b * (legι k g 4 2 d + legι k g 4 3 d) +
      (legι k g 4 0 a + legι k g 4 1 a) * legι k g 4 2 b * legι k g 4 3 d
  simp only [mul_add, add_mul]
  abel

/-- The series `exp(ℏ a ⊗ b ⊗ d)` of an abelian Lie algebra is invertible. -/
theorem isUnit_exp_triple [Algebra ℚ k] (a b d : g) :
    IsUnit (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
      (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) := by
  rw [mk_inv_factorial_smul_pow_eq_halfExp]
  exact isUnit_halfExp k _

/-- The coefficients of the series `exp(ℏ a ⊗ b ⊗ d)` of an abelian Lie algebra are
invariant. -/
theorem coeff_exp_triple_mem_invariants [Algebra ℚ k] [IsLieAbelian g] (a b d : g) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
      (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) ∈ invariants k g 3 :=
  mem_invariants_of_isLieAbelian _

/-- The pentagon relation for the series `exp(ℏ a ⊗ b ⊗ d)` of an abelian Lie algebra: the
exponent is a cocycle, and the tensor powers of `U(g)` are commutative. -/
theorem pentagon_exp_triple [Algebra ℚ k] [IsLieAbelian g] (a b d : g) :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom
        (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
          (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) *
      PowerSeries.map (comulAt k g 1).toRingHom
        (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
          (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
        (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
          (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) =
    PowerSeries.map (comulAt k g 2).toRingHom
        (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
          (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) *
      PowerSeries.map (comulAt k g 0).toRingHom
        (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
          (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) := by
  rw [mk_inv_factorial_smul_pow_eq_halfExp, PowerSeries.map_halfExp, PowerSeries.map_halfExp,
    PowerSeries.map_halfExp, PowerSeries.map_halfExp, PowerSeries.map_halfExp,
    ← PowerSeries.halfExp_add k (commute_of_isLieAbelian _ _),
    ← PowerSeries.halfExp_add k (commute_of_isLieAbelian _ _),
    ← PowerSeries.halfExp_add k (commute_of_isLieAbelian _ _)]
  congr 1
  simp only [map_nsmul]
  rw [← nsmul_add, ← nsmul_add, ← nsmul_add, cocycle_triple]

/-- The counit in the middle factor sends the series `exp(ℏ a ⊗ b ⊗ d)` to `1`. -/
theorem map_counitAt_exp_triple [Algebra ℚ k] (a b d : g) :
    PowerSeries.map (counitAt k g 1).toRingHom
      (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
        (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) = 1 := by
  have e : counitAt k g (1 : Fin 3) (legι k g 3 1 b) = 0 := by
    rw [counitAt, tensorPowerMap_apply_legι]
    have h : (Finset.univ.filter fun i : Fin 2 => some ((1 : Fin 3).succAbove i) = some 1) =
        ∅ := by decide
    rw [h, Finset.sum_empty]
  rw [mk_inv_factorial_smul_pow_eq_halfExp, PowerSeries.map_halfExp, map_nsmul, map_mul, map_mul,
    e, mul_zero, zero_mul, nsmul_zero, PowerSeries.halfExp_zero]

end UniversalEnvelopingAlgebra
