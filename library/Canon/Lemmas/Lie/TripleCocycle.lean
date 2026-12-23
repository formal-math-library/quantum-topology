import Canon.Lemmas.Lie.TensorPower

/-!
# A series of the third tensor power that satisfies the pentagon relation exactly

For `ε` in `k` with `ε² = 0` and elements `a`, `b`, `d` of a Lie algebra `g`, the constant series
`1 + ε a ⊗ b ⊗ d` of the third tensor power of `U(g)` is invertible, satisfies the pentagon
relation, and is sent to `1` by the counit in the middle factor; its coefficients are invariant
when `g` is abelian.
-/

namespace UniversalEnvelopingAlgebra

universe u v

open scoped TensorProduct

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- In an algebra over `k`, the element `1 + ε c` is invertible when `ε² = 0`. -/
theorem isUnit_one_add_smul {R : Type*} [Ring R] [Algebra k R] {ε : k} (hε : ε * ε = 0) (c : R) :
    IsUnit (1 + ε • c) := by
  have h1 : (1 + ε • c) * (1 - ε • c) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hε, zero_smul]
    abel
  have h2 : (1 - ε • c) * (1 + ε • c) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hε, zero_smul]
    abel
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

variable {k g}

/-- The product of two elements `1 + ε c`, when `ε² = 0`. -/
theorem one_add_smul_mul_one_add_smul {R : Type*} [Ring R] [Algebra k R] {ε : k}
    (hε : ε * ε = 0) (c c' : R) : (1 + ε • c) * (1 + ε • c') = 1 + ε • (c + c') := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hε, zero_smul,
    smul_add]
  abel

variable (k g)

/-- The coproduct in the factor `i` sends `x` in the factor `j` to the sum of `x` in the factors
`l` that the contraction of `i` and `i + 1` sends to `j`. -/
theorem comulAt_legι_of_filter {n : ℕ} (i j : Fin n) (x : g) (s : Finset (Fin (n + 1)))
    (hs : (Finset.univ.filter fun l : Fin (n + 1) => some (i.predAbove l) = some j) = s) :
    comulAt k g i (legι k g n j x) = ∑ l ∈ s, legι k g (n + 1) l x := by
  rw [comulAt, tensorPowerMap_apply_legι, hs]

/-- The series `1 + ε a ⊗ b ⊗ d` is invertible when `ε² = 0`. -/
theorem isUnit_C_one_add_smul_triple {ε : k} (hε : ε * ε = 0) (a b d : g) :
    IsUnit (PowerSeries.C (1 + ε • (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d)) :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :=
  (isUnit_one_add_smul k hε _).map PowerSeries.C

/-- The coefficients of a constant series over the enveloping algebra of an abelian Lie algebra
are invariant. -/
theorem coeff_C_mem_invariants_of_isLieAbelian [IsLieAbelian g] {m : ℕ}
    (c : ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c) ∈ invariants k g m := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  exact (commute_of_isLieAbelian _ _).eq

/-- The pentagon relation for the series `1 + ε a ⊗ b ⊗ d`, when `ε² = 0`: the element
`a ⊗ b ⊗ d` is a cocycle,
`(a ⊗ b ⊗ d)₂₃₄ + (id ⊗ Δ ⊗ id)(a ⊗ b ⊗ d) + (a ⊗ b ⊗ d)₁₂₃ =
  (id ⊗ id ⊗ Δ)(a ⊗ b ⊗ d) + (Δ ⊗ id ⊗ id)(a ⊗ b ⊗ d)`. -/
theorem pentagon_C_one_add_smul_triple {ε : k} (hε : ε * ε = 0) (a b d : g) :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom
        (PowerSeries.C (1 + ε • (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d))) *
      PowerSeries.map (comulAt k g 1).toRingHom
        (PowerSeries.C (1 + ε • (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d))) *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
        (PowerSeries.C (1 + ε • (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d))) =
    PowerSeries.map (comulAt k g 2).toRingHom
        (PowerSeries.C (1 + ε • (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d))) *
      PowerSeries.map (comulAt k g 0).toRingHom
        (PowerSeries.C (1 + ε • (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d))) := by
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
  rw [PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C,
    PowerSeries.map_C, ← map_mul, ← map_mul, ← map_mul]
  refine congrArg PowerSeries.C ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, map_smul, map_mul,
    legs_apply_legι, e10, e11, e12, e20, e21, e22, e00, e01, e02]
  rw [one_add_smul_mul_one_add_smul hε, one_add_smul_mul_one_add_smul hε,
    one_add_smul_mul_one_add_smul hε]
  refine congrArg (fun z : ⨂[k] (_ : Fin 4), UniversalEnvelopingAlgebra k g => 1 + ε • z) ?_
  change legι k g 4 1 a * legι k g 4 2 b * legι k g 4 3 d +
      legι k g 4 0 a * (legι k g 4 1 b + legι k g 4 2 b) * legι k g 4 3 d +
      legι k g 4 0 a * legι k g 4 1 b * legι k g 4 2 d =
    legι k g 4 0 a * legι k g 4 1 b * (legι k g 4 2 d + legι k g 4 3 d) +
      (legι k g 4 0 a + legι k g 4 1 a) * legι k g 4 2 b * legι k g 4 3 d
  simp only [mul_add, add_mul]
  abel

/-- The counit in the middle factor sends the series `1 + ε a ⊗ b ⊗ d` to `1`. -/
theorem map_counitAt_C_one_add_smul_triple (ε : k) (a b d : g) :
    PowerSeries.map (counitAt k g 1).toRingHom
      (PowerSeries.C (1 + ε • (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d))) = 1 := by
  have e : counitAt k g (1 : Fin 3) (legι k g 3 1 b) = 0 := by
    rw [counitAt, tensorPowerMap_apply_legι]
    have h : (Finset.univ.filter fun i : Fin 2 => some ((1 : Fin 3).succAbove i) = some 1) =
        ∅ := by decide
    rw [h, Finset.sum_empty]
  rw [PowerSeries.map_C, ← map_one PowerSeries.C]
  refine congrArg PowerSeries.C ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, map_smul, map_mul, e,
    mul_zero, zero_mul, smul_zero, add_zero]

end UniversalEnvelopingAlgebra
