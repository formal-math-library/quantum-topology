import Canon.Lie.HexagonRelations
import Canon.Lemmas.Lie.HexagonTerms

/-!
# The hexagon relations in the tensor powers of `U(g)`

Lemmas on `LieAlgebra.HexagonRelations k g t Φ`, the two hexagon relations for an invertible
series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` and `R = exp(ℏ t / 2)`.

* `LieAlgebra.hexagonRelations_iff`: the relations without inverses of permuted series,
  `(Φ⁻¹)³¹² · (Δ ⊗ id)(R) · Φ⁻¹ = R₁₃ · (Φ⁻¹)¹³² · R₂₃` and
  `Φ²³¹ · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ²¹³ · R₁₂`.
* `LieAlgebra.IsAlgAssociator.hexagonRelations`: an associator of a symmetric tensor, in the
  sense of the identities in the tensor powers of `U(g)`, satisfies the hexagon relations.
* `LieAlgebra.HexagonRelations.coeff_one`: the linearised relations for the coefficient of `ℏ`.
* `LieAlgebra.hexagonRelations_one_of_isLieAbelian` and
  `LieAlgebra.hexagonRelations_single_of_isLieAbelian`: for an abelian Lie algebra the series `1`
  and the series `c ⊗ 1 ⊗ c⁻¹` satisfy the relations.
-/

open scoped TensorProduct

namespace LieAlgebra

open UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The hexagon relations without inverses of permuted series: they hold exactly when
`(Φ⁻¹)³¹² · (Δ ⊗ id)(R) · Φ⁻¹ = R₁₃ · (Φ⁻¹)¹³² · R₂₃` and
`Φ²³¹ · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ²¹³ · R₁₂`, the permutations of the three factors being written
as cabling maps. -/
theorem hexagonRelations_iff {t : g ⊗[k] g}
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
    HexagonRelations k g t Φ ↔
      PowerSeries.map (tensorPowerMap k g
            (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom
            (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
          PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) *
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map (tensorPowerMap k g
            (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
            (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t) ∧
      PowerSeries.map (tensorPowerMap k g
            (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map (tensorPowerMap k g
            (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  rw [← legs_finRotate_symm, ← legs_finRotate, ← legs_swap_one_two, ← legs_swap_zero_one]
  have e1 := Units.eq_val_mul_mul_val_iff
    (Units.map (PowerSeries.map (legs k g (finRotate 3).symm.toEmbedding).toRingHom).toMonoidHom Φ)
    Φ (PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t))
    (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
      PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
        (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t))
  have e2 := Units.eq_val_mul_mul_val_iff
    (Units.map (PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom).toMonoidHom Φ⁻¹)
    Φ⁻¹ (PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t))
    (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t))
  rw [← map_inv, inv_inv] at e2
  rw [← map_inv] at e1
  simp only [Units.coe_map, ← mul_assoc] at e1 e2
  exact ⟨fun h => ⟨e1.1 h.1, e2.1 h.2⟩, fun h => ⟨e1.2 h.1, e2.2 h.2⟩⟩

/-- A series that satisfies the axioms of an associator of `(g, t)` in the tensor powers of
`U(g)`, for a symmetric tensor `t`, satisfies the two hexagon relations with `exp(ℏ t / 2)`. -/
theorem IsAlgAssociator.hexagonRelations {t : g ⊗[k] g} (ht : TensorProduct.comm k g g t = t)
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ)
    (h : IsAlgAssociator k g t Φ) : HexagonRelations k g t Φ := by
  rw [hexagonRelations_iff]
  have hinv : ((Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (tensorPowerMap k g
        (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ :=
    Units.inv_eq_of_mul_eq_one_right h.mul_swap
  refine ⟨?_, h.hexagon⟩
  have hr := hexagon_reverse_of_hexagon ht h.hexagon
  rw [← hinv] at hr
  exact hr

/-- The hexagon relations for the series `1`: `(Δ ⊗ id)(R) = R₁₃ R₂₃` and
`(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem hexagonRelations_one_iff {t : g ⊗[k] g} :
    HexagonRelations k g t 1 ↔
      PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) =
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
            PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t) ∧
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) =
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  constructor
  · rintro ⟨h1, h2⟩
    simpa using And.intro h1 h2
  · rintro ⟨h1, h2⟩
    constructor
    · simpa using h1
    · simpa using h2

/-- The coefficient `φ` of `ℏ` of a series with constant coefficient `1` that satisfies the
hexagon relations satisfies the linearised relations `φ³¹² - φ¹³² + φ = 0` and
`φ²³¹ - φ²¹³ + φ = 0`. -/
theorem HexagonRelations.coeff_one {t : g ⊗[k] g}
    {Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ}
    (h : HexagonRelations k g t Φ)
    (h0 : PowerSeries.constantCoeff
      (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1) :
    legs k g (finRotate 3).symm.toEmbedding (PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) -
        legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding (PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) +
        PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 0 ∧
      legs k g (finRotate 3).toEmbedding (PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) -
        legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding (PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) +
        PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 0 := by
  have hi := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one Φ h0
  have h1 := coeff_one_eq_of_map_expHalf_eq_mul k g t _ _ _ _ _ h0 hi h0 h.comul_left
  have h2 := coeff_one_eq_of_map_expHalf_eq_mul k g t _ _ _ _ _ hi h0 hi h.comul_right
  simp only [PowerSeries.coeff_one_inv_of_constantCoeff_eq_one Φ h0, map_neg,
    comulAt_zero_apply_legPair, comulAt_one_apply_legPair, legs_apply_legPair, smul_add]
    at h1 h2
  constructor
  · have e : (Fin.succAboveEmb (1 : Fin 3)) 0 = 0 ∧ (Fin.succAboveEmb (1 : Fin 3)) 1 = 2 ∧
        (Fin.succEmb 2) 0 = (1 : Fin 3) ∧ (Fin.succEmb 2) 1 = (2 : Fin 3) := by decide
    rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at h1
    rw [← sub_eq_zero.2 h1.symm]
    abel
  · have e : (Fin.succAboveEmb (1 : Fin 3)) 0 = 0 ∧ (Fin.succAboveEmb (1 : Fin 3)) 1 = 2 ∧
        (Fin.castSuccEmb (n := 2)) 0 = (0 : Fin 3) ∧
        (Fin.castSuccEmb (n := 2)) 1 = (1 : Fin 3) := by decide
    rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at h2
    rw [← sub_eq_zero.2 h2]
    abel

/-- For an abelian Lie algebra and any tensor `t`, the series `1` satisfies the hexagon
relations: the legs of `t` commute, so that `(Δ ⊗ id)(R) = R₁₃ R₂₃` and
`(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem hexagonRelations_one_of_isLieAbelian [IsLieAbelian g] (t : g ⊗[k] g) :
    HexagonRelations k g t 1 := by
  rw [hexagonRelations_one_iff]
  constructor
  · rw [map_comulAt_zero_expHalf k g (commute_of_isLieAbelian _ _), map_legs_expHalf,
      map_legs_expHalf]
    rfl
  · rw [map_comulAt_one_expHalf k g (commute_of_isLieAbelian _ _), map_legs_expHalf,
      map_legs_expHalf]
    rfl

/-- The identities of a commutative ring behind the hexagon relations for `c ⊗ 1 ⊗ c⁻¹`. -/
private theorem hexagon_comm_aux {B : Type*} [CommRing B] {a₀ b₀ a₁ b₁ a₂ b₂ : B}
    (h₀ : a₀ * b₀ = 1) (h₁ : a₁ * b₁ = 1) (h₂ : a₂ * b₂ = 1) (r s : B) :
    r * s = a₂ * b₁ * r * (a₁ * b₀) * s * (a₀ * b₂) ∧
      r * s = a₀ * b₁ * r * (a₁ * b₂) * s * (a₂ * b₀) := by
  constructor
  · linear_combination (-(r * s) * (a₁ * b₁) * (a₀ * b₀)) * h₂ + (-(r * s) * (a₀ * b₀)) * h₁ +
      (-(r * s)) * h₀
  · linear_combination (-(r * s) * (a₁ * b₁) * (a₀ * b₀)) * h₂ + (-(r * s) * (a₀ * b₀)) * h₁ +
      (-(r * s)) * h₀

/-- For an abelian Lie algebra, any tensor `t` and any invertible series `c` in `U(g)[[ℏ]]`, the
series `c ⊗ 1 ⊗ c⁻¹` satisfies the hexagon relations. -/
theorem hexagonRelations_single_of_isLieAbelian [IsLieAbelian g] (t : g ⊗[k] g)
    (c : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ) :
    HexagonRelations k g t
      (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0).toRingHom).toMonoidHom c *
        (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2).toRingHom).toMonoidHom
            c)⁻¹) := by
  let _ : CommRing (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :=
    { (inferInstance : Ring (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) with
      mul_comm := fun P Q => (PowerSeries.commute_of_forall_commute_coeff fun _ _ =>
        commute_of_isLieAbelian _ _).eq }
  have hs : ∀ i : Fin 3, PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) i).toRingHom c *
      PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) i).toRingHom
          (c⁻¹ : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ) = 1 := fun i => by
    rw [← map_mul, Units.mul_inv, map_one]
  obtain ⟨h1, h2⟩ := hexagonRelations_one_iff.1 (hexagonRelations_one_of_isLieAbelian t)
  have e : (finRotate 3).symm.toEmbedding 0 = 2 ∧ (finRotate 3).symm.toEmbedding 2 = 1 ∧
      (Equiv.swap (1 : Fin 3) 2).toEmbedding 0 = 0 ∧
      (Equiv.swap (1 : Fin 3) 2).toEmbedding 2 = 1 ∧
      (finRotate 3).toEmbedding 0 = 1 ∧ (finRotate 3).toEmbedding 2 = 0 ∧
      (Equiv.swap (0 : Fin 3) 1).toEmbedding 0 = 1 ∧
      (Equiv.swap (0 : Fin 3) 1).toEmbedding 2 = 2 := by decide
  constructor
  · rw [h1]
    simp only [mul_inv_rev, inv_inv, Units.val_mul, map_mul, Units.coe_map, ← map_inv,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_legs_map_singleAlgHom]
    rw [e.1, e.2.1, e.2.2.1, e.2.2.2.1]
    exact (hexagon_comm_aux (hs 0) (hs 1) (hs 2) _ _).1
  · rw [h2]
    simp only [mul_inv_rev, inv_inv, Units.val_mul, map_mul, Units.coe_map, ← map_inv,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_legs_map_singleAlgHom]
    rw [e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2]
    exact (hexagon_comm_aux (hs 0) (hs 1) (hs 2) _ _).2

end LieAlgebra
