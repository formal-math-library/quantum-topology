import Canon.Lemmas.DrinfeldCategory.AssociatorTwistCounit
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistPentagon
import Canon.Lemmas.DrinfeldCategory.HexagonCounit
import Canon.Lemmas.DrinfeldCategory.HexagonTwist
import Canon.Lemmas.DrinfeldCategory.QuasitriangularTwist
import Canon.Lemmas.DrinfeldCategory.RSymmetrize
import Canon.Lemmas.Lie.HexagonRelations
import Canon.Lie.InvariantTensor
import Canon.Published2.EnvelopingAssociator.QuasitriangularPair

/-!
# Lemmas on quasitriangular pairs `(R, Φ)` on `U(g)[[ℏ]]`

* `hexagon_left_iff_mul`, `hexagon_right_iff_mul`: the hexagon relations without inverses of
  permuted series.
* `hexagon_left_iff_hexagon_right`: the first hexagon relation for `(R, Φ)` is the second one for
  `(R₂₁⁻¹, Φ)`.
* `IsQuasitriangularPair.map_counitAt_eq_one`, `IsQuasitriangularPair.map_counitAt_rMatrix`: the
  counit applied in any factor sends `Φ` and `R` to `1`.
* `isQuasitriangularPair_expHalf_iff`: for a symmetric invariant tensor `t` and
  `R = exp(ℏ t / 2)`, the series `Φ` are the associators of `(g, t)` in the sense of
  `LieAlgebra.IsAlgAssociator`.
* `IsQuasitriangularPair.twist`: the twist of a pair by an invariant series is a pair.
* `isQuasitriangularPair_one_one`, `exists_isQuasitriangularPair_one`: the undeformed pair
  `(1, 1)`, and its twists with R-matrix `1`.
-/

namespace Published2.EnvelopingAssociator

open scoped TensorProduct

open UniversalEnvelopingAlgebra LieAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The first hexagon relation without inverses of permuted series:
`(Φ⁻¹)³¹² · (Δ ⊗ id)(R) · Φ⁻¹ = R₁₃ · (Φ⁻¹)¹³² · R₂₃`. -/
theorem hexagon_left_iff_mul (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
    PowerSeries.map (comulAt k g (0 : Fin 2)).toRingHom R =
      PowerSeries.map (legs k g (finRotate 3).symm.toEmbedding).toRingHom Φ *
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R * Φ ↔
    PowerSeries.map (tensorPowerMap k g
          (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (comulAt k g 0).toRingHom R *
        (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (tensorPowerMap k g
          (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R := by
  rw [← legs_finRotate_symm, ← legs_swap_one_two]
  have e1 := Units.eq_val_mul_mul_val_iff
    (Units.map (PowerSeries.map (legs k g (finRotate 3).symm.toEmbedding).toRingHom).toMonoidHom Φ)
    Φ (PowerSeries.map (comulAt k g 0).toRingHom R)
    (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
      PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
        (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R)
  rw [← map_inv] at e1
  simp only [Units.coe_map, ← mul_assoc] at e1
  exact e1

/-- The second hexagon relation without inverses:
`Φ²³¹ · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ²¹³ · R₁₂`. -/
theorem hexagon_right_iff_mul (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
    PowerSeries.map (comulAt k g (1 : Fin 2)).toRingHom R =
      PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R *
        (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) ↔
    PowerSeries.map (tensorPowerMap k g
          (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom R * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (tensorPowerMap k g
          (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R := by
  rw [← legs_finRotate, ← legs_swap_zero_one]
  have e2 := Units.eq_val_mul_mul_val_iff
    (Units.map (PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom).toMonoidHom Φ⁻¹)
    Φ⁻¹ (PowerSeries.map (comulAt k g 1).toRingHom R)
    (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R)
  rw [← map_inv, inv_inv] at e2
  simp only [Units.coe_map, ← mul_assoc] at e2
  exact e2

/-- Two products of three units agree exactly when the products of their inverses, in the
opposite order, do. -/
private theorem val_mul_mul_eq_iff_inv {M : Type*} [Monoid M] (a b c d e f : Mˣ) :
    (a : M) * b * c = d * e * f ↔
      ((c⁻¹ : Mˣ) : M) * (b⁻¹ : Mˣ) * (a⁻¹ : Mˣ) = (f⁻¹ : Mˣ) * (e⁻¹ : Mˣ) * (d⁻¹ : Mˣ) := by
  norm_cast
  constructor
  · intro h
    simpa [mul_assoc] using congrArg (·⁻¹) h
  · intro h
    simpa [mul_assoc] using congrArg (·⁻¹) h

/-- The first hexagon relation for an invertible series `R` is the second one for the series
`R₂₁⁻¹`: both, without inverses of permuted series. -/
theorem hexagon_left_iff_hexagon_right
    (R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
    PowerSeries.map (tensorPowerMap k g
          (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (comulAt k g 0).toRingHom
          (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom
          (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (tensorPowerMap k g
          (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ↔
    PowerSeries.map (tensorPowerMap k g
          (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom
          (PowerSeries.map (tensorPowerMap k g
            (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
            (R⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)) * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom
          (PowerSeries.map (tensorPowerMap k g
            (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
            (R⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)) *
        PowerSeries.map (tensorPowerMap k g
          (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          (PowerSeries.map (tensorPowerMap k g
            (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
            (R⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)) := by
  rw [comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two, comulAt_zero_two,
    legs_succEmb_two]
  simp only [← pull_fin k g]
  have inj : Function.Injective
      (PowerSeries.map (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom) :=
    Function.LeftInverse.injective (g := PowerSeries.map
      (pull k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom)
      (fun P => map_pull_map_pull_eq_self k g _ _ (by decide) P)
  have e1 := map_pull_map_pull_eq k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))
    (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
    (![some 1, some 0] : Fin 2 → Option (Fin 2))
    (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) (by decide)
    (R⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
  have e2 := map_pull_map_pull_eq_self k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))
    (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) (by decide)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
  have e3 := map_pull_map_pull_eq k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))
    (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
    (![some 1, some 0] : Fin 2 → Option (Fin 2))
    (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) (by decide)
    (R⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
  have e4 : PowerSeries.map
        (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
        (PowerSeries.map
          (pull k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) =
      PowerSeries.map (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
        (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) := by
    rw [map_pull_map_pull]
    exact congrArg (fun f => PowerSeries.map (pull k g f).toRingHom _) (funext (by decide))
  have e5 := map_pull_map_pull_eq k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
    (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
    (![some 1, some 0] : Fin 2 → Option (Fin 2))
    (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) (by decide)
    (R⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
  rw [← e1, ← e3, ← e4, ← e5]
  nth_rewrite 2 [← e2]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, inj.eq_iff]
  have h := val_mul_mul_eq_iff_inv
    (Units.map (PowerSeries.map
      (pull k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom).toMonoidHom Φ⁻¹)
    (Units.map (PowerSeries.map
      (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom).toMonoidHom R)
    Φ⁻¹
    (Units.map (PowerSeries.map
      (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom).toMonoidHom R)
    (Units.map (PowerSeries.map
      (pull k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom).toMonoidHom Φ⁻¹)
    (Units.map (PowerSeries.map
      (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom).toMonoidHom R)
  simp only [← map_inv, inv_inv, Units.coe_map] at h
  exact h

namespace IsQuasitriangularPair

variable {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
  {Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ}

/-- The R-matrix of a quasitriangular pair is an invertible series. -/
theorem exists_unit_eq (h : IsQuasitriangularPair k g R Φ) :
    ∃ u : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (u : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = R := by
  have hu : IsUnit R := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h.coeff_zero_rMatrix]
    exact isUnit_one
  exact ⟨hu.unit, rfl⟩

/-- The counit applied in any factor sends the associator of a quasitriangular pair to `1`. -/
theorem map_counitAt_eq_one (h : IsQuasitriangularPair k g R Φ) (i : Fin 3) :
    PowerSeries.map (counitAt k g i).toRingHom
      (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1 := by
  fin_cases i
  · exact map_counitAt_zero_of_pentagon Φ.isUnit h.counit h.pentagon
  · exact h.counit
  · exact map_counitAt_two_of_pentagon Φ.isUnit h.counit h.pentagon

/-- The counit applied in either factor sends the R-matrix of a quasitriangular pair to `1`. -/
theorem map_counitAt_rMatrix (h : IsQuasitriangularPair k g R Φ) (i : Fin 2) :
    PowerSeries.map (counitAt k g i).toRingHom R = 1 := by
  obtain ⟨u, rfl⟩ := h.exists_unit_eq
  have h1 := map_counitAt_one_of_hexagon u.mul_inv h.map_counitAt_eq_one
    ((hexagon_right_iff_mul _ Φ).1 h.hexagon_right)
  fin_cases i
  · have h2 := map_counitAt_one_of_hexagon (R' := PowerSeries.map (tensorPowerMap k g
        (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom u)
      (by rw [← map_mul, Units.inv_mul, map_one]) h.map_counitAt_eq_one
      ((hexagon_left_iff_hexagon_right u Φ).1 ((hexagon_left_iff_mul _ Φ).1 h.hexagon_left))
    rw [map_counitAt_map_swap, show Fin.rev (1 : Fin 2) = 0 from rfl] at h2
    have h3 := congrArg (PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom) u.mul_inv
    rwa [map_mul, map_one, h2, mul_one] at h3
  · exact h1

/-- The twist of a quasitriangular pair `(R, Φ)` by an invertible invariant series `G` with
constant term `1` that the counits send to `1` is the quasitriangular pair of
`G₂₁ · R · G⁻¹` and `G₂₃ · (id ⊗ Δ)(G) · Φ · (Δ ⊗ id)(G)⁻¹ · G₁₂⁻¹`. -/
theorem twist (h : IsQuasitriangularPair k g R Φ)
    (G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hG : ∀ n, PowerSeries.coeff n
      (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (hG0 : PowerSeries.coeff 0
      (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hGε : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (Φ' : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ)
    (hΦ' : (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) =
      twistedAssociator k g G⁻¹ Φ) :
    IsQuasitriangularPair k g
      (PowerSeries.map (tensorPowerMap k g
          (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * R *
        ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) Φ' := by
  obtain ⟨u, rfl⟩ := h.exists_unit_eq
  have hsw : ∀ {X : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)},
      (∀ d, PowerSeries.coeff d X ∈ invariants k g 2) → ∀ d, PowerSeries.coeff d
        (PowerSeries.map (tensorPowerMap k g
          (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom X) ∈ invariants k g 2 :=
    fun hX d => by
      rw [← pull_fin]
      exact coeff_map_pull_mem_invariantsOn k g _ hX d
  have hu' := coeff_inv_mem_invariantsOn k g h.invariant_rMatrix
  have h1 := hexagon_twistedAssociator_of_invariant G hG h.invariant_rMatrix
    ((hexagon_right_iff_mul _ Φ).1 h.hexagon_right)
  have h2 := hexagon_twistedAssociator_of_invariant G hG (hsw hu')
    ((hexagon_left_iff_hexagon_right u Φ).1 ((hexagon_left_iff_mul _ Φ).1 h.hexagon_left))
  -- the twisted R-matrix as an invertible series
  obtain ⟨w, hw⟩ : ∃ w : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      w = Units.map (PowerSeries.map (tensorPowerMap k g
        (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom).toMonoidHom G * u * G⁻¹ :=
    ⟨_, rfl⟩
  have hw1 : (w : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (tensorPowerMap k g
          (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * u *
        ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    rw [hw]
    rfl
  have hw2 : PowerSeries.map (tensorPowerMap k g
        (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        ((w⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (tensorPowerMap k g
          (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (tensorPowerMap k g
          (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((u⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    rw [hw, mul_inv_rev, mul_inv_rev, inv_inv, ← map_inv, Units.val_mul, Units.val_mul, map_mul,
      map_mul, ← mul_assoc]
    exact congrArg _ (map_swap_map_swap k g _)
  have hG0' := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one G
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0])
  refine
    { coeff_zero_rMatrix := ?_
      invariant_rMatrix := coeff_mul_mem_invariantsOn k g
        (coeff_mul_mem_invariantsOn k g (hsw hG) h.invariant_rMatrix)
        (coeff_inv_mem_invariantsOn k g hG)
      coeff_zero := ?_
      invariant := ?_
      counit := ?_
      pentagon := ?_
      hexagon_left := ?_
      hexagon_right := ?_ }
  · have h0 := h.coeff_zero_rMatrix
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 ⊢
    rw [map_mul, map_mul, h0, hG0', mul_one, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hG0]
    exact map_one _
  · rw [hΦ']
    exact coeff_zero_twistedAssociator k g G hG0 h.coeff_zero
  · rw [hΦ']
    exact coeff_twistedAssociator_mem_invariants k g hG h.invariant
  · rw [hΦ']
    exact map_counitAt_twistedAssociator k g G hGε h.map_counitAt_eq_one 1
  · rw [hΦ']
    exact pentagon_twistedAssociator k g G hG h.invariant h.pentagon
  · rw [← hw1, hexagon_left_iff_mul, hexagon_left_iff_hexagon_right, hΦ', hw2]
    exact h2
  · rw [hexagon_right_iff_mul, hΦ']
    exact h1

end IsQuasitriangularPair

/-- For a symmetric invariant tensor `t` over a commutative `ℚ`-algebra and `R = exp(ℏ t / 2)`,
the associators of the quasitriangular pairs `(R, Φ)` are the associators of `(g, t)` in the sense
of `LieAlgebra.IsAlgAssociator`; in particular `Φ³²¹ = Φ⁻¹` for them. -/
theorem isQuasitriangularPair_expHalf_iff [Algebra ℚ k] {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t)
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
    IsQuasitriangularPair k g (expHalf k g t) Φ ↔ IsAlgAssociator k g t Φ := by
  constructor
  · intro h
    have h1 := (hexagon_right_iff_mul _ Φ).1 h.hexagon_right
    have h2 := eq_map_swap_of_hexagons ht.1 h.coeff_zero Φ.mul_inv Φ.inv_mul h1
      ((hexagon_left_iff_mul _ Φ).1 h.hexagon_left)
    exact
      { invariant := h.invariant
        coeff_zero := h.coeff_zero
        counit := h.map_counitAt_eq_one
        mul_swap := by rw [← h2, Units.mul_inv]
        swap_mul := by rw [← h2, Units.inv_mul]
        pentagon := h.pentagon
        hexagon := h1 }
  · intro h
    have h1 := h.hexagonRelations ht.1
    exact
      { coeff_zero_rMatrix := coeff_zero_expHalf k g t
        invariant_rMatrix := coeff_expHalf_mem_invariants k g ht.2
        coeff_zero := h.coeff_zero
        invariant := h.invariant
        counit := h.counit 1
        pentagon := h.pentagon
        hexagon_left := h1.comul_left
        hexagon_right := h1.comul_right }

variable (k g) in
/-- The series `R = 1` and `Φ = 1` form a quasitriangular pair: the undeformed `U(g)[[ℏ]]`. -/
theorem isQuasitriangularPair_one_one : IsQuasitriangularPair k g 1 1 where
  coeff_zero_rMatrix := by rw [PowerSeries.coeff_one, if_pos rfl]
  invariant_rMatrix := fun n => by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  coeff_zero := by rw [Units.val_one, PowerSeries.coeff_one, if_pos rfl]
  invariant := fun n => by
    rw [Units.val_one, PowerSeries.coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  counit := by rw [Units.val_one, map_one]
  pentagon := by simp
  hexagon_left := by simp
  hexagon_right := by simp

/-- For a symmetric invariant element `f` of `U(g)^{⊗ 2}` that the counits kill there is a
quasitriangular pair `(1, Φ)` with `Φ = 1 + ℏ φ + ⋯` and
`φ = 1 ⊗ f - (Δ ⊗ id)(f) + (id ⊗ Δ)(f) - f ⊗ 1`: the twist of the pair `(1, 1)` by `1 + ℏ f`. -/
theorem exists_isQuasitriangularPair_one {f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    (hf : f ∈ invariants k g 2) (hs : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding f = f)
    (hε : ∀ i : Fin 2, counitAt k g i f = 0) :
    ∃ Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ,
      IsQuasitriangularPair k g 1 Φ ∧
        PowerSeries.coeff 1
            (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) =
          legs k g (Fin.succEmb 2) f - comulAt k g (0 : Fin 2) f + comulAt k g (1 : Fin 2) f -
            legs k g Fin.castSuccEmb f := by
  have hp : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) :=
    legs_eq_pull k g _ _ (by decide)
  rw [hp] at hs
  have hG0 := PowerSeries.coeff_zero_oneAddMonomial 0 f
  have hu : IsUnit (twistedAssociator k g (PowerSeries.oneAddMonomial 0 f)⁻¹ 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_twistedAssociator k g _ hG0 (by rw [PowerSeries.coeff_one, if_pos rfl])]
    exact isUnit_one
  have h := (isQuasitriangularPair_one_one k g).twist (PowerSeries.oneAddMonomial 0 f) ?_ hG0 ?_
    hu.unit hu.unit_spec
  · refine ⟨hu.unit, ?_, ?_⟩
    · rwa [PowerSeries.map_oneAddMonomial, mul_one,
        show (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom f = f
          from hs, Units.mul_inv] at h
    · have h0 := PowerSeries.coeff_zero_oneAddMonomial 0 f
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
      have h0' := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one _ h0
      rw [hu.unit_spec, twistedAssociator_inv, PowerSeries.coeff_one_mul_mul_mul_mul
        (PowerSeries.constantCoeff_map_eq_one _ h0) (PowerSeries.constantCoeff_map_eq_one _ h0)
        (map_one _) (PowerSeries.constantCoeff_map_eq_one _ h0')
        (PowerSeries.constantCoeff_map_eq_one _ h0')]
      simp only [PowerSeries.coeff_map]
      have c1 : PowerSeries.coeff 1 ((PowerSeries.oneAddMonomial 0 f :
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = f :=
        PowerSeries.coeff_succ_oneAddMonomial 0 f
      have c2 : PowerSeries.coeff 1 (((PowerSeries.oneAddMonomial 0 f)⁻¹ :
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = -f :=
        PowerSeries.coeff_succ_inv_oneAddMonomial 0 f
      rw [c1, c2, PowerSeries.coeff_one, if_neg one_ne_zero, map_neg, map_neg]
      change legs k g (Fin.succEmb 2) f + comulAt k g (1 : Fin 2) f + 0 +
        -comulAt k g (0 : Fin 2) f + -legs k g Fin.castSuccEmb f = _
      abel
  · intro n
    rw [PowerSeries.val_oneAddMonomial, map_add, PowerSeries.coeff_one, PowerSeries.coeff_monomial]
    refine Subalgebra.add_mem _ ?_ ?_
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · split_ifs
      · exact hf
      · exact Subalgebra.zero_mem _
  · intro i
    rw [PowerSeries.map_oneAddMonomial, PowerSeries.val_oneAddMonomial,
      show (counitAt k g i).toRingHom f = 0 from hε i, map_zero, add_zero]

end Published2.EnvelopingAssociator
