/-
Associators and R-matrices for the usual coproduct of an enveloping algebra.
-/
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Linearised
import Canon.Published2.EnvelopingAssociator.QuasitriangularPair

/-!
# Associators and R-matrices for the usual coproduct

A series `Φ` in `U(g)^{⊗3}[[ℏ]]` is an associator with R-matrix `R` for the usual coproduct of
`U(g)` if both are invariant and satisfy the pentagon and the two hexagon relations. The proofs call
such a pair `Canon.FiniteType.IsHexagonPair` and officially it is
`Published2.EnvelopingAssociator.IsQuasitriangularPair`. The proofs ask for all counits of `Φ` and
`R`, the official version only for the middle counit of `Φ`; the others follow from the relations.

## Main results

* `Published2.Links.EnvelopingAssociator.isHexagonPair_iff`: the two notions agree.
* `Published2.Links.EnvelopingAssociator.isQuasitriangularPair_iff`: the same without the assumption
  that `R` is invertible.
-/

namespace Published2.Links.EnvelopingAssociator

open Canon.FiniteType UniversalEnvelopingAlgebra TopologicallyFree
open Published2.EnvelopingAssociator

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The extension of a map of legs to series is the official one. -/
theorem legMapSeries_eq {m n : ℕ} (f : Fin n → Option (Fin m))
    (u : PowerSeries (EnvelopingPower k g m)) :
    legMapSeries f u = PowerSeries.map (tensorPowerMap k g f).toRingHom u := by
  rw [← legMap_eq_tensorPowerMap]
  rfl

/-- Two maps of legs in succession. -/
theorem legMapSeries_comp {l m n : ℕ} {f : Fin m → Option (Fin n)} {e : Fin l → Option (Fin m)}
    {f' : Fin l → Option (Fin n)} (he : ∀ j, (e j).bind f = f' j)
    (u : PowerSeries (EnvelopingPower k g n)) :
    legMapSeries e (legMapSeries f u) = legMapSeries f' u := by
  rw [legMapSeries_legMapSeries, funext he]

/-- A series that some map of legs sends to one is also sent to one by the maps through it. -/
theorem legMapSeries_eq_one {l m n : ℕ} {u : PowerSeries (EnvelopingPower k g n)}
    {f : Fin m → Option (Fin n)} (h : legMapSeries f u = 1) (e : Fin l → Option (Fin m))
    {f' : Fin l → Option (Fin n)} (he : ∀ j, (e j).bind f = f' j) : legMapSeries f' u = 1 := by
  rw [← legMapSeries_comp he, h, map_one]

variable {R : (PowerSeries (EnvelopingPower k g 2))ˣ} {Φ : (PowerSeries (EnvelopingPower k g 3))ˣ}

/-- In the pentagon relation the counit in the middle factor gives the other counits. -/
theorem counit_of_pentagon (h : legMapSeries ![some 0, some 2] Φ.val = 1)
    (hp : legMapSeries ![none, some 0, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 2, none] Φ.val =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ.val *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ.val) (i : Fin 3) :
    legMapSeries (fun j : Fin 2 => some (i.succAbove j)) Φ.val = 1 := by
  have h₀ : legMapSeries ![none, some 1, some 2] Φ.val = 1 := by
    have key := congrArg (legMapSeries ![some 0, some 2, some 3]) hp
    rw [map_mul, map_mul, map_mul, legMapSeries_comp (f' := ![none, some 1, some 2]) (by decide),
      legMapSeries_comp (f' := some) (by decide),
      legMapSeries_comp (f' := ![some 0, some 2, none]) (by decide),
      legMapSeries_comp (f' := ![some 0, some 2, some 2]) (by decide),
      legMapSeries_comp (f' := some) (by decide), legMapSeries_some,
      legMapSeries_eq_one (f' := ![some 0, some 2, none]) h ![some 0, some 1, none] (by decide),
      legMapSeries_eq_one (f' := ![some 0, some 2, some 2]) h ![some 0, some 1, some 1] (by decide),
      mul_one] at key
    exact (Units.mul_left_inj Φ).1 key
  have h₂ : legMapSeries ![some 0, some 1, none] Φ.val = 1 := by
    have key := congrArg (legMapSeries ![some 0, some 1, some 3]) hp
    rw [map_mul, map_mul, map_mul, legMapSeries_comp (f' := ![none, some 0, some 2]) (by decide),
      legMapSeries_comp (f' := some) (by decide),
      legMapSeries_comp (f' := ![some 0, some 1, none]) (by decide),
      legMapSeries_comp (f' := some) (by decide),
      legMapSeries_comp (f' := ![some 0, some 0, some 2]) (by decide), legMapSeries_some,
      legMapSeries_eq_one (f' := ![none, some 0, some 2]) h ![none, some 0, some 1] (by decide),
      legMapSeries_eq_one (f' := ![some 0, some 0, some 2]) h ![some 0, some 0, some 1] (by decide),
      one_mul] at key
    exact (Units.mul_right_inj Φ).1 key
  fin_cases i
  · exact legMapSeries_eq_one h₀ ![some 1, some 2] (by decide)
  · exact legMapSeries_eq_one h ![some 0, some 1] (by decide)
  · exact legMapSeries_eq_one h₂ ![some 0, some 1] (by decide)

/-- The leg notation of the official library as maps of legs. -/
theorem map_legs_eq {m n : ℕ} (e : Fin m ↪ Fin n) {f : Fin n → Option (Fin m)}
    (hf : ∀ i j, f i = some j ↔ e j = i) (u : PowerSeries (EnvelopingPower k g m)) :
    PowerSeries.map (legs k g e).toRingHom u = legMapSeries f u := by
  rw [legMapSeries_eq, legs_eq_pull k g e f hf]
  rfl

/-- The official coproducts as maps of legs. -/
theorem map_comulAt_eq {n : ℕ} (i : Fin n) {f : Fin (n + 1) → Option (Fin n)}
    (hf : ∀ a, some (i.predAbove a) = f a) (u : PowerSeries (EnvelopingPower k g n)) :
    PowerSeries.map (comulAt k g i).toRingHom u = legMapSeries f u := by
  rw [legMapSeries_eq, comulAt, funext hf]

/-- The first hexagon relation. -/
theorem hexagon_left_iff :
    PowerSeries.map (comulAt k g (0 : Fin 2)).toRingHom R.val =
        PowerSeries.map (legs k g (finRotate 3).symm.toEmbedding).toRingHom Φ.val *
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
          PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom (Φ⁻¹).val *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R.val * Φ.val ↔
      legUnit ![some 0, some 0, some 1] R =
        legUnit ![some 1, some 2, some 0] Φ * legUnit ![some 0, none, some 1] R *
          (legUnit ![some 0, some 2, some 1] Φ)⁻¹ * legUnit ![none, some 0, some 1] R * Φ := by
  rw [map_comulAt_eq (f := ![some 0, some 0, some 1]) 0 (by decide),
    map_legs_eq (f := ![some 1, some 2, some 0]) _ (by decide),
    map_legs_eq (f := ![some 0, none, some 1]) _ (by decide),
    map_legs_eq (f := ![some 0, some 2, some 1]) _ (by decide),
    map_legs_eq (f := ![none, some 0, some 1]) _ (by decide), ← Units.val_inj]
  rfl

/-- The second hexagon relation. -/
theorem hexagon_right_iff :
    PowerSeries.map (comulAt k g (1 : Fin 2)).toRingHom R.val =
        PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom (Φ⁻¹).val *
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
          PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ.val *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R.val * (Φ⁻¹).val ↔
      legMapSeries ![some 2, some 0, some 1] Φ.val * legMapSeries ![some 0, some 1, some 1] R.val *
          Φ.val =
        legMapSeries ![some 0, none, some 1] R.val * legMapSeries ![some 1, some 0, some 2] Φ.val *
          legMapSeries ![some 0, some 1, none] R.val := by
  rw [map_comulAt_eq (f := ![some 0, some 1, some 1]) 1 (by decide),
    map_legs_eq (f := ![some 2, some 0, some 1]) _ (by decide),
    map_legs_eq (f := ![some 0, none, some 1]) _ (by decide),
    map_legs_eq (f := ![some 1, some 0, some 2]) _ (by decide),
    map_legs_eq (f := ![some 0, some 1, none]) _ (by decide), Units.eq_mul_inv_iff_mul_eq,
    mul_assoc (legMapSeries _ (Φ⁻¹).val), mul_assoc (legMapSeries _ (Φ⁻¹).val),
    mul_assoc (legMapSeries _ Φ.val)]
  exact Units.eq_inv_mul_iff_mul_eq (b := legUnit ![some 2, some 0, some 1] Φ)

/-- The hexagon relations give the counits of `R`. -/
theorem counit_of_hexagon
    (hΦ : ∀ i : Fin 3, legMapSeries (fun j : Fin 2 => some (i.succAbove j)) Φ.val = 1)
    (h₁ : legUnit ![some 0, some 0, some 1] R =
      legUnit ![some 1, some 2, some 0] Φ * legUnit ![some 0, none, some 1] R *
        (legUnit ![some 0, some 2, some 1] Φ)⁻¹ * legUnit ![none, some 0, some 1] R * Φ)
    (h₂ : legMapSeries ![some 2, some 0, some 1] Φ.val *
        legMapSeries ![some 0, some 1, some 1] R.val * Φ.val =
      legMapSeries ![some 0, none, some 1] R.val * legMapSeries ![some 1, some 0, some 2] Φ.val *
        legMapSeries ![some 0, some 1, none] R.val) (i : Fin 2) :
    legMapSeries ![some i] R.val = 1 := by
  have e₀ : legMapSeries ![some 0, none] R.val = 1 := by
    have key := congrArg (legMapSeries ![some 0, some 1]) h₂
    rw [map_mul, map_mul, map_mul, map_mul, legMapSeries_comp (f' := ![some 2, some 0]) (by decide),
      legMapSeries_comp (f' := some) (by decide),
      legMapSeries_comp (f' := ![some 0, none]) (by decide),
      legMapSeries_comp (f' := ![some 1, some 0]) (by decide),
      legMapSeries_comp (f' := some) (by decide), legMapSeries_some,
      legMapSeries_eq_one (f' := ![some 2, some 0]) (hΦ 1) ![some 1, some 0] (by decide),
      legMapSeries_eq_one (f' := ![some 0, some 1]) (hΦ 2) ![some 0, some 1] (by decide),
      legMapSeries_eq_one (f' := ![some 1, some 0]) (hΦ 2) ![some 1, some 0] (by decide),
      one_mul, mul_one, mul_one] at key
    exact (Units.mul_left_inj R).1 (key.symm.trans (one_mul _).symm)
  have e₁ : legUnit ![none, some 1] R = 1 := by
    have key := congrArg (legUnit ![some 1, some 2]) h₁
    have hf : ∀ {f : Fin 2 → Option (Fin 3)}, legMapSeries f Φ.val = 1 → legUnit f Φ = 1 :=
      fun h => Units.ext h
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, legUnit_legUnit (f' := some) (by decide),
      legUnit_legUnit (f' := ![some 2, some 0]) (by decide),
      legUnit_legUnit (f' := ![none, some 1]) (by decide),
      legUnit_legUnit (f' := ![some 2, some 1]) (by decide),
      legUnit_legUnit (f' := some) (by decide),
      hf (legMapSeries_eq_one (hΦ 1) ![some 1, some 0] (by decide)),
      hf (legMapSeries_eq_one (hΦ 0) ![some 1, some 0] (by decide)),
      hf (legMapSeries_eq_one (hΦ 0) ![some 0, some 1] (by decide)), one_mul, inv_one, mul_one,
      mul_one] at key
    exact right_eq_mul.1 key
  fin_cases i
  · exact legMapSeries_eq_one e₀ ![some 0] (by decide)
  · exact legMapSeries_eq_one (congrArg Units.val e₁) ![some 1] (by decide)

/-- **Associators with their R-matrices.** The pairs of the proofs, an invertible R-matrix `R` and
an associator `Φ` for the usual coproduct of `U(g)`, are the official ones, for every Lie algebra
over every commutative ring. -/
theorem isHexagonPair_iff : IsHexagonPair R Φ ↔ IsQuasitriangularPair k g R.val Φ := by
  constructor
  · intro h
    exact
      { coeff_zero_rMatrix := h.coeff_zero_rMatrix
        invariant_rMatrix := fun n => isInvariant_iff.1 (h.invariant_rMatrix n)
        coeff_zero := h.coeff_zero
        invariant := fun n => isInvariant_iff.1 (h.invariant n)
        counit := (legMapSeries_eq _ _).symm.trans (h.counit 1)
        pentagon := pentagon_iff.1 h.pentagon
        hexagon_left := hexagon_left_iff.2 h.hexagon_first
        hexagon_right := hexagon_right_iff.2 h.hexagon }
  · intro h
    have hc : legMapSeries (fun j : Fin 2 => some ((1 : Fin 3).succAbove j)) Φ.val = 1 :=
      (legMapSeries_eq _ _).trans h.counit
    have hΦ := counit_of_pentagon (legMapSeries_eq_one hc some (by decide))
      (pentagon_iff.2 h.pentagon)
    exact
      { invariant := fun n => isInvariant_iff.2 (h.invariant n)
        coeff_zero := h.coeff_zero
        counit := hΦ
        pentagon := pentagon_iff.2 h.pentagon
        hexagon := hexagon_right_iff.1 h.hexagon_right
        invariant_rMatrix := fun n => isInvariant_iff.2 (h.invariant_rMatrix n)
        coeff_zero_rMatrix := h.coeff_zero_rMatrix
        counit_rMatrix := counit_of_hexagon hΦ (hexagon_left_iff.1 h.hexagon_left)
          (hexagon_right_iff.1 h.hexagon_right)
        hexagon_first := hexagon_left_iff.1 h.hexagon_left }

/-- Every official R-matrix is invertible, so the official pairs are exactly those of the proofs. -/
theorem isQuasitriangularPair_iff {R : PowerSeries (EnvelopingPower k g 2)} :
    IsQuasitriangularPair k g R Φ ↔
      ∃ U : (PowerSeries (EnvelopingPower k g 2))ˣ, U.val = R ∧ IsHexagonPair U Φ := by
  refine ⟨fun h => ?_, ?_⟩
  · have hR : IsUnit R := PowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h.coeff_zero_rMatrix]
      exact isUnit_one)
    exact ⟨hR.unit, rfl, isHexagonPair_iff.2 h⟩
  · rintro ⟨U, rfl, h⟩
    exact isHexagonPair_iff.1 h

end Published2.Links.EnvelopingAssociator
