import Canon.Lemmas.Links2.Proofs.EnvelopingAssociator.HexagonPair

/-!
# The relations of an associator with one hexagon

For a given R-matrix `R` the proofs ask of an associator `Φ` the pentagon relation and one of the
two hexagon relations.  The official pairs `(R, Φ)` satisfy both, and `R` is invariant with constant
term one.  For a symmetric `R` and an associator whose reversal is its inverse, as for
`R = exp(ℏ t / 2)` and the associators of the sources, one hexagon gives the other.

## Main results

* `Published2.Links.EnvelopingAssociator.isQuasitriangularPair_iff_associatorRelations`: the
  official pairs among those of the proofs.
* `Published2.Links.EnvelopingAssociator.associatorRelations_iff`: the two versions agree for
  symmetric pairs.
-/

namespace Published2.Links.EnvelopingAssociator

open Canon.FiniteType UniversalEnvelopingAlgebra TopologicallyFree
open Published2.EnvelopingAssociator

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {R : (PowerSeries (EnvelopingPower k g 2))ˣ} {Φ : (PowerSeries (EnvelopingPower k g 3))ˣ}

/-- The official pairs are the solutions of the relations of the proofs that also satisfy the first
hexagon relation and whose R-matrix is invariant with constant term one. -/
theorem isQuasitriangularPair_iff_associatorRelations :
    IsQuasitriangularPair k g R.val Φ ↔ AssociatorRelations R.val Φ.val ∧
      PowerSeries.coeff 0 R.val = 1 ∧ (∀ n, PowerSeries.coeff n R.val ∈ invariants k g 2) ∧
      PowerSeries.map (comulAt k g (0 : Fin 2)).toRingHom R.val =
        PowerSeries.map (legs k g (finRotate 3).symm.toEmbedding).toRingHom Φ.val *
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
          PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom (Φ⁻¹).val *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R.val * Φ.val := by
  constructor
  · intro h
    exact ⟨(isHexagonPair_iff.2 h).toAssociatorRelations, h.coeff_zero_rMatrix, h.invariant_rMatrix,
      h.hexagon_left⟩
  · rintro ⟨h, h0, hR, h1⟩
    exact
      { coeff_zero_rMatrix := h0
        invariant_rMatrix := hR
        coeff_zero := h.coeff_zero
        invariant := fun n => isInvariant_iff.1 (h.invariant n)
        counit := (legMapSeries_eq _ _).symm.trans (h.counit 1)
        pentagon := pentagon_iff.1 h.pentagon
        hexagon_left := h1
        hexagon_right := hexagon_right_iff.2 h.hexagon }

/-- **One hexagon relation is enough for symmetric pairs.**  Let `R` be invariant with constant term
one and symmetric, and let the reversal of `Φ` be its inverse.  Then the relations of the proofs are
the official ones. -/
theorem associatorRelations_iff (h0 : PowerSeries.coeff 0 R.val = 1)
    (hR : ∀ n, PowerSeries.coeff n R.val ∈ invariants k g 2)
    (hsymm : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom R.val =
      R.val)
    (hrev : PowerSeries.map (legs k g (Fin.revPerm (n := 3)).toEmbedding).toRingHom Φ.val =
      (Φ⁻¹).val) :
    AssociatorRelations R.val Φ.val ↔ IsQuasitriangularPair k g R.val Φ := by
  refine ⟨fun h => isQuasitriangularPair_iff_associatorRelations.2 ⟨h, h0, hR, ?_⟩,
    fun h => (isQuasitriangularPair_iff_associatorRelations.1 h).1⟩
  rw [map_legs_eq (f := ![some 1, some 0]) _ (by decide)] at hsymm
  rw [map_legs_eq (f := ![some 2, some 1, some 0]) _ (by decide)] at hrev
  have hs : legUnit ![some 1, some 0] R = R := Units.ext hsymm
  have hr : legUnit ![some 2, some 1, some 0] Φ = Φ⁻¹ := Units.ext hrev
  refine hexagon_left_iff.2 ?_
  have h2 : legUnit ![some 2, some 0, some 1] Φ * legUnit ![some 0, some 1, some 1] R * Φ =
      legUnit ![some 0, none, some 1] R * legUnit ![some 1, some 0, some 2] Φ *
        legUnit ![some 0, some 1, none] R := Units.ext h.hexagon
  have key := congrArg (legUnit ![some 2, some 1, some 0]) h2
  have hR' : ∀ {e : Fin 3 → Option (Fin 2)} {f : Fin 3 → Option (Fin 2)},
      (∀ j, (e j).bind ![some 1, some 0] = f j) → legUnit f R = legUnit e R := fun he => by
    rw [← legUnit_legUnit he, hs]
  have hΦ' : ∀ {e : Fin 3 → Option (Fin 3)} {f : Fin 3 → Option (Fin 3)},
      (∀ j, (e j).bind ![some 2, some 1, some 0] = f j) → legUnit f Φ = (legUnit e Φ)⁻¹ :=
    fun he => by rw [← legUnit_legUnit he, hr, map_inv]
  rw [map_mul, map_mul, map_mul, map_mul, hr, legUnit_legUnit (f' := ![some 1, some 0, some 2])
    (by decide), legUnit_legUnit (f' := ![some 1, some 1, some 0]) (by decide),
    legUnit_legUnit (f' := ![some 1, none, some 0]) (by decide),
    legUnit_legUnit (f' := ![some 2, some 0, some 1]) (by decide),
    legUnit_legUnit (f' := ![none, some 1, some 0]) (by decide),
    hR' (e := ![some 0, some 0, some 1]) (f := ![some 1, some 1, some 0]) (by decide),
    hR' (e := ![some 0, none, some 1]) (f := ![some 1, none, some 0]) (by decide),
    hR' (e := ![none, some 0, some 1]) (f := ![none, some 1, some 0]) (by decide),
    hΦ' (e := ![some 1, some 2, some 0]) (f := ![some 1, some 0, some 2]) (by decide),
    hΦ' (e := ![some 0, some 2, some 1]) (f := ![some 2, some 0, some 1]) (by decide)] at key
  rw [mul_assoc (legUnit ![some 1, some 2, some 0] Φ),
    mul_assoc (legUnit ![some 1, some 2, some 0] Φ), ← key]
  group

end Published2.Links.EnvelopingAssociator
