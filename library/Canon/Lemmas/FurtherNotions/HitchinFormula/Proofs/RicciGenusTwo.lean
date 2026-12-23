/-
Ricci potentials exist for the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliTensor
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.ConeIntegrable
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciExists

/-!
# Ricci potentials for the moduli space of genus two

The moduli space for `(2, 2, 0)` is not a manifold at the reducible classes.  The densities of
homogeneous coordinates are integrable on the rest and give Ricci potentials.

## Main result

* `FurtherNotions.HitchinFormula.exists_areRicciPotentials_genusTwo`
-/

open FurtherTheory.Faithful FurtherNotions.HitchinOperator QuantumRep.SUn
open scoped Manifold

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- **Ricci potentials exist** for `(2, 2, 0)`. -/
theorem exists_areRicciPotentials_genusTwo {N : ℕ} (Q : QuantumModuli 2 2 0)
    (C : TeichmullerCoordinates 2 N) : ∃ F, Q.AreRicciPotentials F := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  have : Nonempty (irreducibleModuli 2 2 0) := (nonempty_irrTotal Q).map Q.projIrr
  have := secondCountableTopology_moduli (g := 2) (n := 2) (d := 0)
  choose V hV Z q hF using exists_isHitchinFrame_genusTwo (Q := Q) C
  obtain ⟨vol⟩ := Manifold.nonempty_liouvilleMeasure (I := 𝓡 (moduliDim 2 2))
    (Ω := fun m : irreducibleModuli 2 2 0 => (2 * Real.pi) • Q.symplecticForm m)
  refine ⟨fun h m => 2⁻¹ * (coneDensity (Z (C.coord h)) (C.coord h) m -
    (vol.μ.real Set.univ)⁻¹ * ∫ x, coneDensity (Z (C.coord h)) (C.coord h) x ∂vol.μ),
    fun h hh => ?_⟩
  obtain ⟨hfin, hi⟩ := integrable_coneDensity (hF (C.coord h)) (hV _) vol
  refine hasRicciPotential_of_levi (r := 3) Q rfl hh
    (isSmoothFunction_coneDensity (hF _) (hV (C.coord h)) rfl) (fun {c} hc x hx => ?_) vol hi
  have h1 := complexStructure_eq_lift (C := C) (fun h h' e => complexStructure_congr Q e) hh
  rw [funext h1] at hc
  refine (levi_logDensity_coneDensity (hF _) (hV _) rfl
    (hc.isHolomorphicParam (c.map_source hx))).trans ?_
  norm_num

end FurtherNotions.HitchinFormula

end
