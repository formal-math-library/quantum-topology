/-
The torus of monomial representations with the vector fields of points as a periodic family.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointAlong
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointPeriod
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointSpan
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TwistMap

/-!
# The torus of monomial representations as a periodic family

A torus of monomial representations is a holomorphic map from a complex vector space to the moduli
space.  With the vector fields of the points of the surface it is periodic up to the twists by
characters.

## Main definition

* `FurtherTheory.Faithful.InducedTorus.periodicFamily`
-/

open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : RelatorGroup g →* SL(2, ℝ)} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {ρ₀ : IrreducibleRep g n d}

variable (Q) in
/-- The torus with the vector fields of points. -/
def InducedTorus.periodicFamily (T : InducedTorus ι σ ρ₀) (hh : IsTeichmullerPoint h)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hpc : IsProperCocompact ι) :
    letI := Q.charted
    PeriodicFamily (𝓡 (moduliDim g n)) (fun m => Q.complexStructure h hh m) (Fin T.dim → ℂ)
      (UpperHalfPlane × {q : Fin n × Fin n // q.1 ≠ q.2}) T.Period :=
  letI := Q.charted
  haveI := Q.isManifold
  have hJ := fun m => (Q.complexStructureData h hh m).2
  have hC := HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh
  { toFun := fun a => (T.rep a).toModuli
    vector := fun q a => T.pointVector h a q.2.1.1 q.2.1.2 q.1
    period := InducedTorus.Period.vec
    map := fun p => twistHomeomorph Q p.character
    phase := fun q p => p.phase q.2.1.1 q.2.1.2 q.1
    isHolomorphicInto := T.isHolomorphicInto Q.smooth_iff Q.two_le_genus hJ hι
    isHolomorphicAlong := fun q => InducedTorus.isHolomorphicAlong_pointVector Q.smooth_iff
      Q.two_le_genus hh hJ hC T hι hpc q.2.2 q.1.2
    continuous_vector := fun a =>
      T.continuous_pointVector a Q.smooth_iff Q.two_le_genus hh hι hpc
    isHolomorphicSelfMap := fun p => (isHolomorphicSelfMap_twistHomeomorph Q p.character hh).1
    isHolomorphicSelfMap_symm := fun p => (isHolomorphicSelfMap_twistHomeomorph Q p.character hh).2
    apply_add := fun a p => p.toModuli_rep_add a
    vector_add := fun q a p =>
      T.pointVector_add a Q.smooth_iff Q.two_le_genus hh hι hpc hJ p q.1.2 q.2.2
    dComplex_eq_zero := fun a _ hf h1 h2 =>
      T.dComplex_eq_zero_of_pointVector a hι Q.smooth_iff Q.two_le_genus hh hpc hJ hf.self_of_nhds
        (fun i j hij x hx => h1 (⟨x, hx⟩, ⟨(i, j), hij⟩)) h2 }

end FurtherTheory.Faithful
