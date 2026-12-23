/-
The complex of twisted singular instanton homology over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.SignedCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BifoldOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts
import Canon.Lemmas.FurtherProofs.SingularSigns.SwitchedLines

/-!
# The complex of twisted singular instanton homology over an orbifold

A bundle over a closed bifold with a perturbation is a disjoint union of slices with data of
instanton homology.  The automorphisms which are gauge transformations off a surface act on these
slices.  The framed critical points of the complex of twisted singular instanton homology are orbits
of generators of the slices, with signs.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldSlice.Division`: a bundle over a bifold in slices.
* `FarTopology.Excision.TwistedFloerData.IsFramed`: framed critical points over the orbifold.
* `FarTopology.Excision.TwistedFloerData.IsReadBy`: **the framed critical points are orbits.**
-/

open scoped Manifold Topology
open Filter MeasureTheory Set InstantonWeb
open FarTopology.Excision (OrbifoldField)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldSlice

variable {N : BifoldSlice}

/-- The bundle over the bifold with the perturbation `S` is the disjoint union of slices with data
of instanton homology.  The automorphisms which are gauge transformations over the set `O` act on
them. -/
structure Division (ξ : OrbifoldField N.metric) (S : SliceTerm N.quaternions) (O : Set N.Slice)
    (ι : Type) where
  /-- The slices. -/
  slice : ι → FloerSlice
  /-- The slices as parts of the orbifold. -/
  part (i : ι) : OpenPartialHomeomorph (slice i).Space N.Slice
  /-- The group of each slice. -/
  symmetry (i : ι) : (slice i).Symmetry
  group_eq (i : ι) : (symmetry i).group = (slice i).bundle.innerOver {y | part i y ∈ O}
  /-- The signs of all limits over the whole orbifold. -/
  signs : (N.datum S).NormalSigns
  unitForm_eq : signs.unitForm = unitForm ξ S
  isKeptBy {u} : u ∈ N.quaternions.innerOver O → signs.IsKeptBy u
  hasParts : signs.HasParts (fun i => (symmetry i).signs) part
  /-- A small weight. -/
  weight : ℝ
  /-- The signs for all smaller weights. -/
  weightedSigns : ℝ → (N.datum S).EndLabel → (N.datum S).EndLabel →
    BorderFunction (N.datum S).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N.datum S).frame.cylinder.volume)
  areContinuedSigns : SliceDatum.AreContinuedSigns signs.signs weight weightedSigns

/-- The orbits of the restrictions of a critical connection to the slices. -/
def Division.orbit {ξ : OrbifoldField N.metric} {S : SliceTerm N.quaternions} {O : Set N.Slice}
    {ι : Type} (D : N.Division ξ S O ι) (B : {B // S.IsCritical B}) (i : ι) :
    (D.symmetry i).Orbit :=
  SliceDatum.orbit (D.symmetry i).group (D.hasParts.restrictClass i ⟦B⟧)

end FurtherProofs.Orbifold.Official.BifoldSlice

namespace FarTopology.Excision.TwistedFloerData

open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

variable {X : TwistedLink} [Nonempty X.Y] {φ : AddSubgroup (signClasses X.Y)}

/-- The data as data of the instanton complex of a marked bifold. -/
def webData (a : TwistedFloerData X φ) : InstantonWeb.FloerData (𝓡 3) X.link univ X.curve where
  atlas := a.atlas
  isOriented := a.bifold.isOriented
  convex_domain := a.isConvex
  metric := a.metric
  perturbation := a.perturbation
  isGood := a.isGood

/-- The bundle of a marked connection over the closed bifold. -/
def bundleSlice (a : TwistedFloerData X φ) (hA : ∀ i, Convex ℝ (a.atlas.domain i))
    (c : MarkedConnection a.atlas univ X.curve) : BifoldSlice :=
  markedSlice a.metric a.bifold.isOriented hA c

variable {a : TwistedFloerData X φ} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas univ X.curve}

/-- The slice term of the perturbation of the data. -/
def IsTerm (S : SliceTerm (a.bundleSlice hA c).quaternions) : Prop :=
  IsTermOf (a.bundleSlice hA c).metric (a.bundleSlice hA c).isOriented
    (a.bundleSlice hA c).convex_domain a.perturbation c.spin (a.bundleSlice hA c).isConnection S

variable {S : SliceTerm (a.bundleSlice hA c).quaternions} {O : Set (a.bundleSlice hA c).Slice}
  {ι : Type} (D : BifoldSlice.Division a.field S O ι)

/-- The framed critical point `p` is the critical connection `B` over the orbifold, and its framing
has the sign `s`. -/
def IsFramed (hS : IsTerm S) (p : a.OrientedPoint) (B : {B // S.IsCritical B}) (s : ℤ) : Prop :=
  p.point = ofCritical (a := a.webData) hS B ∧
    (BifoldSlice.slowOperators a.field hS).HasSign (Ultrafilter.of (𝓝[>] 0))
      ((BifoldSlice.unitForm a.field S).switch
        (((a.bundleSlice hA c).datum S).term.limitTerm B.2.1))
      (fun ε => D.weightedSigns ε (.inl B) (.inr B)) p.framing s

/-- The framed critical points `p` are the orbits `cls p` of generators of the slices, with the
signs `σ p`.  The slices have the order `r`. -/
structure IsReadBy [Fintype ι] [DecidableEq ι] (r : ι → ℕ)
    (cls : a.OrientedPoint → ∀ i, (D.symmetry i).Orbit) (σ : a.OrientedPoint → ℤ) : Prop where
  isSignedBy : IsSignedBy SamePoint cls σ
  exists_arePartSigns : Nonempty a.OrientedPoint →
    ∃ (hS : IsTerm S) (e : ((a.bundleSlice hA c).datum S).CriticalClass → ℤˣ),
      D.hasParts.ArePartSigns r e ∧
        ∀ p B s, IsFramed D hS p B s → cls p = D.orbit B ∧ σ p = e ⟦B⟧ * s

end FarTopology.Excision.TwistedFloerData

end
