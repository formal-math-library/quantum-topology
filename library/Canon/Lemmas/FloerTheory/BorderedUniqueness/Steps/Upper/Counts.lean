/-
What the counts of an upper step are asked on the capped pieces.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Map

/-!
# Counts of a step on the capped pieces

A step of the right piece is read on the two capped pieces.  Near the complex structure related
generators have one triangle through the top and the pairs one disc.  The matrices of the counts
on the matched generators then have ones there, and any other entry that is not zero has a
non-negative domain without the basepoint.

## Main definitions

* `FloerTheory.BorderedUniqueness.HasTriangleUnits`, `HasPairUnits`: the units.
* `FloerTheory.BorderedUniqueness.IsTriangleCount`, `IsDiscCount`: the matrices.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {a a' : Fin H.genus → Circle → GluedSurface L H}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Near the complex structure generators related by `R` have one triangle through `θ`. -/
def HasTriangleUnits (h : IsRightNode L H Q a) (h' : IsRightNode L H Q a')
    (hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a')
    (h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅)
    (θ : Fin H.genus → GluedSurface L H)
    (R : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop) : Prop :=
  ∀ (i : Fin 2) (Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx
      (capped_of_node h' i).2.1 (h3 i))),
    ∀ T : ℝ, 1 ≤ T →
    ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (cappedBased L H i).d → ℂ)
        (SymmetricProductSpace (cappedBased L H i).Surface (cappedBased L H i).d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath
        (SymmetricProductSpace (cappedBased L H i).Surface (cappedBased L H i).d)))) →
      ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (cappedBased L H i).d → ℂ)
          (SymmetricProductSpace (cappedBased L H i).Surface (cappedBased L H i).d),
        (∀ n, IsTriangleFamily (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a')
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (K n)) →
        Tendsto K atTop (𝓝 fun _ => complexStructure
          (SymmetricProductSpace (cappedBased L H i).Surface (cappedBased L H i).d)) →
        ∀ᶠ n in atTop, ∀ (z : (withCircles (isDiagramFamily_lower (cappedBased L H i))
            (capped_of_node h i).1 (capped_of_node h i).2.1).Generator)
          (z' : (withCircles (isDiagramFamily_lower (cappedBased L H i))
            (capped_of_node h' i).1 (capped_of_node h' i).2.1).Generator), R i z.1 z'.1 →
          (rigidTriangles (S := (cappedBased L H i).Surface) (range ∘ (cappedBased L H i).lower)
            (range ∘ a) (range ∘ a') (cappedBased L H i).w (K n) z.1
            (SymmetricProductSpace.mk θ) z'.1).ncard = 1

/-- Near the complex structure generators related by `R` have one disc. -/
def HasPairUnits (h : IsRightNode L H Q a)
    (R : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop) : Prop :=
  ∀ (i : Fin 2) (A : AnalyticData (withCircles (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h i).2.1)),
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus)) in
      𝓝[{J | A.IsPath J}] complexStructurePath
        (SymmetricProductSpace (gluedBased L H).Surface H.genus),
      ∀ z z' : (withCircles (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h i).1 (capped_of_node h i).2.1).Generator, R i z.1 z'.1 →
        hatMatrix (withCircles (isDiagramFamily_lower (cappedBased L H i))
          (capped_of_node h i).1 (capped_of_node h i).2.1) J z z' = 1

/-- **A matrix of triangles through `θ`**: one at generators related by `R`, and otherwise only
entries with non-negative domains. -/
def IsTriangleCount (h : IsRightNode L H Q a) (h' : IsRightNode L H Q a')
    (θ : Fin H.genus → GluedSurface L H)
    (R : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop) {A : Type} (eL : A → L.Generator)
    (G : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h'.diagram eL) (ZMod 2)) :
    Prop :=
  ∀ (i : Fin 2) y y'
    (z : (withCircles (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h i).2.1).Generator)
    (z' : (withCircles (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h' i).1 (capped_of_node h' i).2.1).Generator),
    i ∈ h.diagram.occupied y.1 → i ∈ h'.diagram.occupied y'.1 →
    (∀ t, SymmetricProductSpace.mk t = z.1 → range t = right L H '' y.1.1) →
    (∀ t, SymmetricProductSpace.mk t = z'.1 → range t = right L H '' y'.1.1) →
    (R i z.1 z'.1 → G y y' = 1) ∧
    (G y y' ≠ 0 → ∃ f, HS.IsTriangleDomain (S := (cappedBased L H i).Surface)
        (cappedBased L H i).lower a a' z.1 (SymmetricProductSpace.mk θ) z'.1 f ∧
      (∀ u ∈ range (cappedBased L H i).w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet (cappedBased L H i).lower ∪ circleSet a)) \ circleSet a',
        0 ≤ f u)

/-- **A matrix of discs**: one at generators related by `R`, and otherwise only entries with
non-negative domains. -/
def IsDiscCount (h : IsRightNode L H Q a)
    (R : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop) {A : Type} (eL : A → L.Generator)
    (dR : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h.diagram eL) (ZMod 2)) :
    Prop :=
  ∀ (i : Fin 2) y y'
    (z z' : (withCircles (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h i).2.1).Generator),
    i ∈ h.diagram.occupied y.1 → i ∈ h.diagram.occupied y'.1 →
    (∀ t, SymmetricProductSpace.mk t = z.1 → range t = right L H '' y.1.1) →
    (∀ t, SymmetricProductSpace.mk t = z'.1 → range t = right L H '' y'.1.1) →
    (R i z.1 z'.1 → dR y y' = 1) ∧
    (dR y y' ≠ 0 → ∃ (φ : WhitneyClass (torus (range ∘ (cappedBased L H i).lower))
        (torus (range ∘ a)) z.1 z'.1) (f : GluedSurface L H → ℤ),
      IsDomain (range ∘ (cappedBased L H i).lower) (range ∘ a) φ f ∧
      (∀ u ∈ range (cappedBased L H i).w, f u = 0) ∧
      ∀ u ∈ offCurves (range ∘ (cappedBased L H i).lower) (range ∘ a), 0 ≤ f u)

end FloerTheory.BorderedUniqueness
