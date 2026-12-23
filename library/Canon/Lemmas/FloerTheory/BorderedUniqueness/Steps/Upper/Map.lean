/-
The map of one half of an upper step.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckCircles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock

/-!
# The map of a half step

An upper step goes through a middle family of the glued diagram.  A half of it has marks off a
given thin set such that, for data with such marks and good right paths near the complex structure,
there are a family of triangles of the two capped pieces as near the complex structure as wanted
and, at regular paths near the split paths, a chain map of the glued hat complexes that has no
entry into the numbered pairs from elsewhere and is there the count of these triangles on the
second coordinate.

## Main definitions

* `FloerTheory.BorderedUniqueness.HasUpperMap`: these maps.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **The map of a half step** from the families `b` over the node of `a` to `b'` over that of
`a'`, on the pairs numbered by `eA` and `eA'`, through the top `θt` on the right. -/
def HasUpperMap {Qw : Set (GluedSurface L H)} {a a' : Fin H.genus → Circle → GluedSurface L H}
    (h : IsRightNode L H Qw a) (h' : IsRightNode L H Qw a')
    (hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a')
    (h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅)
    {b b' : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    (hd : IsDiagramFamily (gluedBased L H) b)
    (hx : CurveFamily.Crosses (gluedBased L H).lower b)
    (hd' : IsDiagramFamily (gluedBased L H) b')
    (hx' : CurveFamily.Crosses (gluedBased L H).lower b')
    (θt : Fin H.genus → GluedSurface L H) {A : Type} [Fintype A] [DecidableEq A]
    (eL : A → L.Generator)
    (eA : {p : A × MatchedGenerator L h.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
    (eA' : {p : A × MatchedGenerator L h'.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h'.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator) : Prop :=
  ∀ X : Set (GluedSurface L H), IsClosed X → interior X = ∅ →
    ∃ Q : Set (GluedSurface L H), Q.Finite ∧
      Disjoint Q (X ∪ (circleSet (lowerCircle L H) ∪ circleSet b ∪ circleSet b')) ∧
    ∀ (M : Set (GluedSurface L H)) (D : (i : Fin 2) → AnalyticData (cappedBased L h.diagram i))
      (D' : (i : Fin 2) → AnalyticData (cappedBased L h'.diagram i))
      (Δ : (i : Fin 2) → MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h i).1 (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx
        (capped_of_node h' i).2.1 (h3 i))),
      M.Finite → Q ⊆ M → Disjoint M (circleSet (lowerCircle L H) ∪ circleSet b ∪ circleSet b') →
      (∀ i, (D i).marked = M) → (∀ i, (D' i).marked = M) →
      (∀ i, (Δ i).marked = M ∧ (Δ i).nearDiagonal = (Δ 0).nearDiagonal ∧
        (Δ i).metric = (Δ 0).metric ∧
        (Δ i).nearDiagonal ⊆ (D i).nearDiagonal ∩ (D' i).nearDiagonal) →
    ∃ T : ℝ, 1 ≤ T ∧
    ∀ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
    ∀ Om ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
    ∀ J J' : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus),
      J ∈ N → J' ∈ N → IsGoodRight L h.diagram D J → IsGoodRight L h'.diagram D' J' →
    ∃ Jm ∈ Om, ∃ KR ∈ O,
      (∀ i, (∀ k, ((Δ i).pairData 0 1 (by decide)).IsPath (![J, Jm, J'] k)) ∧
        IsTriangleFamily (S := (cappedBased L H i).Surface)
        (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a') M (Δ i).nearDiagonal
        (Δ i).metric J Jm J' T KR) ∧
    ∃ Vs, IsOpen Vs ∧ switchSet L H M ⊆ Vs ∧
    ∀ (χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ)
      (V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)),
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      IsOpen V₁ →
      SymmetricProductSpace.mk '' {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆
        V₁ →
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁) →
      (∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) →
      (∀ x ∈ V₁, χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
    let P := blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) χ J
    let P' := blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) χ J'
    ∀ (E : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx))
      (E' : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx')),
      E.marked = M → E'.marked = M → E.IsPath P → E'.IsPath P' →
    ∃ OP, IsOpen OP ∧ P ∈ OP ∧ ∃ OP', IsOpen OP' ∧ P' ∈ OP' ∧
    ∀ J₀ ∈ OP, ∀ J₂ ∈ OP', E.IsPath J₀ → E'.IsPath J₂ →
      IsRegularBothWays (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) J₀ →
      IsRegularBothWays (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx') J₂ →
    ∀ [Fintype (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator]
      [Fintype (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator],
    ∃ (F : Matrix (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator (ZMod 2))
      (G : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h'.diagram eL) (ZMod 2)),
      IsIdemCompatible (matchedIdem L h.diagram) (matchedIdem L h'.diagram) G ∧
      (∀ (i : Fin 2) y y' (t t' : Fin H.genus → GluedSurface L H),
        i ∈ h.diagram.occupied y.1 → i ∈ h'.diagram.occupied y'.1 →
        range t = right L H '' y.1.1 → range t' = right L H '' y'.1.1 →
        G y y' = ((rigidTriangles (S := (gluedBased L H).Surface)
          (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a')
          (cappedBased L H i).w KR (SymmetricProductSpace.mk t) (SymmetricProductSpace.mk θt)
          (SymmetricProductSpace.mk t')).ncard : ZMod 2)) ∧
      hatMatrix (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) J₀ * F =
        F * hatMatrix (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx') J₂ ∧
      (∀ x, x ∉ range eA → ∀ q, F x (eA' q) = 0) ∧
      ∀ p q, F (eA p) (eA' q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0

end FloerTheory.BorderedUniqueness
