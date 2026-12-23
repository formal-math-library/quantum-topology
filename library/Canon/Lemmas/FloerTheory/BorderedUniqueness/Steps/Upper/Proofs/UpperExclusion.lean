/-
Triangles near a split family from starts over a left generator avoid the test points.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftBased
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPath
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.TranslateBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.NearExclusion

/-!
# Exclusion for an upper step

Let the triangles of a split family and the discs of its three paths that avoid the neck marks
have left factors of at most their index with the same multiplicities on the left side.  Then along
families tending to it the triangles of index zero avoiding the neck marks from starts over a left
generator and the top have multiplicity zero at the test points where the left classes of index at
most zero from there do.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_forall_multiplicity_eq_zero_upper`: the statement.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

variable {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
  {a a' : Fin H.genus → Circle → GluedSurface L H} {v v' : ℝ}
  {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v a)}
  {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' a')}
  {hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v a)}
  {hx' : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v' a')}
  {hxx : CurveFamily.Crosses (pushedWith L H GB v a) (pushedWith L H GB v' a')}
  {h3 : circleSet (gluedBased L H).lower ∩ circleSet (pushedWith L H GB v a) ∩
    circleSet (pushedWith L H GB v' a') = ∅}
  {i : Fin 2}
  {hb : IsDiagramFamily (leftBased L H i) (bandCurve GB (v, 0))}
  {hc : IsDiagramFamily (leftBased L H i) (bandCurve GB (v', 0))}
  {hab : CurveFamily.Crosses (leftBased L H i).lower (bandCurve GB (v, 0))}
  {hbc : CurveFamily.Crosses (S := (leftBased L H i).Surface) (bandCurve GB (v, 0))
    (bandCurve GB (v', 0))}
  {hac : CurveFamily.Crosses (leftBased L H i).lower (bandCurve GB (v', 0))}
  {hl3 : circleSet (leftBased L H i).lower ∩ circleSet (bandCurve GB (v, 0)) ∩
    circleSet (bandCurve GB (v', 0)) = ∅}

variable
  (hadm : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).IsAdmissible)
  (Δ : MultiAnalyticData
    (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3))
  (hn : H.genus + L.genus = (gluedBased L H).d)
  {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
  {T : ℝ} {F₀ : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}

include hadm in
/-- **Exclusion for an upper step.**  Eventually the triangles of index zero avoiding the neck
marks, from a start over the left vertices `xL` and `yL`, have multiplicity zero at the test points
in `Q`. -/
theorem eventually_forall_multiplicity_eq_zero_upper
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    (hF₀ : IsTriangleFamily (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F₀)
    (hneck : Disjoint (neckMarks L H) (circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a')))
  (hdisc1 : ∀ (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
    h3).Generator 0 1)
      (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).DiscClass g
        g')
      (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator 0
        1),
    gR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) →
    g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL.1)) →
    (∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
      neckMarks L H →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘
          (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
          r φ 0) →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 0)
      (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).curve 0)) (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 1)) g.1 g'.1 φ,
    (∃ z z', u z ≠ u z') →
    ∃ (g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (g'L : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator
        0 1) (φL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
        hl3).DiscClass gL g'L),
      g'R ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) ∧
      g'.1 = castTuple hn (gluePair (inclusion L H) (g'R, g'L.1)) ∧
      (∀ μ ν, IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 1) φ μ →
        IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc
            hac hl3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc
            hab hbc hac hl3).curve 1) φL ν → ν ≤ μ) ∧
      ∀ r : GluedSurface L H, r ∈ leftPart L H ∪ {gluedBasepoint L H} →
        r ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
          circleSet (pushedWith L H GB v' a') → ∀ m : ℤ,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘
            (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
            1) (id r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
            h3).Surface) φ m →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘
            (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).curve 0)
          (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
            hl3).curve 1) (id r : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab
            hbc hac hl3).Surface) φL m)
  (hdisc2 : ∀ (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
    h3).Generator 1 2)
      (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).DiscClass g
        g')
      (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator 1
        2),
    gR ∈ torus (range ∘ a) ∩ torus (range ∘ a') →
    g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL.1)) →
    (∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
      neckMarks L H →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘
          (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 2)
          r φ 0) →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 1)
      (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).curve 1)) (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 2)) g.1 g'.1 φ,
    (∃ z z', u z ≠ u z') →
    ∃ (g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (g'L : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator
        1 2) (φL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
        hl3).DiscClass gL g'L),
      g'R ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧
      g'.1 = castTuple hn (gluePair (inclusion L H) (g'R, g'L.1)) ∧
      (∀ μ ν, IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 2) φ μ →
        IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc
            hac hl3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc
            hab hbc hac hl3).curve 2) φL ν → ν ≤ μ) ∧
      ∀ r : GluedSurface L H, r ∈ leftPart L H ∪ {gluedBasepoint L H} →
        r ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
          circleSet (pushedWith L H GB v' a') → ∀ m : ℤ,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘
            (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
            2) (id r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
            h3).Surface) φ m →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘
            (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).curve 1)
          (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
            hl3).curve 2) (id r : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab
            hbc hac hl3).Surface) φL m)
  (hdisc3 : ∀ (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
    h3).Generator 0 2)
      (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).DiscClass g
        g')
      (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator 0
        2),
    gR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a') →
    g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL.1)) →
    (∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
      neckMarks L H →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘
          (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 2)
          r φ 0) →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 2)
      (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).curve 0)) (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 2)) g.1 g'.1 φ,
    (∃ z z', u z ≠ u z') →
    ∃ (g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (g'L : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator
        0 2) (φL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
        hl3).DiscClass gL g'L),
      g'R ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a') ∧
      g'.1 = castTuple hn (gluePair (inclusion L H) (g'R, g'L.1)) ∧
      (∀ μ ν, IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).curve 2) φ μ →
        IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc
            hac hl3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc
            hab hbc hac hl3).curve 2) φL ν → ν ≤ μ) ∧
      ∀ r : GluedSurface L H, r ∈ leftPart L H ∪ {gluedBasepoint L H} →
        r ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
          circleSet (pushedWith L H GB v' a') → ∀ m : ℤ,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘
            (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
            2) (id r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
            h3).Surface) φ m →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘
            (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).curve 0)
          (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
            hl3).curve 2) (id r : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab
            hbc hac hl3).Surface) φL m)
  (htri : ∀ (x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
    h3).Generator 0 1) (y : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
    h3).Generator 1 2) (z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
    h3).Generator 0 2)
      (c : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).TriClass x y
        z) (xR yR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (xL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator 0
        1) (yL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
        hl3).Generator 1 2),
    xR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) →
    yR ∈ torus (range ∘ a) ∩ torus (range ∘ a') →
    x.1 = castTuple hn (gluePair (inclusion L H) (xR, xL.1)) →
    y.1 = castTuple hn (gluePair (inclusion L H) (yR, yL.1)) →
    (∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
      neckMarks L H → IsTriangleMultiplicity r c 0) →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) F₀ c,
    ∃ (zR : SymmetricProductSpace (gluedBased L H).Surface H.genus) (zL :
        (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator 0 2)
      (cL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).TriClass xL
        yL zL),
      zR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a') ∧
      z.1 = castTuple hn (gluePair (inclusion L H) (zR, zL.1)) ∧
      (∀ μ ν, IsTriangleIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
        hx hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
        hx hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
        hx hxx hx' h3).curve 2)
          c μ →
        IsTriangleIndex (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc
            hac hl3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc
            hab hbc hac hl3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i))
            hb hc hab hbc hac hl3).curve 2)
          cL ν → ν ≤ μ) ∧
      ∀ r : GluedSurface L H, r ∈ leftPart L H ∪ {gluedBasepoint L H} →
        r ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
          circleSet (pushedWith L H GB v' a') → ∀ m : ℤ,
        IsTriangleMultiplicity (id r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
            hx hxx hx' h3).Surface) c m →
        IsTriangleMultiplicity (id r : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc
            hab hbc hac hl3).Surface) cL m)
    {O Q : Set (GluedSurface L H)} (hOfin : O.Finite) (hQO : Q ⊆ O)
    (hO : O ⊆ leftPart L H ∪ {gluedBasepoint L H}) (hbpO : gluedBasepoint L H ∈ O)
    (hOoff : Disjoint O (circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
      circleSet (pushedWith L H GB v' a')))
    (xL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Generator 0
      1) (yL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
      hl3).Generator 1 2)
    (htests : ∀ (zL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
      hl3).Generator 0 2) (cL : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc
      hac hl3).TriClass xL yL zL) (ν : ℤ),
      IsTriangleIndex (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc
          hac hl3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab
          hbc hac hl3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc
          hab hbc hac hl3).curve 2) cL ν →
      ν ≤ 0 → (∀ r : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
          hl3).Surface, r ∈ O → ∀ m, IsTriangleMultiplicity r cL m → 0 ≤ m) →
      IsTriangleMultiplicity (id (gluedBasepoint L H) :
          (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Surface) cL 0
          →
      ∀ r : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Surface, r
          ∈ Q → IsTriangleMultiplicity r cL 0)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hF : ∀ n, IsTriangleFamily (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
      hx hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
      hx hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
      hx hxx hx' h3).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
    (hFlim : Tendsto F atTop (𝓝 F₀)) :
    ∀ᶠ n in atTop, ∀ (x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).Generator 0 1) (y : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
        hx' h3).Generator 1 2) (z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
        hxx hx' h3).Generator 0 2)
      (c : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).TriClass x y
        z) (xR yR : SymmetricProductSpace (gluedBased L H).Surface H.genus),
      xR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) →
      yR ∈ torus (range ∘ a) ∩ torus (range ∘ a') →
      x.1 = castTuple hn (gluePair (inclusion L H) (xR, xL.1)) →
      y.1 = castTuple hn (gluePair (inclusion L H) (yR, yL.1)) →
      (∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
        neckMarks L H → IsTriangleMultiplicity r c 0) →
      IsTriangleIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
          hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).curve 2) c 0 →
      (triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (F n) c).Nonempty →
      ∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
          Q → IsTriangleMultiplicity r c 0 := by
  classical
  obtain ⟨kN, wN, -, hwN⟩ := (neckMarks_spec L H).1.fin_param
  obtain ⟨K, pO, -, hpO⟩ := hOfin.fin_param
  have hbpN : gluedBasepoint L H ∈ neckMarks L H := Or.inl rfl
  have hoff : ∀ r : GluedSurface L H, r ∉ circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') →
      (id r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface) ∉
        ⋃ l, familySet (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).curve l := fun r hr h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    refine hr ?_
    fin_cases l
    exacts [Or.inl (Or.inl (((lowerIndex L H).surjective.iUnion_comp
      fun a => range (lowerCircle L H a)).subset hl)), Or.inl (Or.inr hl), Or.inr hl]
  have hoffL : ∀ r : GluedSurface L H, r ∉ circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') →
      (id r : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).Surface)
        ∉ ⋃ l, familySet (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
        hl3).curve l := fun r hr h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    obtain ⟨k, hk⟩ := mem_iUnion.1 hl
    refine hr ?_
    fin_cases l
    exacts [Or.inl (Or.inl (mem_iUnion.2 ⟨_, hk⟩)),
      Or.inl (Or.inr (circleSet_pushedWith.symm ▸ Or.inl (mem_iUnion.2 ⟨k, hk⟩))),
      Or.inr (circleSet_pushedWith.symm ▸ Or.inl (mem_iUnion.2 ⟨k, hk⟩))]
  have hOo : ∀ o, pO o ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
      circleSet (pushedWith L H GB v' a') := fun o =>
    disjoint_left.1 hOoff (hpO ▸ mem_range_self o)
  have hOm : ∀ o, pO o ∈ leftPart L H ∪ {gluedBasepoint L H} := fun o =>
    hO (hpO ▸ mem_range_self o)
  have hwNo : ∀ o, (id (wN o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
      hx' h3).Surface) ∉ ⋃ l, familySet (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
      hx hxx hx' h3).curve l := fun o =>
    hoff _ (disjoint_left.1 hneck (hwN ▸ mem_range_self o))
  have hzero : ∀ {p q : Fin 3} {g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
      hx hxx hx' h3).Generator p q} {φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
      hx hxx hx' h3).DiscClass g g'},
      IsWFree (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve p) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve q) (fun o => (id (wN o) : (withTriple (isDiagramFamily_lower (gluedBased L
          H)) hd hd' hx hxx hx' h3).Surface)) φ →
      ∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
          neckMarks L H →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘
            (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve p)
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
            q) r φ 0 := fun hφ r hr => by
    obtain ⟨o, rfl⟩ := hwN.symm ▸ hr
    exact (hφ o 0).2 rfl
  filter_upwards [eventually_forall_multiplicity_eq_zero (D :=
      (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3)) (DL :=
      (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3)) Δ
    (i := 0) (j := 1) (l := 2) (i' := 0) (j' := 1) (l' := 2)
    (w := fun o => (id (wN o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
      hx' h3).Surface)) (pD := fun o => (id (pO o) : (withTriple (isDiagramFamily_lower (gluedBased
      L H)) hd hd' hx hxx hx' h3).Surface))
    (pL := fun o => (id (pO o) : (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc
      hac hl3).Surface)) (Z := {o | pO o ∈ Q})
    (r₁ := fun g gL => ∃ gR, gR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) ∧
      g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL.1)))
    (r₂ := fun g gL => ∃ gR, gR ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧
      g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL.1)))
    (r₃ := fun g gL => ∃ gR, gR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a') ∧
      g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL.1)))
    (Start := fun x y =>
      (∃ xR, xR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) ∧
        x.1 = castTuple hn (gluePair (inclusion L H) (xR, xL.1))) ∧
      ∃ yR, yR ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧
        y.1 = castTuple hn (gluePair (inclusion L H) (yR, yL.1)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hadm hwNo
    (by
      rintro _ ⟨m, rfl⟩
      obtain ⟨o, ho⟩ := hwN.symm ▸ hbpN
      exact ⟨o, ho⟩)
    (fun o => hoff _ (hOo o)) (fun o => hoffL _ (hOo o)) hP hF₀
    (fun g g' φ gL ⟨gR, hgR, hg⟩ hφ u hu hne => by
      obtain ⟨g'R, g'L, φL, hg'R, hg', hle, hm⟩ := hdisc1 g g' φ gR gL hgR hg (hzero hφ) u hu hne
      exact ⟨g'L, φL, ⟨g'R, hg'R, hg'⟩, fun o m => hm _ (hOm o) (hOo o) m, hle⟩)
    (fun g g' φ gL ⟨gR, hgR, hg⟩ hφ u hu hne => by
      obtain ⟨g'R, g'L, φL, hg'R, hg', hle, hm⟩ := hdisc2 g g' φ gR gL hgR hg (hzero hφ) u hu hne
      exact ⟨g'L, φL, ⟨g'R, hg'R, hg'⟩, fun o m => hm _ (hOm o) (hOo o) m, hle⟩)
    (fun g g' φ gL ⟨gR, hgR, hg⟩ hφ u hu hne => by
      obtain ⟨g'R, g'L, φL, hg'R, hg', hle, hm⟩ := hdisc3 g g' φ gR gL hgR hg (hzero hφ) u hu hne
      exact ⟨g'L, φL, ⟨g'R, hg'R, hg'⟩, fun o m => hm _ (hOm o) (hOo o) m, hle⟩)
    (fun x y z c xL yL ⟨xR, hxR, hxe⟩ ⟨yR, hyR, hye⟩ hc u hu => by
      obtain ⟨zR, zL, cL, hzR, hz, hle, hm⟩ := htri x y z c xR yR xL yL hxR hyR hxe hye
        (fun r hr => by
          obtain ⟨o, rfl⟩ := hwN.symm ▸ hr
          exact (hc o 0).2 rfl) u hu
      exact ⟨zL, cL, ⟨zR, hzR, hz⟩, fun o m => hm _ (hOm o) (hOo o) m, hle⟩)
    (fun x y hs => ⟨xL, yL, hs.1, hs.2, fun zL cL ν hν hν0 hpos hfix o ho => htests zL cL ν hν hν0
      (fun r hr m hm => by
        obtain ⟨o', rfl⟩ := hpO.symm ▸ hr
        exact hpos o' m hm)
      (by
        obtain ⟨o', ho'⟩ := hpO.symm ▸ hbpO
        exact ho' ▸ hfix o' (by
          obtain ⟨o'', ho''⟩ := hwN.symm ▸ hbpN
          exact ⟨o'', ho''.trans ho'.symm⟩)) _ ho⟩)
    hJ hF hFlim] with n hn' x y z c xR yR hxR hyR hxe hye hc hμ hne r hr
  obtain ⟨o, rfl⟩ := hpO.symm ▸ hQO hr
  exact hn' x y z c ⟨⟨xR, hxR, hxe⟩, yR, hyR, hye⟩ (fun o' m => ⟨fun hm =>
    (existsUnique_isTriangleMultiplicity ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd
      hd' hx hxx hx' h3).notMem_circle (hwNo o') 0)
      ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle
        (hwNo o') 1) ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).notMem_circle (hwNo o') 2) c).unique hm
      (hc _ (hwN ▸ mem_range_self o')), fun hm => hm ▸ hc _ (hwN ▸ mem_range_self o')⟩) hμ hne o hr

end FloerTheory.BorderedUniqueness

end
