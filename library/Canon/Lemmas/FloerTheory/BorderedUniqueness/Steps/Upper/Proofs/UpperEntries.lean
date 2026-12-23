/-
Lemmas only: the triangles of an upper step from the starts over one left generator.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.BlockCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.NeckCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.SplitGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperExclusion
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperStarts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperTuples

/-!
# Entries over a left generator

At a split family whose discs and triangles that vanish at the neck have left factors, let the left
discs that vanish at test points be constant and the left triangles of index at most zero from a
thin start that are non-negative at test points be thin.  Then along families tending to it the
rigid triangles through the top from the starts over the thin first tuple, to ends whose domains
vanish at the neck, are as many as those of the capped piece when the left side of the end is the
thin third tuple, and none otherwise.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_ncard_pushedTriangles_eq`: the counts.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve topPoint)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A tuple of a torus with circles in `K` has its points in `K`. -/
private theorem mem_of_mem_torus {S : Type*} [TopologicalSpace S] {d : ℕ} {c : Fin d → Circle → S}
    {K : Set S} (hc : ∀ k, range (c k) ⊆ K) {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (range ∘ c)) : ∀ p ∈ points z, p ∈ K := by
  obtain ⟨t, ht, rfl⟩ := hz
  intro p hp
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
  exact hc k (ht k)

/-- A multiplicity is zero at test points where a class is free. -/
private theorem multiplicity_eq_zero_of_isWFree {S : Type*} [TopologicalSpace S] {d k : ℕ}
    [ChartedSpace ℂ S] {a b : Fin d → Set S} {w : Fin k → S} {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus a) (torus b) x y} (hφ : IsWFree a b w φ) {q : S} (hq : q ∈ range w) :
    HasClassMultiplicity SymmetricProductSpace.mk a b q φ 0 := by
  obtain ⟨o, rfl⟩ := hq
  exact (hφ o 0).2 rfl

variable {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H} {Qw : Set (GluedSurface L H)}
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
  {hca : IsDiagramFamily (cappedBased L H i) a} {hca' : IsDiagramFamily (cappedBased L H i) a'}
  {hcx : CurveFamily.Crosses (cappedBased L H i).lower a}
  {hcx' : CurveFamily.Crosses (cappedBased L H i).lower a'}
  {hcxx : CurveFamily.Crosses (S := (cappedBased L H i).Surface) a a'}
  {hc3 : circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅}

include hb hc hab hbc hac hl3 in
/-- **Entries over a left generator.**  Eventually the rigid triangles through the top from the
starts over `xs` to the ends in `R` are those of the capped piece over `ys`. -/
theorem eventually_ncard_pushedTriangles_eq
    (hGL : IsLeftBands L H GB) (h : IsRightNode L H Qw a) (h' : IsRightNode L H Qw a')
    (hv : |v| < 1 / 2) (hv' : |v'| < 1 / 2) (hn : H.genus + L.genus = (gluedBased L H).d)
    (hadm : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).IsAdmissible)
      (Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3))
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    {T : ℝ} {F₀ : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    (hF₀ : IsTriangleFamily (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F₀)
    {σ : Equiv.Perm (Fin L.genus)} {xs ys : Fin L.genus → GluedSurface L H}
    {Ψ : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H)}
    (hxs : SymmetricProductSpace.mk xs ∈
      torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)))
    (hys : SymmetricProductSpace.mk ys ∈
      torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v', 0)))
    (hdisc₁ : ∀ (j : Fin 2) (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).Generator 0 1) (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).DiscClass g g')
      (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
      gR ∈ torus (range ∘ (cappedBased L H j).lower) ∩ torus (range ∘ a) → gL ∈ torus (range ∘
          leftLower L H j) ∩ torus (range ∘ bandCurve GB (v, 0)) →
      g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL)) →
      (∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
        neckMarks L H → HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
          1) r φ 0) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 0)
        (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 0)) (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).curve 1)) g.1 g'.1 φ,
        (∃ z z', u z ≠ u z') →
      ∃ (g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (g'L : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (φL : WhitneyClass (torus (range ∘ leftLower L H j)) (torus (range ∘ bandCurve GB (v, 0)))
          gL g'L) (ν μ : ℤ),
        g'R ∈ torus (range ∘ (cappedBased L H j).lower) ∩ torus (range ∘ a) ∧ g'L ∈ torus (range ∘
            leftLower L H j) ∩ torus (range ∘ bandCurve GB (v, 0)) ∧
        g'.1 = castTuple hn (gluePair (inclusion L H) (g'R, g'L)) ∧
        (∃ uL, uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ leftLower L H j)) (torus (range ∘ bandCurve GB (v, 0))) gL g'L φL) ∧
        IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
            hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
            hxx hx' h3).curve 1) φ μ ∧
        IsMaslovIndex (range ∘ leftLower L H j) (range ∘ bandCurve GB (v, 0)) φL ν ∧ ν ≤ μ ∧ 1 ≤ μ ∧
        ∀ r : GluedSurface L H, r ∈ leftPart L H ∪ {gluedBasepoint L H} →
          r ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) → ∀ k : ℤ,
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘
              (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
            (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
              h3).curve 1) (id r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
              hxx hx' h3).Surface) φ k →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ leftLower L H j) (range ∘ bandCurve
              GB (v, 0)) r φL k)
    (hdisc₂ : ∀ (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 1 2) (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).DiscClass g g'),
      (∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
        neckMarks L H → HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
          2) r φ 0) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 1)
        (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 1)) (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).curve 2)) g.1 g'.1 φ,
        (∃ z z', u z ≠ u z') →
      ∃ (gR g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (gL g'L : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (φL : WhitneyClass (torus (range ∘ bandCurve GB (v, 0))) (torus
          (range ∘ bandCurve GB (v', 0))) gL g'L) (ν μ : ℤ),
        gR ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧ g'R ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧
            gL ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧ g'L ∈
            torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
        g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL)) ∧
        g'.1 = castTuple hn (gluePair (inclusion L H) (g'R, g'L)) ∧
        (∃ uL, uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0))) gL g'L φL) ∧
        IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
            hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
            hxx hx' h3).curve 2) φ μ ∧
        IsMaslovIndex (range ∘ bandCurve GB (v, 0)) (range ∘ bandCurve GB (v', 0)) φL ν ∧ ν ≤ μ ∧ 1
            ≤ μ ∧
        ∀ r : GluedSurface L H, r ∈ leftPart L H ∪ {gluedBasepoint L H} →
          r ∉ circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') → ∀ k : ℤ,
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘
              (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
            (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
              h3).curve 2) (id r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
              hxx hx' h3).Surface) φ k →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ bandCurve GB (v, 0)) (range ∘
              bandCurve GB (v', 0)) r φL k)
    (hdisc₃ : ∀ (j : Fin 2) (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).Generator 0 2) (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).DiscClass g g')
      (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
      gR ∈ torus (range ∘ (cappedBased L H j).lower) ∩ torus (range ∘ a') → gL ∈ torus (range ∘
          leftLower L H j) ∩ torus (range ∘ bandCurve GB (v', 0)) →
      g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL)) →
      (∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
        neckMarks L H → HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
          2) r φ 0) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 2)
        (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 0)) (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).curve 2)) g.1 g'.1 φ,
        (∃ z z', u z ≠ u z') →
      ∃ (g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (g'L : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (φL : WhitneyClass (torus (range ∘ leftLower L H j)) (torus (range ∘ bandCurve GB (v', 0)))
          gL g'L) (ν μ : ℤ),
        g'R ∈ torus (range ∘ (cappedBased L H j).lower) ∩ torus (range ∘ a') ∧ g'L ∈ torus (range ∘
            leftLower L H j) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
        g'.1 = castTuple hn (gluePair (inclusion L H) (g'R, g'L)) ∧
        (∃ uL, uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ leftLower L H j)) (torus (range ∘ bandCurve GB (v', 0))) gL g'L φL) ∧
        IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
            hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
            hxx hx' h3).curve 2) φ μ ∧
        IsMaslovIndex (range ∘ leftLower L H j) (range ∘ bandCurve GB (v', 0)) φL ν ∧ ν ≤ μ ∧ 1 ≤ μ
            ∧
        ∀ r : GluedSurface L H, r ∈ leftPart L H ∪ {gluedBasepoint L H} →
          r ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v' a') → ∀ k : ℤ,
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘
              (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
            (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
              h3).curve 2) (id r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
              hxx hx' h3).Surface) φ k →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ leftLower L H j) (range ∘ bandCurve
              GB (v', 0)) r φL k)
    (htri : ∀ (xR yR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (xL yL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
      xR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) →
      yR ∈ torus (range ∘ a) ∩ torus (range ∘ a') →
      xL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) →
      yL ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) →
      ∀ (x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 0
          1) (y : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).Generator 1 2) (z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).Generator 0 2)
        (c : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).TriClass x y
          z),
      x.1 = castTuple hn (gluePair (inclusion L H) (xR, xL)) → y.1 = castTuple hn (gluePair
          (inclusion L H) (yR, yL)) →
      (∀ q : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, q ∈
        neckMarks L H → IsTriangleMultiplicity q c 0) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) F₀ c,
      ∃ (wR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (wL : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (χL : TriangleClass (torus (range ∘ (leftBased L H i).lower))
          (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0))) xL yL wL),
        wR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a') ∧
        wL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
        z.1 = castTuple hn (gluePair (inclusion L H) (wR, wL)) ∧
        (∀ q : (leftBased L H i).Surface, q ∈ leftPart L H ∪ {gluedBasepoint L H} →
          q ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
            circleSet (pushedWith L H GB v' a') → ∀ k : ℤ,
          IsTriangleMultiplicity (id q : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
              hx hxx hx' h3).Surface) c k → IsTriangleMultiplicity q χL k) ∧
        ∀ μ ν, IsTriangleIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
            hx hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd
            hd' hx hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L
            H)) hd hd' hx hxx hx' h3).curve 2) c μ →
          IsTriangleIndex (range ∘ (leftBased L H i).lower) (range ∘ bandCurve GB (v, 0))
            (range ∘ bandCurve GB (v', 0)) χL ν → ν ≤ μ)
    {O O' Qx : Set (GluedSurface L H)} (hO : O.Finite) (hO' : O'.Finite) (hQx : Qx.Finite)
    (hbpO : gluedBasepoint L H ∈ O) (hOU : O ⊆ leftPart L H ∪ {gluedBasepoint L H})
    (hO'U : O' ⊆ leftPart L H) (hQxU : Qx ⊆ leftPart L H)
    (hOoff : Disjoint (O ∪ O' ∪ Qx) (circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a')))
    (hrigid : ∀ k : Fin 3, ∀ A B : Fin L.genus → Circle → GluedSurface L H,
      (A, B) = (![(leftLower L H i, bandCurve GB (v, 0)),
        (bandCurve GB (v, 0), bandCurve GB (v', 0)),
        (leftLower L H i, bandCurve GB (v', 0))] k :
        (Fin L.genus → Circle → GluedSurface L H) × _) →
      ∀ g g', g ∈ torus (range ∘ A) ∩ torus (range ∘ B) →
        g' ∈ torus (range ∘ A) ∩ torus (range ∘ B) →
      ∀ φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) g g',
        (∀ q : (leftBased L H i).Surface, q ∈ O' ∪ {gluedBasepoint L H} →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ A) (range ∘ B)
            (id q : GluedSurface L H) φ 0) →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ A)) (torus (range ∘ B)) g g' φ, ∀ z z', u z = u z')
    (htests : ∀ vL ∈ torus (range ∘ (leftBased L H i).lower) ∩
        torus (range ∘ bandCurve GB (v', 0)),
      ∀ (ψ : TriangleClass (torus (range ∘ (leftBased L H i).lower))
          (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0)))
          (SymmetricProductSpace.mk xs)
          (SymmetricProductSpace.mk (topPoint GB (v, 0) (v', 0))) vL) (ν : ℤ),
        IsTriangleIndex (range ∘ (leftBased L H i).lower) (range ∘ bandCurve GB (v, 0))
          (range ∘ bandCurve GB (v', 0)) ψ ν → ν ≤ 0 →
        (∀ p ∈ O, ∀ n, IsTriangleMultiplicity p ψ n → 0 ≤ n) →
        IsTriangleMultiplicity (gluedBasepoint L H) ψ 0 →
        vL = SymmetricProductSpace.mk ys ∧ ∀ q ∈ Qx ∪ O', IsTriangleMultiplicity q ψ 0)
    {k : ℕ} {wb : Fin k → GluedSurface L H}
    {A B C : Fin (H.genus + L.genus) → Circle → GluedSurface L H}
    {KR : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) H.genus,
      TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x}
    {Jb : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) (H.genus + L.genus),
      TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) x}
    (hwb : range wb = Qx ∪ neckMarks L H)
    (hA : ∃ e : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
      ∀ o, range ((gluedBased L H).lower o) = range (A (e o)))
    (hB : ∃ e : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
      ∀ o, range (pushedWith L H GB v a o) = range (B (e o)))
    (hC : ∃ e : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
      ∀ o, range (pushedWith L H GB v' a' o) = range (C (e o)))
    (hblk : IsTriangleBlock (inclusion L H) (leftPart L H) (cappedBased L H i).lower a a'
      (cappedBased L H i).w A B C wb (leftLower L H i) (bandCurve GB (v, 0) ∘ σ)
      (bandCurve GB (v', 0) ∘ σ) xs (fun l => topPoint GB (v, 0) (v', 0) (σ l)) ys Ψ KR Jb)
    (hFJ : F₀ = fun z => castStructure hn (Jb z))
    (ΔR : MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i)) hca hca' hcx
      hcxx hcx' hc3))
    {PR : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (withTriple (isDiagramFamily_lower (cappedBased L H i))
        hca hca' hcx hcxx hcx' hc3).d → ℂ)
      (SymmetricProductSpace (withTriple (isDiagramFamily_lower (cappedBased L H i)) hca hca' hcx
        hcxx hcx' hc3).Surface (withTriple (isDiagramFamily_lower (cappedBased L H i)) hca hca' hcx
        hcxx hcx' hc3).d)}
    (hPR : ∀ o, IsNearlySymmetricPathFor SymmetricProductSpace.mk ΔR.nearDiagonal ΔR.metric (PR o))
    (hKR : IsTriangleFamily (range ∘ (withTriple (isDiagramFamily_lower (cappedBased L H i)) hca
      hca' hcx hcxx hcx' hc3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (cappedBased L H
      i)) hca hca' hcx hcxx hcx' hc3).curve 1) (range ∘
      (withTriple (isDiagramFamily_lower (cappedBased L H i)) hca hca' hcx hcxx hcx' hc3).curve 2)
      ΔR.marked ΔR.nearDiagonal ΔR.metric (PR 0) (PR 1) (PR 2) T KR)
    (hregR : HasRegularTriangles (S := GluedSurface L H)
      (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a') 4 KR)
    {θ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 1 2}
        {yR : SymmetricProductSpace (gluedBased L H).Surface H.genus}
    (hyR : yR ∈ torus (range ∘ a) ∩ torus (range ∘ a'))
    (hθ : θ.1 = castTuple hn (gluePair (inclusion L H) (yR, SymmetricProductSpace.mk (topPoint GB
      (v, 0) (v', 0)))))
    {R : Set ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 0
        2)}
    (hthr : ∀ (x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 1) (z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 2) (f : GluedSurface L H → ℤ),
      z ∈ R → HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower
        (pushedWith L H GB v a) (pushedWith L H GB v' a') x.1 θ.1 z.1 f →
      (∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (pushedWith L H GB v a) ∪
        circleSet (pushedWith L H GB v' a'), 0 ≤ f q) →
      f (gluedBasepoint L H) = 0 → ∀ q ∈ neckMarks L H, f q = 0)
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
    (hFlim : Tendsto F atTop (𝓝 F₀)) (hJlim : Tendsto (fun n => J n 1) atTop (𝓝 (P 1))) :
    ∀ᶠ n in atTop, ∀ (x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).Generator 0 1) (z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
        hx' h3).Generator 0 2)
      (xR zR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (zL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
      xR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) →
      x.1 = castTuple hn (gluePair (inclusion L H) (xR, SymmetricProductSpace.mk xs)) →
      (∀ p ∈ points zR, p ∈ rightPart L H) → (∀ p ∈ points zL, p ∈ leftPart L H) →
      z.1 = castTuple hn (gluePair (inclusion L H) (zR, zL)) → z ∈ R →
      (zL = SymmetricProductSpace.mk ys →
        (rigidTriangles (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
          hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).curve 2) (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).w (F n)
          x.1 θ.1 z.1).ncard =
        (rigidTriangles (S := GluedSurface L H) (range ∘ (cappedBased L H i).lower)
          (range ∘ a) (range ∘ a') (cappedBased L H i).w KR xR yR zR).ncard) ∧
      (zL ≠ SymmetricProductSpace.mk ys →
        (rigidTriangles (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
          hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).curve 2) (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).w (F n)
          x.1 θ.1 z.1).ncard = 0) := by
  classical
  have hneck := disjoint_neckMarks_pushed hGL h h' hv hv'
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hsrc : ∀ {c : Fin H.genus → Circle → GluedSurface L H}, IsRightNode L H Qw c →
      ∀ {g : SymmetricProductSpace (gluedBased L H).Surface H.genus}, g ∈ torus (range ∘ c) →
      ∀ p ∈ points g, p ∈ rightPart L H := fun {c} hc {g} hg p hp =>
    hKW (mem_of_mem_torus (range_subset_rightCore hc) hg p hp)
  have hleftU : ∀ {u : ℝ}, |u| < 1 / 2 →
      ∀ {g : SymmetricProductSpace (gluedBased L H).Surface L.genus},
      g ∈ torus (range ∘ bandCurve GB (u, 0)) → ∀ p ∈ points g, p ∈ leftPart L H :=
    fun {u} hu {g} hg p hp => hCU (interior_subset
      (mem_of_mem_torus (range_bandCurve_subset_interior hGL hu) hg p hp))
  -- the pair of a tuple is determined
  have hinj : ∀ {p p' : SymmetricProductSpace (gluedBased L H).Surface H.genus}
      {q q' : SymmetricProductSpace (gluedBased L H).Surface L.genus},
      (∀ r ∈ points p, r ∈ rightPart L H) → (∀ r ∈ points q, r ∈ leftPart L H) →
      (∀ r ∈ points p', r ∈ rightPart L H) → (∀ r ∈ points q', r ∈ leftPart L H) →
      castTuple hn (gluePair (inclusion L H) (p, q)) = castTuple hn (gluePair (inclusion L H)
          (p', q')) → p = p' ∧ q = q' := fun {p p' q q'} h₁ h₂ h₃ h₄ he =>
    Prod.ext_iff.1 (injOn_gluePair hblk.disjointU (x₁ := (p, q)) ⟨h₁, h₂⟩ (x₂ := (p', q')) ⟨h₃, h₄⟩
      (SymmetricProductSpace.ext (((points_castTuple hn _).symm.trans (congrArg points he)).trans
        (points_castTuple hn _))))
  have htop : SymmetricProductSpace.mk (topPoint GB (v, 0) (v', 0)) ∈
      torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) :=
    ⟨⟨_, fun k => (Isotopy.topPoint_mem hGL.bands (v, 0) (v', 0) k).1, rfl⟩,
      ⟨_, fun k => (Isotopy.topPoint_mem hGL.bands (v, 0) (v', 0) k).2, rfl⟩⟩
  have htopσ : SymmetricProductSpace.mk (fun l => topPoint GB (v, 0) (v', 0) (σ l)) =
      SymmetricProductSpace.mk (topPoint GB (v, 0) (v', 0)) :=
    ((SymmetricProductSpace.mk_eq_mk_iff (topPoint GB (v, 0) (v', 0))
      (fun l => topPoint GB (v, 0) (v', 0) (σ l))).2 ⟨σ, rfl⟩).symm
  have hnfin := (neckMarks_spec L H).1
  obtain ⟨kN, wN, -, hwN⟩ := hnfin.fin_param
  obtain ⟨ks, ws, -, hws⟩ := ((hQx.union hO').union hnfin).fin_param
  have hbpN : gluedBasepoint L H ∈ neckMarks L H := Or.inl rfl
  have hoff : ∀ q : GluedSurface L H, q ∈ Qx ∪ O' ∪ neckMarks L H →
      q ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
        circleSet (pushedWith L H GB v' a') := by
    rintro q ((hq | hq) | hq)
    exacts [disjoint_left.1 hOoff (Or.inr hq), disjoint_left.1 hOoff (Or.inl (Or.inr hq)),
      disjoint_left.1 hneck hq]
  have hlow : circleSet ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).curve 0) = circleSet (lowerCircle L H) :=
    (lowerIndex L H).surjective.iUnion_comp fun a => range (lowerCircle L H a)
  have hwsN : ∀ o, (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
      hx' h3).Surface) ∉ ⋃ l, familySet (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
      hx hxx hx' h3).curve l := fun o hq => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hq
    refine hoff _ (hws ▸ mem_range_self o) ?_
    fin_cases l
    exacts [Or.inl (Or.inl (hlow ▸ hl)), Or.inl (Or.inr hl), Or.inr hl]
  have hbase : range (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).w ⊆
      range fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
      hx' h3).Surface) := by
    rintro _ ⟨m, rfl⟩
    have hmem : gluedBasepoint L H ∈ range ws := by rw [hws]; exact Or.inr hbpN
    obtain ⟨o, ho⟩ := hmem
    exact ⟨o, ho⟩
  -- a free disc vanishes at the neck and the rigidity points
  have hz : ∀ {p q : Fin 3} {g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).Generator p q} {φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).DiscClass g g'},
      IsWFree (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve p) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve q) (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L
          H)) hd hd' hx hxx hx' h3).Surface)) φ →
      ∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface, r ∈
          Qx ∪ O' ∪ neckMarks L H →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘
          (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve p) (range
          ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve q) r φ
        0 := fun hφ r hr => multiplicity_eq_zero_of_isWFree hφ (hws.symm ▸ hr)
  have hrz : ∀ q : (leftBased L H i).Surface, q ∈ O' ∪ {gluedBasepoint L H} →
      q ∈ Qx ∪ O' ∪ neckMarks L H ∧ q ∈ leftPart L H ∪ {gluedBasepoint L H} := by
    rintro q (hq | rfl)
    exacts [⟨Or.inl (Or.inr hq), Or.inl (hO'U hq)⟩, ⟨Or.inr hbpN, Or.inr rfl⟩]
  let Start : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 0
      1 → (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 1 2 →
      Prop := fun x y =>
    (∃ xR, xR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a) ∧
      x.1 = castTuple hn (gluePair (inclusion L H) (xR, SymmetricProductSpace.mk xs))) ∧
    ∃ yR, yR ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧
      y.1 = castTuple hn (gluePair (inclusion L H) (yR, SymmetricProductSpace.mk
          (topPoint GB (v, 0) (v', 0))))
  have hxsU := hleftU hv hxs.2
  have htopU := hleftU hv htop.1
  have hyRU := hsrc h hyR.1
  have hd₁ : ∀ (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 1) (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).DiscClass g g'),
      IsWFree (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 1) (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L
          H)) hd hd' hx hxx hx' h3).Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 0) (torus
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
          0))
        (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 1)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd
          hd' hx hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H))
          hd hd' hx hxx hx' h3).curve 1) φ ν :=
    fun g g' φ hφ u hu hne => by
      obtain ⟨j, gR, gL, hgR, hgL, -, hg⟩ := exists_glue_eq_pushedGenerator hGL h hv hd hx hn g
      obtain ⟨-, -, -, -, μ, -, -, -, -, hμ, -, -, h1, -⟩ := hdisc₁ j g g' φ gR gL hgR hgL hg
        (fun r hr => hz hφ r (Or.inr hr)) u hu hne
      exact ⟨μ, h1, hμ⟩
  have hd₃ : ∀ (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 2) (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).DiscClass g g'),
      IsWFree (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 2) (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L
          H)) hd hd' hx hxx hx' h3).Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 2) (torus
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
          0))
        (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 2)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd
          hd' hx hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H))
          hd hd' hx hxx hx' h3).curve 2) φ ν :=
    fun g g' φ hφ u hu hne => by
      obtain ⟨j, gR, gL, hgR, hgL, -, hg⟩ := exists_glue_eq_pushedGenerator hGL h' hv' hd' hx' hn g
      obtain ⟨-, -, -, -, μ, -, -, -, -, hμ, -, -, h1, -⟩ := hdisc₃ j g g' φ gR gL hgR hgL hg
        (fun r hr => hz hφ r (Or.inr hr)) u hu hne
      exact ⟨μ, h1, hμ⟩
  have hd₂ : ∀ (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 1 2) (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).DiscClass g g'),
      IsWFree (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 2) (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L
          H)) hd hd' hx hxx hx' h3).Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 1) (torus
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
          1))
        (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 2)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd
          hd' hx hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H))
          hd hd' hx hxx hx' h3).curve 2) φ ν :=
    fun g g' φ hφ u hu hne => by
      obtain ⟨-, -, -, -, -, -, μ, -, -, -, -, -, -, -, hμ, -, -, h1, -⟩ :=
        hdisc₂ g g' φ (fun r hr => hz hφ r (Or.inr hr)) u hu hne
      exact ⟨μ, h1, hμ⟩
  -- discs keep the starts
  have hend : ∀ {A B : Fin L.genus → Circle → GluedSurface L H}
      {g g' : SymmetricProductSpace (gluedBased L H).Surface L.genus}
      {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) g g'}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface L.genus)},
      u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ A)) (torus (range ∘ B)) g g' φ → (∀ z z', u z = u z') → g = g' :=
    fun hu hc => by
      have hW := hu.2.choose
      exact (hW.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans
        ((hc _ _).trans (hW.2.1 ⟨Complex.I, by simp⟩ rfl))
  have hs₁ : ∀ (g g' : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 1) (h0 : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
      hx' h3).Generator 1 2) (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
      hx' h3).DiscClass g g'),
      IsWFree (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 1) (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L
          H)) hd hd' hx hxx hx' h3).Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 0) (torus
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
          0))
        (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 1)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      Start g h0 → Start g' h0 := fun g g' h0 φ hφ u hu hne ⟨⟨gR, hgR, hg⟩, hy⟩ => by
    obtain ⟨g'R, g'L, φL, ν, μ, hg'R, hg'L, hg', ⟨uL, huL⟩, -, -, -, -, hm⟩ :=
      hdisc₁ i g g' φ gR _ hgR hxs hg (fun r hr => hz hφ r (Or.inr hr)) u hu hne
    have he := hend huL (hrigid 0 _ _ rfl _ _ hxs hg'L φL (fun q hq => hm q (hrz q hq).2
      (fun hh => hoff q (hrz q hq).1 (Or.inl hh)) 0 (hz hφ q (hrz q hq).1)) uL huL)
    exact ⟨⟨g'R, hg'R, he ▸ hg'⟩, hy⟩
  have hs₂ : ∀ (g : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 1) (h0 h1 : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
      hx' h3).Generator 1 2) (φ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
      hx' h3).DiscClass h0 h1),
      IsWFree (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 2) (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L
          H)) hd hd' hx hxx hx' h3).Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 1) (torus
          (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve
          1))
        (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 2)) h0.1 h1.1 φ, (∃ z z', u z ≠ u z') →
      Start g h0 → Start g h1 := fun g h0 h1 φ hφ u hu hne ⟨hx0, yR', hyR', hy⟩ => by
    obtain ⟨gR, g'R, gL, g'L, φL, ν, μ, hgR, hg'R, hgL, hg'L, hg, hg', ⟨uL, huL⟩, -, -, -, -, hm⟩ :=
      hdisc₂ h0 h1 φ (fun r hr => hz hφ r (Or.inr hr)) u hu hne
    obtain ⟨rfl, rfl⟩ := hinj (hsrc h hgR.1) (hleftU hv hgL.1) (hsrc h hyR'.1) htopU
      (hg.symm.trans hy)
    have he := hend huL (hrigid 1 _ _ rfl _ _ hgL hg'L φL (fun q hq => hm q (hrz q hq).2
      (fun hh => hoff q (hrz q hq).1 (hh.elim (fun h => Or.inl (Or.inr h)) Or.inr)) 0
      (hz hφ q (hrz q hq).1)) uL huL)
    exact ⟨hx0, g'R, hg'R, he ▸ hg'⟩
  -- the points of the block
  have hsub : ∀ o, ∃ o', ws o' = wb o := fun o => by
    have : wb o ∈ range ws := by
      rw [hws]
      rcases (hwb ▸ mem_range_self o : wb o ∈ Qx ∪ neckMarks L H) with h | h
      exacts [Or.inl (Or.inl h), Or.inr h]
    exact this
  have hfreeb : ∀ {x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 1} {y : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 1 2} {z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 2}
      {c : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).TriClass x y
          z}, IsWFreeTriangle (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased
          L H)) hd hd' hx hxx hx' h3).Surface)) c →
      IsWFreeTriangle (fun o => (id (wb o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd
          hd' hx hxx hx' h3).Surface)) c := fun hc o n => by
    obtain ⟨o', ho⟩ := hsub o
    show IsTriangleMultiplicity (id (wb o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd
        hd' hx hxx hx' h3).Surface) _ n ↔ _
    rw [← ho]
    exact hc o' n
  have hreg : ∀ (x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 1) (y : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 1 2) (z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Generator 0 2)
      (c : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).TriClass x y
        z) (μ : ℤ), Start x y → μ ≤ 0 →
      IsWFreeTriangle (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd
          hd' hx hxx hx' h3).Surface)) c →
      IsTriangleIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
          hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).curve 2) c μ →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) F₀ c,
        IsRegularTriangle 4 F₀ (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H))
            hd hd' hx hxx hx' h3).curve 0)) (torus (range ∘ (withTriple (isDiagramFamily_lower
            (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1))
          (torus (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
            h3).curve 2)) x.1 y.1 z.1 u := by
    rintro x y z c μ ⟨⟨xR, hxR, hx0⟩, yR', hyR', hy⟩ hμ0 hc hμ u hu
    rw [← htopσ] at hy
    exact IsTriangleBlock.isRegularTriangle_of_start (DR :=
        (withTriple (isDiagramFamily_lower (cappedBased L H i)) hca hca' hcx hcxx hcx' hc3)) (D :=
        (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3)) ΔR (by decide)
      (by decide) (by decide) hPR hKR Δ (by decide) (by decide) (by decide) hP hF₀
      (iR := 0) (jR := 1) (lR := 2) (i := 0) (j := 1) (l := 2)
      hblk (p := 4) (by norm_num) (by norm_num) hn hA hB hC hFJ
      (fun x y v c μ _ _ _ u hu => hregR _ _ _ c u hu)
      (xR := ⟨xR, hxR⟩) (yR := ⟨yR', hyR'⟩) (hsrc h hxR.2) (hsrc h hyR'.1) hx0 hy (hfreeb hc)
      hμ0 hμ hu
  have hOfin : (O ∪ O' ∪ Qx).Finite := (hO.union hO').union hQx
  have hQsub : Qx ∪ O' ⊆ O ∪ O' ∪ Qx := by
    rintro q (hq | hq)
    exacts [Or.inr hq, Or.inl (Or.inr hq)]
  have hOsub : O ∪ O' ∪ Qx ⊆ leftPart L H ∪ {gluedBasepoint L H} := by
    rintro q ((hq | hq) | hq)
    exacts [hOU hq, Or.inl (hO'U hq), Or.inl (hQxU hq)]
  have hfree : ∀ᶠ n in atTop, ∀ (x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).Generator 0 1) (y : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).Generator 1 2)
      (z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 0 2)
        (c : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).TriClass x y
        z), Start x y → (y = θ ∧ z ∈ R) →
      IsWFreeTriangle (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).w c
          →
      IsTriangleIndex (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
          hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).curve 2) c 0 →
      (triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (F n) c).Nonempty →
      IsWFreeTriangle (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd
          hd' hx hxx hx' h3).Surface)) c := by
    filter_upwards [eventually_forall_multiplicity_eq_zero_upper (i := i) (hb := hb) (hc := hc)
      (hab := hab) (hbc := hbc) (hac := hac) (hl3 := hl3) hadm Δ hn hP hF₀ hneck
      (fun g g' φ gR gL hgR hg hφ u hu hne => by
        obtain ⟨g'R, g'L, φL, ν, μ, hg'R, hg'L, hg', -, hμ, hν, hle, -, hm⟩ :=
          hdisc₁ i g g' φ gR gL.1 hgR gL.2 hg hφ u hu hne
        exact ⟨g'R, ⟨g'L, hg'L⟩, φL, hg'R, hg', fun μ' ν' h₁ h₂ => by
          obtain rfl : μ' = μ := (TR.existsUnique_isMaslovIndex
              (D := (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).pair
              0 1 (by decide)) φ).unique h₁ hμ
          obtain rfl : ν' = ν := (TR.existsUnique_isMaslovIndex
              (D := (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
              hl3).pair 0 1 (by decide)) (x := gL)
              (y := ⟨g'L, hg'L⟩) φL).unique h₂ hν
          exact hle, fun r hr hr' m h => hm r hr (fun h => hr' (Or.inl h)) m h⟩)
      (fun g g' φ gR gL hgR hg hφ u hu hne => by
        obtain ⟨gR', g'R, gL', g'L, φL, ν, μ, hgR', hg'R, hgL', hg'L, hg₀, hg', -, hμ, hν, hle, -,
          hm⟩ := hdisc₂ g g' φ hφ u hu hne
        obtain ⟨rfl, rfl⟩ := hinj (hsrc h hgR'.1) (hleftU hv hgL'.1) (hsrc h hgR.1)
          (hleftU hv gL.2.1) (hg₀.symm.trans hg)
        exact ⟨g'R, ⟨g'L, hg'L⟩, φL, hg'R, hg', fun μ' ν' h₁ h₂ => by
          obtain rfl : μ' = μ := (TR.existsUnique_isMaslovIndex
              (D := (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).pair
              1 2 (by decide)) φ).unique h₁ hμ
          obtain rfl : ν' = ν := (TR.existsUnique_isMaslovIndex
              (D := (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
              hl3).pair 1 2 (by decide)) (x := gL)
              (y := ⟨g'L, hg'L⟩) φL).unique h₂ hν
          exact hle, fun r hr hr' m h => hm r hr
            (fun h => hr' (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) m h⟩)
      (fun g g' φ gR gL hgR hg hφ u hu hne => by
        obtain ⟨g'R, g'L, φL, ν, μ, hg'R, hg'L, hg', -, hμ, hν, hle, -, hm⟩ :=
          hdisc₃ i g g' φ gR gL.1 hgR gL.2 hg hφ u hu hne
        exact ⟨g'R, ⟨g'L, hg'L⟩, φL, hg'R, hg', fun μ' ν' h₁ h₂ => by
          obtain rfl : μ' = μ := (TR.existsUnique_isMaslovIndex
              (D := (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).pair
              0 2 (by decide)) φ).unique h₁ hμ
          obtain rfl : ν' = ν := (TR.existsUnique_isMaslovIndex
              (D := (withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
              hl3).pair 0 2 (by decide)) (x := gL)
              (y := ⟨g'L, hg'L⟩) φL).unique h₂ hν
          exact hle, fun r hr hr' m h => hm r hr
            (fun h => hr' (h.elim (fun h => Or.inl (Or.inl h)) Or.inr)) m h⟩)
      (fun x y z c xR yR xL yL hxR hyR hx0 hy0 hc u hu => by
        obtain ⟨wR, wL, χL, hwR, hwL, hz0, hm, hle⟩ :=
          htri xR yR xL.1 yL.1 hxR hyR xL.2 yL.2 x y z c hx0 hy0 hc u hu
        exact ⟨wR, ⟨wL, hwL⟩, χL, hwR, hz0, hle, hm⟩)
      hOfin hQsub hOsub (Or.inl (Or.inl hbpO)) hOoff ⟨SymmetricProductSpace.mk xs, hxs⟩
      ⟨SymmetricProductSpace.mk (topPoint GB (v, 0) (v', 0)), htop⟩
      (fun zL cL ν hν hν0 hpos hbp => (htests zL.1 zL.2 cL ν hν hν0
        (fun p hp n hn => hpos p (Or.inl (Or.inl hp)) n hn) hbp).2)
      hJ hF hFlim] with n hn' x y z c hs he hc hμ hne
    obtain ⟨⟨xR, hxR, hx0⟩, -⟩ := hs
    obtain ⟨rfl, hzR⟩ := he
    obtain ⟨u, hu⟩ := id hne
    obtain ⟨f, hf, hfw, hnn, hfm⟩ :=
      FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli Δ (hF n) hc hu
    have hf0 := hthr x z f hzR hf
      (fun q hq => hnn q ⟨⟨trivial, fun h => hq (Or.inl h)⟩, fun h => hq (Or.inr h)⟩)
      (hfw _ ⟨⟨0, Nat.one_pos⟩, rfl⟩)
    have hneck0 : ∀ r : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).Surface, r ∈ neckMarks L H → IsTriangleMultiplicity r c 0 :=
      fun r hr => by
        have hr' := disjoint_left.1 hneck hr
        exact (hfm r (fun h => hr' (Or.inl (Or.inl (hlow ▸ h)))) (fun h => hr' (Or.inl (Or.inr h)))
          (fun h => hr' (Or.inr h)) 0).2 (hf0 r hr).symm
    have hall : ∀ o, IsTriangleMultiplicity (id (ws o) :
        (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface) c 0 :=
        fun o => by
      rcases (hws ▸ mem_range_self o : ws o ∈ Qx ∪ O' ∪ neckMarks L H) with hq | hq
      exacts [hn' x _ z c xR yR hxR hyR hx0 hθ hneck0 hμ hne _ hq, hneck0 _ hq]
    exact fun o n => ⟨fun hn0 => (existsUnique_isTriangleMultiplicity
      ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle
        (hwsN o) 0) ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).notMem_circle (hwsN o) 1)
      ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle
        (hwsN o) 2) c).unique hn0 (hall o), fun h => h ▸ hall o⟩
  filter_upwards [eventually_ncard_rigidTriangles_eq_at (p := 4) Δ (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) hadm hwsN hbase hP hF₀ hd₁ hd₂ hd₃ hs₁ hs₂ hreg hJ hF
    hFlim hJlim (End := fun _ y z => y = θ ∧ z ∈ R) hfree]
    with n hn' x z xR zR zL hxR hx0 hzR hzL hz0 hR
  rw [hn' x θ z ⟨⟨xR, hxR, hx0⟩, yR, hyR, hθ⟩ ⟨rfl, hR⟩]
  have hset : rigidTriangles (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
      hxx hx' h3).curve 2)
      (fun o => (id (ws o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).Surface)) F₀ x.1 θ.1 z.1 =
      rigidTriangles (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).curve 0) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx
          hx' h3).curve 1) (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx
          hxx hx' h3).curve 2)
      (fun o => (id (wb o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
        h3).Surface)) F₀ x.1 θ.1 z.1 := by
    refine Subset.antisymm (fun u ⟨c, hfr, hμ, hu⟩ => ⟨c, hfreeb hfr, hμ, hu⟩)
      fun u ⟨c, hfr, hμ, hu⟩ => ⟨c, ?_, hμ, hu⟩
    have hcN : IsWFreeTriangle (fun o => (id (wN o) : (withTriple (isDiagramFamily_lower (gluedBased
        L H)) hd hd' hx hxx hx' h3).Surface)) c := fun o n => by
      have : wN o ∈ range wb := by
        rw [hwb]
        exact Or.inr (hwN ▸ mem_range_self o)
      obtain ⟨o', ho⟩ := this
      show IsTriangleMultiplicity (id (wN o) : (withTriple (isDiagramFamily_lower (gluedBased L H))
          hd hd' hx hxx hx' h3).Surface) _ n ↔ _
      rw [← ho]
      exact hfr o' n
    obtain ⟨wR, wL, χL, hwR, hwL, hz', hm, hle⟩ := htri xR yR _ _ hxR hyR hxs htop x θ z c hx0 hθ
      (fun q hq => by
        obtain ⟨o, rfl⟩ := hwN.symm ▸ hq
        exact (hcN o 0).2 rfl) u hu
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex
        ((withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
        hl3).isCurveFamily_curve 0)
      ((withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
        hl3).isCurveFamily_curve 1) ((withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab
        hbc hac hl3).isCurveFamily_curve 2) ((withTriple (isDiagramFamily_lower (leftBased L H i))
        hb hc hab hbc hac hl3).transverse 0 1 (by decide))
      ((withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac hl3).transverse 1 2
        (by decide)) ((withTriple (isDiagramFamily_lower (leftBased L H i)) hb hc hab hbc hac
        hl3).transverse 0 2 (by decide)) χL
    exact (isWFreeTriangle_of_thinLeft Δ hn i hF₀ hneck hOU
      (union_subset hQxU hO'U) (hOoff.mono_left fun q hq => Or.inl (Or.inl hq))
      (hOoff.mono_left hQsub) hws htests hwN hcN hu le_rfl ((hμ 0).2 rfl)
      ⟨wR, wL, χL, ν, hwR, hwL, hz', hν, fun μ' h => hle μ' ν h hν, hm⟩).1
  rw [hset, hx0, hθ, hz0, ← htopσ, hFJ]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · subst he
    exact hblk.ncard_rigidTriangles_castTuple hn hA hB hC (hsrc h hxR.2) hyRU hzR
  · refine (congrArg Set.ncard (Set.not_nonempty_iff_eq_empty.1 fun hne => ?_)).trans
      (Set.ncard_empty _)
    obtain ⟨vR, -, hvs, hv0⟩ := hblk.exists_eq_of_rigid hn hA hB hC (hsrc h hxR.2) hyRU hne
    exact he (hinj hzR hzL hvs (hleftU hv' hys.2) hv0).2

end FloerTheory.BorderedUniqueness

end
