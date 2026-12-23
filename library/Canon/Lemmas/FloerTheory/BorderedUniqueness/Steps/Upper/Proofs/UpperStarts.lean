/-
Triangles from starts over a left generator keep to the thin triangles on the left.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleEnergy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftBased
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock

/-!
# Triangles from starts over a left generator

Let a triangle of two pushed families avoid the neck marks, have index at most zero, and have a
left factor with the same multiplicities on the left side and at most its index, and let the left
classes of index at most zero that are non-negative at test points be thin.  Then the triangle
avoids the points that the thin triangles avoid, and its third vertex is over theirs.

## Main results

* `FloerTheory.BorderedUniqueness.isWFreeTriangle_of_thinLeft`: the statement.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve topPoint)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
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

/-- **Starts over a left generator.**  A triangle from such a start that avoids the neck marks and
has index at most zero avoids the test points of the thin triangles and ends over their third
vertices. -/
theorem isWFreeTriangle_of_thinLeft
    (Δ : MultiAnalyticData
      (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3))
    (hn : H.genus + L.genus = (gluedBased L H).d) (i : Fin 2)
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    {T : ℝ} {F : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hF : IsTriangleFamily
      (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
      (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
      (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F)
    (hneck : Disjoint (neckMarks L H) (circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a')))
    {xL yL : SymmetricProductSpace (gluedBased L H).Surface L.genus}
    {wthin : SymmetricProductSpace (gluedBased L H).Surface L.genus}
    {O Q : Set (GluedSurface L H)}
    (hO : O ⊆ leftPart L H ∪ {gluedBasepoint L H})
    (hQ : Q ⊆ leftPart L H)
    (hOoff : Disjoint O (circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
      circleSet (pushedWith L H GB v' a')))
    (hQoff : Disjoint Q (circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
      circleSet (pushedWith L H GB v' a')))
    {k : ℕ} {w : Fin k → GluedSurface L H} (hw : range w = Q ∪ neckMarks L H)
    (htests : ∀ vL ∈ torus (range ∘ (leftBased L H i).lower) ∩
        torus (range ∘ bandCurve GB (v', 0)),
      ∀ (ψ : TriangleClass (torus (range ∘ (leftBased L H i).lower))
          (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0))) xL yL vL)
        (ν : ℤ),
        IsTriangleIndex (range ∘ (leftBased L H i).lower) (range ∘ bandCurve GB (v, 0))
          (range ∘ bandCurve GB (v', 0)) ψ ν → ν ≤ 0 →
        (∀ p ∈ O, ∀ n, IsTriangleMultiplicity p ψ n → 0 ≤ n) →
        IsTriangleMultiplicity (gluedBasepoint L H) ψ 0 →
        vL = wthin ∧ ∀ q ∈ Q, IsTriangleMultiplicity q ψ 0)
    {x : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 0 1}
    {y : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 1 2}
    {z : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Generator 0 2}
    {c : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).TriClass x y z}
    {kN : ℕ} {wN : Fin kN → (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
      h3).Surface}
    (hwN : range wN = neckMarks L H) (hc : IsWFreeTriangle wN c)
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) F c) {μ : ℤ} (hμ0 : μ ≤ 0)
    (hμ : IsTriangleIndex (range ∘
      (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
      (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
      (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 2)
      c μ)
    (hfactor : ∃ (wR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (wL : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (χL : TriangleClass (torus (range ∘ (leftBased L H i).lower))
        (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0))) xL yL wL)
      (ν : ℤ),
      wR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a') ∧
      wL ∈ torus (range ∘ (leftBased L H i).lower) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
      z.1 = castTuple hn (gluePair (inclusion L H) (wR, wL)) ∧
      IsTriangleIndex (range ∘ (leftBased L H i).lower) (range ∘ bandCurve GB (v, 0))
        (range ∘ bandCurve GB (v', 0)) χL ν ∧
      (∀ μ', IsTriangleIndex (range ∘
          (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 1)
        (range ∘ (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 2)
        c μ' → ν ≤ μ') ∧
      ∀ q : (leftBased L H i).Surface, q ∈ leftPart L H ∪ {gluedBasepoint L H} →
        q ∉ circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
          circleSet (pushedWith L H GB v' a') → ∀ n : ℤ,
        IsTriangleMultiplicity (id q : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd'
          hx hxx hx' h3).Surface) c n → IsTriangleMultiplicity q χL n) :
    IsWFreeTriangle (fun o =>
        (id (w o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx'
          h3).Surface)) c ∧
      ∃ wR, wR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ a') ∧
        z.1 = castTuple hn (gluePair (inclusion L H) (wR, wthin)) := by
  obtain ⟨wR, wL, χL, ν, hwR, hwL, hz, hν, hle, htr⟩ := hfactor
  have hlow : circleSet ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve 0) = circleSet (lowerCircle L H) :=
    (lowerIndex L H).surjective.iUnion_comp fun a => range (lowerCircle L H a)
  have hoff : ∀ q : GluedSurface L H, q ∉ circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') →
      (id q : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface) ∉ ⋃ l, familySet (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve l := fun q hq h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    refine hq ?_
    fin_cases l
    exacts [Or.inl (Or.inl (hlow ▸ hl)), Or.inl (Or.inr hl), Or.inr hl]
  have hex : ∀ q : GluedSurface L H, q ∉ circleSet (lowerCircle L H) ∪
      circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') →
      ∃! n, IsTriangleMultiplicity (id q : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface) c n := fun q hq =>
    existsUnique_isTriangleMultiplicity ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle (hoff q hq) 0)
      ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle (hoff q hq) 1) ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle (hoff q hq) 2) c
  have hbp : gluedBasepoint L H ∈ neckMarks L H := Or.inl rfl
  obtain ⟨hthin, hzero⟩ := htests wL hwL χL ν hν ((hle μ hμ).trans hμ0)
    (fun p hp n hn => by
      have hp' := disjoint_left.1 hOoff hp
      obtain ⟨m, hm, hmu⟩ := hex p hp'
      have h0 := (Δ.multiplicity_nonneg_of_triangle (i := 0) (j := 1) (l := 2) hF hu
        (hoff p hp') hm).1
      have hmL := htr p (hO hp) hp' m hm
      rwa [(existsUnique_isTriangleMultiplicity (S := (leftBased L H i).Surface)
        (fun k hk => hp' (Or.inl (Or.inl (mem_iUnion.2 ⟨_, hk⟩))))
        (fun k hk => hp' (Or.inl (Or.inr (circleSet_pushedWith.symm ▸
          Or.inl (mem_iUnion.2 ⟨k, hk⟩)))))
        (fun k hk => hp' (Or.inr (circleSet_pushedWith.symm ▸ Or.inl (mem_iUnion.2 ⟨k, hk⟩))))
        χL).unique hn hmL])
    (by
      obtain ⟨o, ho⟩ := hwN.symm ▸ hbp
      exact htr _ (Or.inr rfl) (disjoint_left.1 hneck hbp) 0 (ho ▸ (hc o 0).2 rfl))
  refine ⟨fun o n => ?_, wR, hwR, hthin ▸ hz⟩
  have h0 : IsTriangleMultiplicity (id (w o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface) c 0 ∧
      (id (w o) : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).Surface) ∉ ⋃ l, familySet (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).curve l := by
    rcases (hw ▸ mem_range_self o : w o ∈ Q ∪ neckMarks L H) with h | h
    · have hq := disjoint_left.1 hQoff h
      obtain ⟨m, hm, -⟩ := hex _ hq
      have hmL := htr _ (Or.inl (hQ h)) hq m hm
      have := (existsUnique_isTriangleMultiplicity (S := (leftBased L H i).Surface)
        (fun k hk => hq (Or.inl (Or.inl (mem_iUnion.2 ⟨_, hk⟩))))
        (fun k hk => hq (Or.inl (Or.inr (circleSet_pushedWith.symm ▸
          Or.inl (mem_iUnion.2 ⟨k, hk⟩)))))
        (fun k hk => hq (Or.inr (circleSet_pushedWith.symm ▸ Or.inl (mem_iUnion.2 ⟨k, hk⟩))))
        χL).unique hmL (hzero _ h)
      exact ⟨this ▸ hm, hoff _ hq⟩
    · obtain ⟨o', ho'⟩ := hwN.symm ▸ h
      exact ⟨ho' ▸ (hc o' 0).2 rfl, hoff _ (disjoint_left.1 hneck h)⟩
  exact ⟨fun hn' => (existsUnique_isTriangleMultiplicity ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle h0.2 0)
    ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle h0.2 1) ((withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).notMem_circle h0.2 2) c).unique hn' h0.1, fun hn' => hn' ▸ h0.1⟩

end FloerTheory.BorderedUniqueness

end
