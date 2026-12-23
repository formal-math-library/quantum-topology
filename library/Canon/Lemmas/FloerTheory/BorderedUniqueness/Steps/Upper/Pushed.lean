/-
The upper circles of a glued diagram with the left ones pushed along bands.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Based
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.RightSystems
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# Pushed upper families

In a step of the right piece the middle family has the left β-circles pushed by a small multiple
of the sine along bands in the interior of the left core, and right circles.  Its generators over
a pair of generators of the two pieces have one point near each point of the left one, in given
sets, and the points of the right one.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsLeftBands`: the bands.
* `FloerTheory.BorderedUniqueness.pushedWith`: the families.
* `FloerTheory.BorderedUniqueness.IsPushedPair`: their generators over a pair.

## Main results

* `FloerTheory.BorderedUniqueness.circleSet_pushedWith`: the union of the circles.
* `FloerTheory.BorderedUniqueness.exists_equiv_pushedWith`: the numbering of a block.
* `FloerTheory.BorderedUniqueness.range_pushedWith_zero`: without a push they are the glued upper
  circles.
* `FloerTheory.BorderedUniqueness.IsPushedPair.left_eq`: the pair is determined.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- Bands of the left β-circles in the interior of the left core, with the zeros of the sine on
their middle lines off the glued lower circles. -/
structure IsLeftBands (B : Fin L.genus → ℝ × ℝ → GluedSurface L H) : Prop where
  /-- The bands keep to the interior of the left core. -/
  bands : IsBandFamily (interior (leftCore L H))ᶜ B
  /-- Their middle lines are the left β-circles. -/
  core : ∀ l, range (bandCurve B 0 l) = range (left L H ∘ L.beta l)
  /-- The zeros of the sine are off the glued lower circles. -/
  off : ∀ l u, Real.sin u = 0 → B l (u, 0) ∉ circleSet (gluedBased L H).lower

/-- The left circles pushed along the bands and right circles, as one family. -/
def pushedWith (B : Fin L.genus → ℝ × ℝ → GluedSurface L H) (v : ℝ)
    (c : Fin H.genus → Circle → GluedSurface L H) :
    Fin (gluedBased L H).d → Circle → GluedSurface L H :=
  Sum.elim (bandCurve B (v, 0)) c ∘ upperIndex L H

/-- The tuple `z` has one point in the set of each point of `x` and the points of `y`, and no
others. -/
def IsPushedPair (U : L.Surface → Set (GluedSurface L H))
    (z : SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d) (x : Set L.Surface)
    (y : Set H.Surface) : Prop :=
  ∀ t, SymmetricProductSpace.mk t = z →
    (∀ p ∈ x, ∃! k, t k ∈ U p) ∧ right L H '' y ⊆ range t ∧
      ∀ k, (∃ p ∈ x, t k ∈ U p) ∨ t k ∈ right L H '' y

variable {L H} {B : Fin L.genus → ℝ × ℝ → GluedSurface L H} {v : ℝ}
  {c : Fin H.genus → Circle → GluedSurface L H}

/-- The circles of a pushed family. -/
theorem circleSet_pushedWith :
    circleSet (pushedWith L H B v c) = circleSet (bandCurve B (v, 0)) ∪ circleSet c :=
  ((upperIndex L H).surjective.iUnion_comp fun k =>
    range (Sum.elim (bandCurve B (v, 0)) c k)).trans iUnion_sum

/-- A pushed family lists the right circles and the pushed left ones, each once. -/
theorem exists_equiv_pushedWith :
    ∃ σ : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
      ∀ k, pushedWith L H B v c k = Fin.append c (bandCurve B (v, 0)) (σ k) := by
  refine ⟨(upperIndex L H).trans ((Equiv.sumComm _ _).trans finSumFinEquiv), fun k => ?_⟩
  show Sum.elim (bandCurve B (v, 0)) c (upperIndex L H k) =
    Fin.append c (bandCurve B (v, 0)) (finSumFinEquiv ((upperIndex L H k).swap))
  rcases upperIndex L H k with l | j
  · rw [Sum.swap_inl, finSumFinEquiv_apply_right, Fin.append_right, Sum.elim_inl]
  · rw [Sum.swap_inr, finSumFinEquiv_apply_left, Fin.append_left, Sum.elim_inr]

/-- Without a push the circles are those of the glued diagram. -/
theorem range_pushedWith_zero (hB : IsLeftBands L H B) (k : Fin (gluedBased L H).d) :
    range (pushedWith L H B 0 c k) = range (upperWith L H c k) := by
  show range (Sum.elim (bandCurve B (0, 0)) c (upperIndex L H k)) =
    range (Sum.elim (fun j => left L H ∘ L.beta j) c (upperIndex L H k))
  rcases upperIndex L H k with l | j
  · exact hB.core l
  · rfl

/-- **The left part of a pair is determined** by sets that are disjoint and miss the right
piece's points. -/
theorem IsPushedPair.left_eq {U : L.Surface → Set (GluedSurface L H)}
    {z : SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d} {x x' C : Set L.Surface}
    {y y' : Set H.Surface} (hU : C.Pairwise (Disjoint on U)) (hx : x ⊆ C) (hx' : x' ⊆ C)
    (hy : ∀ p ∈ C, Disjoint (U p) (right L H '' y')) (h : IsPushedPair L H U z x y)
    (h' : IsPushedPair L H U z x' y') : x ⊆ x' := fun p hp => by
  obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective z
  obtain ⟨k, hk, -⟩ := (h t ht).1 p hp
  rcases (h' t ht).2.2 k with ⟨q, hq, hkq⟩ | hr
  · by_contra hpx
    exact disjoint_left.1 (hU (hx hp) (hx' hq) fun e => hpx (e ▸ hq)) hk hkq
  · exact absurd hr (disjoint_left.1 (hy p (hx hp)) hk)

end FloerTheory.BorderedUniqueness

end
