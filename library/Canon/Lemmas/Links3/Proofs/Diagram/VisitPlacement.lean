import Canon.Lemmas.Links3.Proofs.Diagram.Drawings
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Published3.Diagram.Realizes

/-!
# Placements of the crossings of a code on a link

`Canon.LinkDiagram.IsVisitPlacement` puts the two strands through every crossing of a code at the
double points of a link.  It is the part of the official `Published3.Realizes` that concerns the
crossings one by one.  A link realizes a diagram exactly when it is in general position and has such
a placement in which the strand marked `true` is the higher one, the edges lead from each visit to
the next, and the free circles count the components without crossings.  That a code has a placement
only says how many crossings it has.

## Main results

* `Published3.Links.VisitPlacement.realizes_iff`: links that realize a diagram.
* `Published3.Links.VisitPlacement.exists_isVisitPlacement_iff`: links with a placement of a code.
-/

open scoped Manifold
open Real Set Diagram

namespace Published3.Links.VisitPlacement

variable {n : ℕ} {P : PD} {o : P.Orientation}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link realizes a diagram exactly when the strands through the crossings of the code can be
placed on it. -/
theorem realizes_iff_nonempty_visits :
    Realizes L P o ↔ Nonempty ((P.toLinkDiagram o).Visits L.toPeriodOne) := by
  refine ⟨fun ⟨D, hP, hD⟩ => (presents_iff_nonempty_visits hD).1 hP, fun ⟨V⟩ => ?_⟩
  obtain ⟨D, hD⟩ := exists_isProjectionOf_of_isGeneric_toPeriodOne V.generic
  exact ⟨D, (presents_iff_nonempty_visits hD).2 ⟨V⟩, hD⟩

/-- **Links that realize a diagram.**  A link realizes an oriented diagram exactly when it is in
general position and the crossings have a placement on it in which the strand marked `true` is the
higher one, each edge leads from a visit to the next one on the same component, and the free circles
are as many as the components without crossings. -/
theorem realizes_iff :
    Realizes L P o ↔ L.toPeriodOne.IsGeneric ∧
      ∃ strand, (P.toLinkDiagram o).IsVisitPlacement L.toPeriodOne strand ∧
        (∀ c, L.toPeriodOne.curve (strand (c, false)).1 (strand (c, false)).2 2 <
          L.toPeriodOne.curve (strand (c, true)).1 (strand (c, true)).2 2) ∧
        (∀ c b, ∃ c' b', (P.toLinkDiagram o).edge (c, (P.toLinkDiagram o).outSlot c b) =
            (c', (P.toLinkDiagram o).inSlot c' b') ∧ (strand (c', b')).1 = (strand (c, b)).1 ∧
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
            ∀ u ∈ Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
              ¬ L.toPeriodOne.IsDoublePoint ((strand (c, b)).1, u)) ∧
        (P.toLinkDiagram o).numFreeCircles =
          Nat.card {i : Fin L.toPeriodOne.numComponents // ∀ x, (strand x).1 ≠ i} := by
  rw [realizes_iff_nonempty_visits]
  constructor
  · rintro ⟨V⟩
    exact ⟨V.generic, V.strand, ⟨V.injective, V.mem_range, V.meets, V.positive⟩, V.higher, V.next,
      V.free⟩
  · rintro ⟨hL, strand, hs, hh, hn, hf⟩
    exact ⟨⟨hL, strand, hs.injective, hs.range_iff, hs.shadow_eq, hh, hs.isPositive_iff, hn, hf⟩⟩

/-- Two codes with placements on one link have equally many crossings. -/
theorem numCrossings_eq {E E' : Canon.LinkDiagram} {M : Canon.Link}
    {v : Fin E.numCrossings × Bool → Fin M.numComponents × ℝ}
    {v' : Fin E'.numCrossings × Bool → Fin M.numComponents × ℝ} (hv : E.IsVisitPlacement M v)
    (hv' : E'.IsVisitPlacement M v') : E.numCrossings = E'.numCrossings := by
  have h : range v = range v' := Set.ext fun p => (hv.range_iff p).trans (hv'.range_iff p).symm
  have := Nat.card_congr (((Equiv.ofInjective v hv.injective).trans (Equiv.setCongr h)).trans
    (Equiv.ofInjective v' hv'.injective).symm)
  simpa using this

/-- A code with as many crossings as one that is placed on a link in general position can be placed
on it too: at each crossing the order of the two branches gives the sign. -/
theorem exists_isVisitPlacement {E E' : Canon.LinkDiagram} {M : Canon.Link} (hM : M.IsGeneric)
    {v : Fin E.numCrossings × Bool → Fin M.numComponents × ℝ} (hv : E.IsVisitPlacement M v)
    (h : E'.numCrossings = E.numCrossings) : ∃ v', E'.IsVisitPlacement M v' := by
  let t (c : Fin E'.numCrossings) : Bool := E'.isPositive c ^^ E.isPositive (finCongr h c)
  let φ (x : Fin E'.numCrossings × Bool) : Fin E.numCrossings × Bool :=
    (finCongr h x.1, x.2 ^^ t x.1)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨((finCongr h).symm y.1, y.2 ^^ t ((finCongr h).symm y.1)),
      by simp [φ]⟩⟩
    have h1 : x.1 = y.1 := (finCongr h).injective (congrArg Prod.fst hxy)
    have h2 : (x.2 ^^ t x.1) = (y.2 ^^ t y.1) := congrArg Prod.snd hxy
    rw [h1] at h2
    exact Prod.ext h1 (Bool.xor_left_inj.1 h2)
  refine ⟨v ∘ φ, hv.injective.comp hφ.1, fun p => ?_, fun c => ?_, fun c => ?_⟩
  · rw [hφ.2.range_comp]
    exact hv.range_iff p
  · have h1 := hv.shadow_other (φ (c, true))
    simpa [φ] using h1
  · have h1 := hv.planeCross_neg_iff hM (φ (c, false))
    have hanti : ∀ u v : ℝ × ℝ, Canon.Link.planeCross v u = -Canon.Link.planeCross u v :=
      fun u v => by simp [Canon.Link.planeCross]; ring
    have hc : ((φ (c, false)).1, !(φ (c, false)).2) = φ (c, true) := by simp [φ]
    rw [hanti, neg_lt_zero, hc] at h1
    refine Iff.trans ?_ h1.symm
    simp only [φ, t]
    cases E'.isPositive c <;> cases E.isPositive (finCongr h c) <;> simp

/-- **Links with a placement of a code.**  On a link that realizes a diagram the codes that have a
placement are those with as many crossings as the diagram. -/
theorem exists_isVisitPlacement_iff (hL : Realizes L P o) (E : Canon.LinkDiagram) :
    (∃ strand, E.IsVisitPlacement L.toPeriodOne strand) ↔ E.numCrossings = P.numCrossings := by
  obtain ⟨hg, v, hv, -⟩ := realizes_iff.1 hL
  exact ⟨fun ⟨v', hv'⟩ => numCrossings_eq hv' hv, exists_isVisitPlacement hg hv⟩

end Published3.Links.VisitPlacement
