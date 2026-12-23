/-
The circles of the belt foam.
-/
import Canon.LinkPoly.FoamEvaluation.Colouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.BeltFoam

/-!
# The circles of the belt foam

In the belt foam, the union of three spheres that coincide in part, the first two pigments have two
circles, the borders of the belt.  Other bindings join them (`GlFoam.Witness.belt_joined`), and they
still count as two.

## Main definitions and results

* `GlFoam.Witness.beltColour`: the colouring of the belt foam by three pigments.
* `GlFoam.Witness.beltColour_positiveCircleCount`: the first two pigments have two positive circles.
-/

namespace GlFoam.Witness

open Triangulation FiniteCheck

/-- The colouring of the belt foam with one pigment for each sphere. -/
def beltColour : Colouring 3 beltFoam :=
  ⟨Quot.lift beltSet (by decide +kernel : ∀ t t', RegularAdj beltVertex t t' →
      beltSet t = beltSet t'),
    by
      rintro ⟨t⟩
      rfl,
    by
      show ∀ s : Fin 18 × Fin 3, IsThick beltVertex beltNext s →
        beltSet (beltNext s).1 ∪ beltSet (beltNext (beltNext s)).1 = beltSet s.1
      decide +kernel⟩

/-- The first two pigments have two circles, both positive. -/
theorem beltColour_positiveCircleCount :
    beltColour.positiveCircleCount 0 1 = 2 ∧ beltColour.positiveCircleCount 1 0 = 0 := by
  let B : Fin 8 → Fin 2 := ![0, 0, 0, 1, 1, 1, 0, 0]
  let P := fun s : Fin 18 × Fin 3 => IsThick beltVertex beltNext s ∧
    (((0 : Fin 3) ∈ beltSet (beltNext s).1 ∧ (1 : Fin 3) ∈ beltSet (beltNext (beltNext s)).1) ∨
      ((1 : Fin 3) ∈ beltSet (beltNext s).1 ∧ (0 : Fin 3) ∈ beltSet (beltNext (beltNext s)).1))
  have facts : ∀ s, beltColour.IsCircleSide 0 1 s →
      B (head beltVertex s) = B (tail beltVertex s) ∧ tail beltVertex s < 6 ∧
        ((1 : Fin 3) ∈ beltSet (beltNext s).1 ∧ (0 : Fin 3) ∈ beltSet (beltNext (beltNext s)).1) ∧
        (0 : Fin 3) ∉ beltSet (beltNext s).1 :=
    (by decide +kernel : ∀ s, P s →
      B (head beltVertex s) = B (tail beltVertex s) ∧ tail beltVertex s < 6 ∧
        ((1 : Fin 3) ∈ beltSet (beltNext s).1 ∧ (0 : Fin 3) ∈ beltSet (beltNext (beltNext s)).1) ∧
        (0 : Fin 3) ∉ beltSet (beltNext s).1)
  have exist : ∀ a b : Fin 8, (a, b) ∈ ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 8 × Fin 8)) →
      ∃ s, beltColour.IsCircleSide 0 1 s ∧ edge beltVertex s = s(a, b) :=
    (by decide +kernel : ∀ a b : Fin 8,
      (a, b) ∈ ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 8 × Fin 8)) →
        ∃ s, P s ∧ edge beltVertex s = s(a, b))
  have adj : ∀ a b : Fin 8, (a, b) ∈ ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 8 × Fin 8)) →
      (beltColour.circleGraph 0 1).Reachable a b := fun a b h =>
    ((SimpleGraph.fromEdgeSet_adj _).2 ⟨exist a b h, (by decide : ∀ a b : Fin 8,
      (a, b) ∈ ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 8 × Fin 8)) → a ≠ b) a b h⟩).reachable
  have sep : ∀ v w, (beltColour.circleGraph 0 1).Reachable v w → B v = B w := by
    intro v w h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨⟨s, hs, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxy
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih.trans (h1 ▸ h2 ▸ (facts s hs).1.symm)
      · exact ih.trans (h1 ▸ h2 ▸ (facts s hs).1)
  let base : Fin 2 → Fin 8 := ![0, 3]
  have comp : ∀ s, beltColour.IsCircleSide 0 1 s →
      (beltColour.circleGraph 0 1).connectedComponentMk (tail beltVertex s) =
        (beltColour.circleGraph 0 1).connectedComponentMk (base (B (tail beltVertex s))) := by
    intro s hs
    refine SimpleGraph.ConnectedComponent.sound ?_
    have h : ∀ v : Fin 8, v < 6 → (beltColour.circleGraph 0 1).Reachable v (base (B v)) := by
      intro v hv
      obtain rfl | rfl | rfl | rfl | rfl | rfl :=
        (by decide : ∀ v : Fin 8, v < 6 → v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) v hv
      · exact .refl _
      · exact (adj 0 1 (by decide)).symm
      · exact ((adj 0 1 (by decide)).trans (adj 1 2 (by decide))).symm
      · exact .refl _
      · exact (adj 3 4 (by decide)).symm
      · exact ((adj 3 4 (by decide)).trans (adj 4 5 (by decide))).symm
    exact h _ (facts s hs).2.1
  have inj : Function.Injective fun b =>
      (beltColour.circleGraph 0 1).connectedComponentMk (base b) := fun a b h =>
    (by decide : ∀ a b : Fin 2, B (base a) = B (base b) → a = b) a b
      (sep _ _ (SimpleGraph.ConnectedComponent.exact h))
  constructor
  · have hset : {C : (beltColour.circleGraph 0 1).ConnectedComponent |
        (∃ s, beltColour.IsCircleSide 0 1 s ∧
          (beltColour.circleGraph 0 1).connectedComponentMk (tail beltVertex s) = C) ∧
        ∀ s, beltColour.IsCircleSide 0 1 s →
          (beltColour.circleGraph 0 1).connectedComponentMk (tail beltVertex s) = C →
            beltColour.IsPositiveSide 0 1 s} =
        Set.range fun b => (beltColour.circleGraph 0 1).connectedComponentMk (base b) := by
      ext C
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, -⟩
        exact ⟨_, (comp s hs).symm⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨s, hs, he⟩ : ∃ s, beltColour.IsCircleSide 0 1 s ∧ B (tail beltVertex s) = b :=
          (by decide +kernel : ∀ b : Fin 2, ∃ s, P s ∧ B (tail beltVertex s) = b) b
        exact ⟨⟨s, hs, (comp s hs).trans (by rw [he])⟩, fun u hu _ => (facts u hu).2.2.1⟩
    rw [Colouring.positiveCircleCount]
    refine (congrArg Set.ncard hset).trans ?_
    rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
    rintro C ⟨⟨s, hs, rfl⟩, hC⟩
    exact (facts s ⟨hs.1, hs.2.symm⟩).2.2.2 (hC s hs rfl).1

end GlFoam.Witness
