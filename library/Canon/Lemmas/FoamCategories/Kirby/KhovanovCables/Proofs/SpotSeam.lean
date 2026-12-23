/-
Points on the boundary of stacked complexes and between them.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotUnits

/-!
# Boundary points of stacks

The lower boundary points of a stack are those of the lower factor, the upper ones are those of the
upper factor, and the points where the factors meet belong to both.

## Main results

* `FoamCat.noDot_stack_rimDot`, `FoamCat.rimDot_stack_noDot`: boundary points.
* `FoamCat.rimDot_stack_eq_stack_rimDot`: points between the factors.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c : ℕ}

/-- The smoothings in the two factors of a summand of a stack. -/
abbrev slotSmoothings {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}
    (z : ∀ i, ComplexSummand (stackFamily X.1 Y.1 i)) (i : Fin 2) :
    Smoothing (stackSizes a b c i) :=
  (((stackFamily X.1 Y.1 i).X (z i).1).X (z i).2).smoothing

theorem slotDots_upper {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}
    (z : ∀ i, ComplexSummand (stackFamily X.1 Y.1 i)) (p : Fin (b + c)) :
    slotDots (rimDot X p) (noDot Y) z = dotInHole (slotSmoothings z) 0 (Sum.inl p) := by
  funext i
  match i with
  | ⟨0, _⟩ => exact (dotInHole_self (slotSmoothings z) (0 : Fin 2) (Sum.inl p)).symm
  | ⟨1, _⟩ =>
    exact (dotInHole_of_ne (slotSmoothings z) (show (1 : Fin 2) ≠ 0 by decide) (Sum.inl p)).symm

theorem slotDots_lower {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}
    (z : ∀ i, ComplexSummand (stackFamily X.1 Y.1 i)) (p : Fin (a + b)) :
    slotDots (noDot X) (rimDot Y p) z = dotInHole (slotSmoothings z) 1 (Sum.inl p) := by
  funext i
  match i with
  | ⟨0, _⟩ =>
    exact (dotInHole_of_ne (slotSmoothings z) (show (0 : Fin 2) ≠ 1 by decide) (Sum.inl p)).symm
  | ⟨1, _⟩ => exact (dotInHole_self (slotSmoothings z) (1 : Fin 2) (Sum.inl p)).symm

/-- A dot at a lower boundary point of a stack. -/
theorem noDot_stack_rimDot (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (i : Fin a) :
    (noDot X).stack (rimDot Y (boundaryEquiv a b (.inl i))) =
      rimDot (X.stack Y) (boundaryEquiv a c (.inl i)) := by
  funext r z
  refine (congrArg (stackArcs a b c).dotMap (slotDots_lower z.1 _)).trans ?_
  exact dotMap_dotInHole (stackArcs a b c) (isDrawable_stackArcs a b c) (slotSmoothings z.1)
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Sum.inl _, rfl,
      (congrArg ((stackArcs a b c).endVertex _ _) (stackArcs_pair_outer_bottom a b c i)).symm⟩)))

/-- A dot at an upper boundary point of a stack. -/
theorem rimDot_stack_noDot (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (j : Fin c) :
    (rimDot X (boundaryEquiv b c (.inr j))).stack (noDot Y) =
      rimDot (X.stack Y) (boundaryEquiv a c (.inr j)) := by
  funext r z
  refine (congrArg (stackArcs a b c).dotMap (slotDots_upper z.1 _)).trans ?_
  exact dotMap_dotInHole (stackArcs a b c) (isDrawable_stackArcs a b c) (slotSmoothings z.1)
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Sum.inl _, rfl,
      (congrArg ((stackArcs a b c).endVertex _ _) (stackArcs_pair_outer_top a b c j)).symm⟩)))

/-- A dot between the two factors of a stack belongs to both. -/
theorem rimDot_stack_eq_stack_rimDot (X : TangleKom k (b + c)) (Y : TangleKom k (a + b))
    (j : Fin b) : (rimDot X (boundaryEquiv b c (.inl j))).stack (noDot Y) =
      (noDot X).stack (rimDot Y (boundaryEquiv a b (.inr j))) := by
  funext r z
  refine (congrArg (stackArcs a b c).dotMap (slotDots_upper z.1 _)).trans (Eq.trans ?_
    (congrArg (stackArcs a b c).dotMap (slotDots_lower z.1 _)).symm)
  exact dotMap_dotInHole_congr (stackArcs a b c) (isDrawable_stackArcs a b c) (slotSmoothings z.1)
    (i := 0) (j := 1) (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Sum.inr ⟨0, _⟩, rfl,
      (congrArg ((stackArcs a b c).endVertex _ _) (stackArcs_pair_upper_bottom a b c j)).symm⟩)))

end FoamCat

end
