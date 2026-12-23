/-
The circles of a closed stack of two smoothings.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.SeamLoop

/-!
# Circles through the seam of a closed stack

If two stacked smoothings have no outer points, a circle of the stack runs through every point of
the seam, and a dot of the upper smoothing at that point is the dot on this circle.  Circles through
points that the arcs of the two smoothings do not join are different.

## Main definitions

* `FoamCat.seamLoop`: the circle through a point of the seam.

## Main results

* `FoamCat.stackDot_seamLoop`: the dot at a point of the seam.
* `FoamCat.mem_of_seamLoop_eq`: points of one circle.
-/

open CategoryTheory BarNatan ArcDiagram

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {b : ℕ}

/-- The points of a stack without outer points, with those of its factors. -/
abbrev ClosedStackEnd (b : ℕ) : Type :=
  SubstEnd (Fin 2) (stackSizes 0 b 0) (0 + 0) (fun _ => Fin 0) (fun _ i => i.elim0)

/-- Every such point is on the seam. -/
theorem substSeam_ne_self (z : ClosedStackEnd b) : substSeam z ≠ z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
  · exact q.elim0
  · exact fun e => Sum.inr_ne_inl e
  · exact fun e => Sum.inl_ne_inr e
  · exact j.elim0

/-- The point of the upper smoothing at a place of the seam. -/
def seamEnd (i : Fin b) : ClosedStackEnd b :=
  Sum.inr ⟨0, Sum.inl (boundaryEquiv b 0 (.inl i))⟩

variable (X : ShiftedDotted k (b + 0)) (Y : ShiftedDotted k (0 + b))

/-- **The circle through a point of the seam.** -/
def seamLoop (i : Fin b) : (stackObj X Y).smoothing.Loop :=
  .inr (.inr ⟨Quotient.mk _ (seamEnd i), fun z _ => substSeam_ne_self z⟩)

/-- **The dot of the upper smoothing at a point of the seam is the dot on its circle.** -/
theorem stackDot_seamLoop (i : Fin b) :
    stackDot (dotAt X.smoothing (.inl (boundaryEquiv b 0 (.inl i))))
        (DottedCobordism.id Y.smoothing) =
      dotAt (stackObj X Y).smoothing (.inr (.inl (seamLoop X Y i))) := by
  let O : ∀ l, Smoothing (stackSizes 0 b 0 l) := fun l => (stackSlots X Y l).smoothing
  refine Eq.trans (congrArg (stackArcs 0 b 0).dotMap (funext fun l => ?_))
    (dotMap_dotInHole (stackArcs 0 b 0) (isDrawable_stackArcs 0 b 0) O (i := (0 : Fin 2))
      (p := Sum.inl (boundaryEquiv b 0 (.inl i))) (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨_, fun z _ => substSeam_ne_self z⟩, seamEnd i, rfl, rfl, rfl⟩))))))))
  match l with
  | ⟨0, _⟩ => exact (dotInHole_self O (0 : Fin 2) _).symm
  | ⟨1, _⟩ => exact (dotInHole_of_ne O (show (1 : Fin 2) ≠ 0 by decide) _).symm

variable {X Y}

/-- **The points of one circle** lie in every set that is closed under the arcs of both
smoothings and has one of them. -/
theorem mem_of_seamLoop_eq (S : Set (Fin b))
    (hY : ∀ i ∈ S, ∃ j ∈ S, Y.smoothing.pair (boundaryEquiv 0 b (.inr i)) =
      boundaryEquiv 0 b (.inr j))
    (hX : ∀ i ∈ S, ∃ j ∈ S, X.smoothing.pair (boundaryEquiv b 0 (.inl i)) =
      boundaryEquiv b 0 (.inl j))
    {i j : Fin b} (hi : i ∈ S) (h : seamLoop X Y i = seamLoop X Y j) : j ∈ S := by
  let O : ∀ l, Smoothing (stackSizes 0 b 0 l) := fun l => (stackSlots X Y l).smoothing
  let up : Fin b → ClosedStackEnd b := fun j =>
    Sum.inl (Sum.inr ⟨0, boundaryEquiv b 0 (.inl j)⟩)
  let lo : Fin b → ClosedStackEnd b := fun j =>
    Sum.inl (Sum.inr ⟨1, boundaryEquiv 0 b (.inr j)⟩)
  let hl : Fin b → ClosedStackEnd b := fun j => Sum.inr ⟨1, Sum.inl (boundaryEquiv 0 b (.inr j))⟩
  let Good := fun z : ClosedStackEnd b => ∃ j ∈ S, z = up j ∨ z = lo j ∨ z = seamEnd j ∨ z = hl j
  have hE := substArc_involutive (stackArcs 0 b 0) fun l => (O l).toArcDiagram
  have ga : ∀ z, Good z → Good (substArc (stackArcs 0 b 0)
      (fun l => (O l).toArcDiagram) z) := by
    rintro _ ⟨j, hj, rfl | rfl | rfl | rfl⟩
    · exact ⟨j, hj, Or.inr (Or.inl (congrArg Sum.inl (stackArcs_pair_upper_bottom 0 b 0 j)))⟩
    · exact ⟨j, hj, Or.inl (congrArg Sum.inl (stackArcs_pair_lower_top 0 b 0 j))⟩
    · obtain ⟨j', hj', e⟩ := hX j hj
      exact ⟨j', hj', Or.inr (Or.inr (Or.inl (congrArg (fun p : Fin (stackSizes 0 b 0 0) =>
        (Sum.inr ⟨0, Sum.inl p⟩ : ClosedStackEnd b)) e)))⟩
    · obtain ⟨j', hj', e⟩ := hY j hj
      exact ⟨j', hj', Or.inr (Or.inr (Or.inr (congrArg (fun p : Fin (stackSizes 0 b 0 1) =>
        (Sum.inr ⟨1, Sum.inl p⟩ : ClosedStackEnd b)) e)))⟩
  have gb : ∀ z, Good z → Good (substSeam z) := by
    rintro _ ⟨j, hj, rfl | rfl | rfl | rfl⟩
    · exact ⟨j, hj, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨j, hj, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨j, hj, Or.inl rfl⟩
    · exact ⟨j, hj, Or.inr (Or.inl rfl)⟩
  have hq := congrArg Subtype.val (Sum.inr_injective (Sum.inr_injective h))
  have hg : Good (seamEnd j) := (apply_eq_of_curveSetoid hE substSeam_involutive Good
    (fun w => propext ⟨fun h => hE w ▸ ga _ h, ga w⟩)
    (fun w => propext ⟨fun h => substSeam_involutive w ▸ gb _ h, fun h => gb w h⟩)
    (Quotient.exact hq)) ▸ ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩
  obtain ⟨m, hm, e | e | e | e⟩ := hg
  · exact absurd e Sum.inr_ne_inl
  · exact absurd e Sum.inr_ne_inl
  · have e₁ : boundaryEquiv b 0 (.inl j) = boundaryEquiv b 0 (.inl m) :=
      Sum.inl_injective (eq_of_heq (Sigma.mk.inj (Sum.inr_injective e)).2)
    exact (Sum.inl_injective ((boundaryEquiv b 0).injective e₁)) ▸ hm
  · exact absurd (Sigma.mk.inj (Sum.inr_injective e)).1 (by decide)

end FoamCat

end
