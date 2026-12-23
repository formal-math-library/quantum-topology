/-
The official surgery presentation of a pairing as a word of slices.
-/
import Canon.Lemmas.Links2.Proofs.HandlebodyPairing.Handles
import Canon.Lemmas.Links2.Proofs.RibbonTangles.DrawnWord
import Canon.Published2.HandlebodyPairing

/-!
# Words of the official passages

The official pairing puts, at each disc of the handlebody, the strands of both graphs with a surgery
circle round them between the two graphs.  For discs that cross one strand of each graph, these
passages are the word `Published2.Links.HandlebodyPairing.passagesWord`.

## Main results

* `Published2.Links.HandlebodyPairing.isDrawnBy_encircled`: the circle round a bundle of strands.
* `Published2.Links.HandlebodyPairing.isDrawnBy_passages`: the passages at all discs.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.HandlebodyPairing

open Canon Canon.SlicedTangle RibbonDiagramB RibbonDiagramB.OtherBridge
open Published2.HandlebodyPairing hiding ends
open Published2.Links.RibbonTangles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The official circle round a bundle of strands is the circle `Canon.SlicedTangle.encircling`, up
to isotopy. -/
theorem isDrawnBy_encircled (V : C) (X : FreeMonoidalCategory (C × Bool)) :
    IsDrawnBy (encircled V X) (encirclingWord true (ends X) V) := by
  have h : IsDrawnBy (encircled V X) _ :=
    ((isDrawnBy_struct _).comp ((isDrawnBy_id X).tensor (isDrawnBy_nestedCup (V, true)))).comp
      (((isDrawnBy_struct _).comp ((((isDrawnBy_crossing X (.of (V, true))).comp
        (isDrawnBy_crossing (.of (V, true)) X)).tensor (isDrawnBy_id (.of (V, false)))).comp
          (isDrawnBy_struct _))).comp
            (((isDrawnBy_id X).tensor ⟨_, value_cap_up V, rfl⟩).comp (isDrawnBy_struct _)))
  refine h.congr (WordIsotopic.trans (.of_eq h.isPath ?_)
    (wordIsotopic_encirclingWord true (ends X) V).symm)
  simp [ends, Slice.whisker, ofGenerator]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of a row with one end. -/
theorem ends_dualRow : ∀ a : C × Bool, ends (dualRow (.of a)) = [TangleEnd.flip a]
  | (_, false) => rfl
  | (_, true) => rfl

/-- The passage at a disc that crosses one strand of each graph. -/
theorem isDrawnBy_passage (V : C) (a : C × Bool) :
    IsDrawnBy (passage V (.of a) (.of a)) (passageWord V a) := by
  have h : IsDrawnBy (passage V (.of a) (.of a)) _ :=
    (((isDrawnBy_struct _).comp ((isDrawnBy_id _).tensor (isDrawnBy_nestedCup a))).comp
      (((isDrawnBy_struct _).comp ((isDrawnBy_id _).tensor
        ((isDrawnBy_encircled V ((dualRow (.of a)).tensor (.of a))).tensor
          (isDrawnBy_id _)))).comp (isDrawnBy_struct _))).comp
            (((isDrawnBy_cap a).tensor (isDrawnBy_id _)).comp (isDrawnBy_struct _))
  refine h.congr (.of_eq h.isPath ?_)
  simp [passageWord, ends, ends_dualRow, Slice.whisker, Function.comp_def]

/-- The rows at discs that cross one strand of each graph. -/
def discRows (D : List (C × C × Bool)) :
    List (C × FreeMonoidalCategory (C × Bool) × FreeMonoidalCategory (C × Bool)) :=
  D.map fun d => (d.1, .of d.2, .of d.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of the first graph cut open at such discs. -/
theorem ends_discRows_left (P : FreeMonoidalCategory (C × Bool)) : ∀ D : List (C × C × Bool),
    ends (Published2.HandlebodyPairing.ends P ((discRows D).map fun D => D.2.1)) =
      cutEnds (ends P) D
  | [] => rfl
  | d :: D => congrArg₂ (· ++ ·) (congrArg ([d.2] ++ ·) (ends_dualRow d.2)) (ends_discRows_left P D)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of the second graph cut open at such discs. -/
theorem ends_discRows_right (P : FreeMonoidalCategory (C × Bool)) (D : List (C × C × Bool)) :
    ends (Published2.HandlebodyPairing.ends P ((discRows D).map fun D => D.2.2)) =
      cutEnds (ends P) D := by
  refine Eq.trans ?_ (ends_discRows_left P D)
  simp [discRows, Function.comp_def]

/-- **The official passages at discs that cross one strand of each graph.** -/
theorem isDrawnBy_passages (P : FreeMonoidalCategory (C × Bool)) : ∀ D : List (C × C × Bool),
    IsDrawnBy (passages P (discRows D)) (passagesWord (ends P) D)
  | [] => isDrawnBy_id P
  | d :: D => by
    have h := (isDrawnBy_passage d.1 d.2).tensor (isDrawnBy_passages P D)
    rw [ends_discRows_left] at h
    refine h.congr (.of_eq h.isPath ?_)
    simp [passagesWord, ends, ends_dualRow]

end Published2.Links.HandlebodyPairing
