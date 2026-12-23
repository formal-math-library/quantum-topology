/-
A closed diagram with a strand in a class of colours is cut at such a colour.
-/
import Canon.Lemmas.RibbonDiagram.AdmissibleCut
import Canon.Lemmas.RibbonDiagram.Colours

/-!
# Cutting a link diagram at the colour of one of its strands

* `FurtherTheory.hasAdm_of_mem_strandColours`: a diagram with a strand coloured in a class has an
  admissible row.
* `FurtherTheory.exists_closure_isotopic_of_mem_strandColours`: such a closed diagram is isotopic
  to the closure of a diagram with two ends coloured in the class.
-/

universe v u

open CategoryTheory RibbonDiagramB

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A row with a signed colour in the class `I` is admissible. -/
theorem adm_of_mem_endColours {I : ObjectProperty C} :
    ∀ {X : FreeMonoidalCategory (C × Bool)} {V : C}, V ∈ endColours X → I V → Adm I X
  | FreeMonoidalCategory.of p, V, hV, h => by
    rw [endColours_of] at hV
    rw [Set.mem_singleton_iff] at hV
    subst hV
    exact h
  | FreeMonoidalCategory.unit, V, hV, _ => by
    rw [endColours_unit] at hV
    exact hV.elim
  | FreeMonoidalCategory.tensor X Y, V, hV, h => by
    rw [endColours_tensor] at hV
    exact hV.imp (fun hX => adm_of_mem_endColours hX h) (fun hY => adm_of_mem_endColours hY h)

/-- A diagram with a strand coloured in the class `I` has an admissible row. -/
theorem hasAdm_of_mem_strandColours {I : ObjectProperty C}
    {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) {V : C}
    (hV : V ∈ strandColours f) (h : I V) : HasAdm I f := by
  induction f with
  | id X => exact Or.inl (adm_of_mem_endColours hV h)
  | comp f g ihf ihg => exact hV.imp ihf ihg
  | tensor f g ihf ihg => exact hV.imp ihf ihg
  | struct s => exact Or.inl (adm_of_mem_endColours hV h)
  | crossing X Y =>
    exact Or.inl (adm_of_mem_endColours (by rw [endColours_tensor]; exact hV) h)
  | crossingInv X Y =>
    exact Or.inr (adm_of_mem_endColours (by rw [endColours_tensor]; exact hV) h)
  | twist X => exact Or.inl (adm_of_mem_endColours hV h)
  | twistInv X => exact Or.inl (adm_of_mem_endColours hV h)
  | cup W =>
    obtain rfl : V = W := hV
    exact Or.inr (Or.inl h)
  | cap W =>
    obtain rfl : V = W := hV
    exact Or.inl (Or.inl h)
  | coupon X Y φ =>
    exact hV.imp (fun hX => adm_of_mem_endColours hX h) (fun hY => adm_of_mem_endColours hY h)

/-- A closed diagram with a strand coloured in the class `I` is isotopic to the closure of a
diagram with one incoming and one outgoing end `(V, +)`, for a colour `V` of the class. -/
theorem exists_closure_isotopic_of_mem_strandColours {I : ObjectProperty C}
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) {W : C}
    (hW : W ∈ strandColours L) (h : I W) :
    ∃ (V : C) (_ : I V) (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true))), IsotopicB (closure T) L :=
  exists_closure_isotopic_of_hasAdm L (hasAdm_of_mem_strandColours L hW h)

end FurtherTheory
