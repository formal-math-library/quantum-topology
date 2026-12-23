import Canon.KLR.StendhalDiagram
import Canon.KLR.ViolatedDiagram
import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of Stendhal diagrams

Stendhal diagrams are the morphisms of a category, whose objects are the Stendhal triples: a diagram
leads from the triple along its bottom to the triple along its top, and diagrams are composed by
stacking.

## Main definitions

* `KLR.StendhalDiagram.comp D E`: the diagram `D` on top of the diagram `E`.
* `KLR.StackCat lam ν`: the category of Stendhal diagrams.
-/

universe u

open CategoryTheory

namespace KLR

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalDiagram

/-- The stack without pieces. -/
theorem IsStack.nil (s : StendhalTriple lam ν) : IsStack ([] : List (Piece lam ν)) s s := rfl

/-- The stack with one piece. -/
theorem Piece.isStack {p : Piece lam ν} (h : p.IsValid) : IsStack [p] p.bottom p.top :=
  ⟨h, rfl, rfl⟩

/-- A stack on top of a stack is a stack. -/
theorem IsStack.append {w w' : List (Piece lam ν)} {r s t : StendhalTriple lam ν}
    (h : IsStack w s t) (h' : IsStack w' r s) : IsStack (w ++ w') r t := by
  induction w generalizing t with
  | nil => exact (show s = t from h) ▸ h'
  | cons p w ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- The diagram `D` stacked on top of the diagram `E`. -/
def comp {r s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t)
    (E : StendhalDiagram lam r s) : StendhalDiagram lam r t :=
  Quot.map₂ (fun w w' => ⟨w.1 ++ w'.1, w.2.append w'.2⟩)
    (fun w _ _ ⟨u, v, p, q, h, h₁, h₂⟩ => ⟨w.1 ++ u, v, p, q, h, by simp [h₁], by simp [h₂]⟩)
    (fun _ _ w ⟨u, v, p, q, h, h₁, h₂⟩ => ⟨u, v ++ w.1, p, q, h, by simp [h₁], by simp [h₂]⟩) D E

/-- The diagram of a stack on top of a stack. -/
theorem comp_mk {r s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)} (h : IsStack w s t)
    (h' : IsStack w' r s) : comp (mk w h) (mk w' h') = mk (w ++ w') (h.append h') := rfl

/-- Every diagram is the diagram of a stack. -/
theorem exists_mk_eq {s t : StendhalTriple lam ν} (D : StendhalDiagram lam s t) :
    ∃ (w : List (Piece lam ν)) (h : IsStack w s t), mk w h = D := by
  obtain ⟨⟨w, h⟩, rfl⟩ := Quot.exists_rep D
  exact ⟨w, h, rfl⟩

/-- The diagram of equal stacks is the same. -/
theorem mk_congr {s t : StendhalTriple lam ν} {w w' : List (Piece lam ν)} (e : w = w')
    (h : IsStack w s t) : mk w h = mk w' (e ▸ h) := by
  subst e; rfl

end StendhalDiagram

open StendhalDiagram

variable (lam ν) in
/-- The **category of Stendhal diagrams**: an object is a Stendhal triple, and a morphism a Stendhal
diagram, read from the bottom to the top. -/
@[ext]
structure StackCat where
  /-- The Stendhal triple. -/
  triple : StendhalTriple lam ν

namespace StackCat

instance : Category (StackCat lam ν) where
  Hom s t := StendhalDiagram lam s.triple t.triple
  id s := StendhalDiagram.mk [] (.nil s.triple)
  comp D E := StendhalDiagram.comp E D
  id_comp D := by
    obtain ⟨w, h, rfl⟩ := exists_mk_eq D
    exact mk_congr (List.append_nil w) _
  comp_id D := by
    obtain ⟨w, h, rfl⟩ := exists_mk_eq D
    rfl
  assoc D E F := by
    obtain ⟨w, h, rfl⟩ := exists_mk_eq D
    obtain ⟨w', h', rfl⟩ := exists_mk_eq E
    obtain ⟨w'', h'', rfl⟩ := exists_mk_eq F
    exact mk_congr (List.append_assoc w'' w' w).symm _

/-- The morphism of a stack. -/
def hom {s t : StackCat lam ν} (w : List (Piece lam ν)) (h : IsStack w s.triple t.triple) : s ⟶ t :=
  StendhalDiagram.mk w h

/-- Every morphism is the morphism of a stack. -/
theorem exists_hom_eq {s t : StackCat lam ν} (f : s ⟶ t) : ∃ w h, hom w h = f :=
  exists_mk_eq f

/-- The objects are the Stendhal triples. -/
def equivTriple : StackCat lam ν ≃ StendhalTriple lam ν where
  toFun s := s.triple
  invFun s := ⟨s⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (StackCat lam ν) :=
  Finite.of_equiv _ equivTriple.symm

end StackCat

end KLR
