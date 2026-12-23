import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Invertible edges and their classes

An edge of a quasicategory has a left and a right inverse exactly when its class in the homotopy
category is an isomorphism.

## Main results

* `InfinityCat.isInvertibleEdge_iff_isIso_class`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- An edge of a quasicategory is invertible exactly when its class is an isomorphism. -/
theorem isInvertibleEdge_iff_isIso_class {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    (e : Edge x y) :
    IsInvertibleEdge e ↔ IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  refine ⟨fun ⟨g, l, ⟨s⟩, ⟨t⟩⟩ => (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    (SSet.isInvertibleEdge_of_left_right _ s t), fun h => ?_⟩
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ h
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- An equation between composites of two edges depends on the underlying simplices alone. -/
theorem homMk_comp_eq_of_edge_eq {C : SSet.{u}} [SSet.Quasicategory C]
    {x y y' z x₁ y₁ y₁' z₁ : C _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x y'} {d : Edge y' z}
    {a₁ : Edge x₁ y₁} {b₁ : Edge y₁ z₁} {c₁ : Edge x₁ y₁'} {d₁ : Edge y₁' z₁}
    (h : Truncated.HomotopyCategory.homMk a.toTruncated ≫
        Truncated.HomotopyCategory.homMk b.toTruncated =
      Truncated.HomotopyCategory.homMk c.toTruncated ≫
        Truncated.HomotopyCategory.homMk d.toTruncated)
    (ha : a₁.edge = a.edge) (hb : b₁.edge = b.edge) (hc : c₁.edge = c.edge)
    (hd : d₁.edge = d.edge) :
    Truncated.HomotopyCategory.homMk a₁.toTruncated ≫
        Truncated.HomotopyCategory.homMk b₁.toTruncated =
      Truncated.HomotopyCategory.homMk c₁.toTruncated ≫
        Truncated.HomotopyCategory.homMk d₁.toTruncated := by
  obtain rfl : x₁ = x := a₁.src_eq.symm.trans ((congrArg _ ha).trans a.src_eq)
  obtain rfl : y₁ = y := a₁.tgt_eq.symm.trans ((congrArg _ ha).trans a.tgt_eq)
  obtain rfl : z₁ = z := b₁.tgt_eq.symm.trans ((congrArg _ hb).trans b.tgt_eq)
  obtain rfl : y₁' = y' := c₁.tgt_eq.symm.trans ((congrArg _ hc).trans c.tgt_eq)
  rw [Edge.ext ha, Edge.ext hb, Edge.ext hc, Edge.ext hd]
  exact h

end InfinityCat
