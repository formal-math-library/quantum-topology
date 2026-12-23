import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The homotopy category of the opposite

Two edges are homotopic exactly when their opposites are, so the morphisms of the homotopy category
of the opposite are those of the homotopy category, in the other direction.

## Main results

* `InfinityCat.homMk_opEdge_eq_iff`: classes of opposite edges.
* `InfinityCat.subsingleton_hom_op_iff`: having at most one morphism.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] [Quasicategory C.op] {x y : C _⦋0⦌}

/-- Reversing edges is injective on the morphisms of the homotopy category. -/
theorem homMk_opEdge_eq_iff (a b : Edge x y) :
    HomotopyCategory.homMk (opEdge a).toTruncated = HomotopyCategory.homMk (opEdge b).toTruncated ↔
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated := by
  have h₁ := TwoCells.nonempty_compStruct_iff a (Edge.id y) b
  have h₂ := TwoCells.nonempty_compStruct_iff (Edge.id (opObjEquiv.symm y : C.op _⦋0⦌))
    (opEdge a) (opEdge b)
  have h := nonempty_compStruct_opEdge_iff a (Edge.id y) b
  rw [opEdge_id] at h
  rw [show HomotopyCategory.homMk (Edge.id y).toTruncated = 𝟙 _ from HomotopyCategory.homMk_id _,
    Category.comp_id] at h₁
  rw [show HomotopyCategory.homMk (Edge.id (opObjEquiv.symm y : C.op _⦋0⦌)).toTruncated = 𝟙 _ from
    HomotopyCategory.homMk_id _, Category.id_comp] at h₂
  exact h₂.symm.trans (h.trans h₁)

/-- There is at most one map between two objects exactly when there is at most one in the opposite
category. -/
theorem subsingleton_hom_op_iff :
    Subsingleton (hoObj (opObjEquiv.symm y : C.op _⦋0⦌) ⟶ hoObj (opObjEquiv.symm x)) ↔
      Subsingleton (hoObj x ⟶ hoObj y) := by
  refine ⟨fun h => ⟨fun p q => ?_⟩, fun h => ⟨fun p q => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq p
    obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq q
    exact (homMk_opEdge_eq_iff a b).1 (h.elim _ _)
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq p
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq q
    obtain ⟨a, rfl⟩ := exists_opEdge_eq e
    obtain ⟨b, rfl⟩ := exists_opEdge_eq f
    exact (homMk_opEdge_eq_iff a b).2 (h.elim _ _)

end InfinityCat
