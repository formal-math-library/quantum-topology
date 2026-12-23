import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Universal arrows of the opposite

A universal arrow from the opposite of a functor `G : D ⟶ C` of quasicategories is an edge
`e : G d ⟶ c`.  The morphisms `y ⟶ d` of the homotopy category correspond to the morphisms
`G y ⟶ c` by composition with `e`.

## Main results

* `InfinityCat.IsUniversalArrow.exists_homMk_comp`, `InfinityCat.IsUniversalArrow.homMk_eq_of_comp`:
  existence and uniqueness of factorisations.
-/

universe u

open CategoryTheory SSet Simplicial
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {G : D ⟶ C} {c : C _⦋0⦌}
  {d y : D _⦋0⦌} {e : Edge (G.app _ d) c}

/-- Every edge `G y ⟶ c` is a composite of the image of an edge with `e`, up to homotopy. -/
theorem IsUniversalArrow.exists_homMk_comp
    (he : IsUniversalArrow (d := opObjEquiv.symm d) (opFunctor.map G) (opEdge e))
    (f : Edge (G.app _ y) c) : ∃ g : Edge y d,
      HomotopyCategory.homMk (g.map G).toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
        HomotopyCategory.homMk f.toTruncated := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  have := SSet.JoyalHorn.quasicategory_op (S := D)
  obtain ⟨g, hg⟩ := he.exists_compStruct (y := opObjEquiv.symm y) (opEdge f)
  obtain ⟨g, rfl⟩ := exists_opEdge_eq g
  exact ⟨g, (TwoCells.nonempty_compStruct_iff _ _ _).1
    ((nonempty_compStruct_opEdge_iff _ _ _).1 hg)⟩

/-- Two edges whose images have homotopic composites with `e` are homotopic. -/
theorem IsUniversalArrow.homMk_eq_of_comp
    (he : IsUniversalArrow (d := opObjEquiv.symm d) (opFunctor.map G) (opEdge e)) {g₁ g₂ : Edge y d}
    (h : HomotopyCategory.homMk (g₁.map G).toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk (g₂.map G).toTruncated ≫ HomotopyCategory.homMk e.toTruncated) :
    HomotopyCategory.homMk g₁.toTruncated = HomotopyCategory.homMk g₂.toTruncated := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  have := SSet.JoyalHorn.quasicategory_op (S := D)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (g₂.map G).toTruncated ≫
    HomotopyCategory.homMk e.toTruncated)
  have key (g : Edge y d) (hg : HomotopyCategory.homMk (g.map G).toTruncated ≫
      HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk f.toTruncated) :
      Nonempty (Edge.CompStruct (opEdge e) ((opEdge g).map (opFunctor.map G)) (opEdge f)) :=
    (nonempty_compStruct_opEdge_iff _ _ _).2 ((TwoCells.nonempty_compStruct_iff _ _ _).2 hg)
  have h' := he.homotopic (key g₁ (h.trans hf.symm)) (key g₂ hf.symm)
  have k : Nonempty (Edge.CompStruct (opEdge g₁) (opEdge (Edge.id y)) (opEdge g₂)) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2 (by
      rw [opEdge_id, h']
      exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  have := (TwoCells.nonempty_compStruct_iff _ _ _).1 ((nonempty_compStruct_opEdge_iff _ _ _).1 k)
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _).symm).trans this)

end InfinityCat
