import Canon.Lemmas.InfinityCat.ActCellConnected
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra

/-!
# The boxes of the cells of the factorisations of a morphism from the corolla

The restriction of a morphism `x` from `X` to a cell of `X` is a box of the target of `x`.
This file compares these boxes with other boxes, and shows that the relation between the cells
of the middle objects of the factorisations of a morphism from the corolla is an inclusion of
boxes.

## Main results

* `InfinityCat.DeltaN.boxLE_cellHom_comp_iff`, `InfinityCat.DeltaN.boxLE_iff_cellHom_comp`: the
  box of a cell is contained in, or contains, a box exactly when its end points are.
* `InfinityCat.DeltaN.ActCell.boxLE_of_cellRel`: related cells have nested boxes.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat

namespace DeltaN

variable {n : ℕ}

/-- The first end point of the box of a cell. -/
theorem cellHom_comp_toOrderHom_zero {X Y : DeltaN.{u} n} (x : X ⟶ Y) (c : Cell X.shape)
    (k : Fin n) : ((cellHom.{u} X.shape c ≫ x) k).toOrderHom 0 =
      (x k).toOrderHom (c k).castSucc := by
  change (x k).toOrderHom ((SimplexCategory.mkOfSucc (c k)).toOrderHom 0) = _
  rw [SimplexCategory.mkOfSucc_homToOrderHom_zero]

/-- The second end point of the box of a cell. -/
theorem cellHom_comp_toOrderHom_one {X Y : DeltaN.{u} n} (x : X ⟶ Y) (c : Cell X.shape)
    (k : Fin n) : ((cellHom.{u} X.shape c ≫ x) k).toOrderHom 1 =
      (x k).toOrderHom (c k).succ := by
  change (x k).toOrderHom ((SimplexCategory.mkOfSucc (c k)).toOrderHom 1) = _
  rw [SimplexCategory.mkOfSucc_homToOrderHom_one]

/-- The box of a cell is contained in the box of `ζ` exactly when its end points lie between
the end points of `ζ`. -/
theorem boxLE_cellHom_comp_iff {X Y : DeltaN.{u} n} (x : X ⟶ Y) (c : Cell X.shape)
    (ζ : corolla.{u} n ⟶ Y) :
    BoxLE (cellHom.{u} X.shape c ≫ x) ζ ↔
      ∀ k, (ζ k).toOrderHom 0 ≤ (x k).toOrderHom (c k).castSucc ∧
        (x k).toOrderHom (c k).succ ≤ (ζ k).toOrderHom 1 :=
  ⟨fun h k => ⟨(h k).1.trans (cellHom_comp_toOrderHom_zero x c k).le,
      (cellHom_comp_toOrderHom_one x c k).ge.trans (h k).2⟩,
    fun h k => ⟨(h k).1.trans (cellHom_comp_toOrderHom_zero x c k).ge,
      (cellHom_comp_toOrderHom_one x c k).le.trans (h k).2⟩⟩

/-- The box of a cell contains the box of `ζ` exactly when the end points of `ζ` lie between
its end points. -/
theorem boxLE_iff_cellHom_comp {X Y : DeltaN.{u} n} (x : X ⟶ Y) (c : Cell X.shape)
    (ζ : corolla.{u} n ⟶ Y) :
    BoxLE ζ (cellHom.{u} X.shape c ≫ x) ↔
      ∀ k, (x k).toOrderHom (c k).castSucc ≤ (ζ k).toOrderHom 0 ∧
        (ζ k).toOrderHom 1 ≤ (x k).toOrderHom (c k).succ :=
  ⟨fun h k => ⟨(cellHom_comp_toOrderHom_zero x c k).ge.trans (h k).1,
      (h k).2.trans (cellHom_comp_toOrderHom_one x c k).le⟩,
    fun h k => ⟨(cellHom_comp_toOrderHom_zero x c k).le.trans (h k).1,
      (h k).2.trans (cellHom_comp_toOrderHom_one x c k).ge⟩⟩

namespace ActCell

variable {I : Fin n → SimplexCategory} {ξ : corolla.{u} n ⟶ of I}

/-- If a cell of the middle object of a factorisation of `ξ` is related to another one, its
box is contained in the box of the other. -/
theorem boxLE_of_cellRel {q q' : (a : ActCell ξ) × Cell a.mid.shape} (h : CellRel q q') :
    BoxLE (cellHom.{u} q.1.mid.shape q.2 ≫ q.1.cell)
      (cellHom.{u} q'.1.mid.shape q'.2 ≫ q'.1.cell) := by
  obtain ⟨g, hg⟩ := h
  have hb := boxLE_of_cut_map_eq_some g.1 q.1.cell q.2 q'.2
    ((cut_map_eq_some_iff g.1 q.2 q'.2).2 hg)
  exact (congrArg (fun y => BoxLE (cellHom.{u} q.1.mid.shape q.2 ≫ q.1.cell)
    (cellHom.{u} q'.1.mid.shape q'.2 ≫ y)) g.2.2).mp hb

end ActCell

end DeltaN

end InfinityCat
