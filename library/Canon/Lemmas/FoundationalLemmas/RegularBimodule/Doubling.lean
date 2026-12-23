/-
Intervals in doubles.
-/
import Canon.InfinityCat.RegularBimodule
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# Intervals in doubles

The double of an interval that keeps the last vertex is an interval, and the first and last cells
of the double of `[1]` go to cells under the double of every inclusion of an interval.  At the
corolla the pairing followed by the removal of the marked cell is the map to two points that
drops the middle cell, followed by their fold.

## Main results

* `FoundationalLemmas.RegularBimodule.isInert_double_of_last`.
* `FoundationalLemmas.RegularBimodule.isInert_outerCell_double`.
* `FoundationalLemmas.RegularBimodule.pairing_skipMarked_corolla`.
-/

namespace FoundationalLemmas.RegularBimodule

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

/-- The values of an inclusion of an interval. -/
theorem valFn_interval {a b : SimplexCategory} {g : a ⟶ b} (hg : IsInertMap g) (i : ℕ)
    (hi : i ≤ a.len) : DeltaN.valFn g i = DeltaN.valFn g 0 + i :=
  (DeltaN.valFn_eq g ⟨i, Nat.lt_succ_of_le hi⟩).trans
    ((hg ⟨i, Nat.lt_succ_of_le hi⟩).trans (congrArg (· + i) (DeltaN.valFn_eq g 0).symm))

/-- The cut of a map of intervals, on the numbers of the cells. -/
theorem cut_one_map_iff {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (i : Fin ((DeltaN.cut.{1} 1).obj x).card) (j : Fin ((DeltaN.cut.{1} 1).obj y).card) :
    (DeltaN.cut.{1} 1).map f i = some j ↔
      DeltaN.valFn (f.unop 0) j ≤ i ∧ (i : ℕ) + 1 ≤ DeltaN.valFn (f.unop 0) (j + 1) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv y.unop.shape).surjective j
  refine (DeltaN.cut_map_eq_some_iff f.unop c d).trans ?_
  rw [DeltaN.cellEquiv_one, DeltaN.cellEquiv_one]
  have e₁ := DeltaN.valFn_eq (f.unop 0) (d 0).castSucc
  have e₂ := DeltaN.valFn_eq (f.unop 0) (d 0).succ
  rw [Fin.val_castSucc] at e₁
  rw [Fin.val_succ] at e₂
  rw [e₁, e₂]
  refine ⟨fun h => ⟨(h 0).1, (h 0).2⟩, fun h k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact ⟨h.1, h.2⟩

/-- The values of the double of a map, on numbers. -/
theorem valFn_doubleMap {a b : SimplexCategory} (g : a ⟶ b) {i : ℕ} (hi : i ≤ 2 * a.len + 1) :
    DeltaN.valFn (DeltaN.doubleMap g) i = if i ≤ a.len then DeltaN.valFn g i
      else 2 * b.len + 1 - DeltaN.valFn g (2 * a.len + 1 - i) :=
  (DeltaN.valFn_eq (DeltaN.doubleMap g) ⟨i, Nat.lt_succ_of_le hi⟩).trans
    (DeltaN.doubleMap_val g ⟨i, Nat.lt_succ_of_le hi⟩)

/-- The pairing sends a cell of the double to the smaller of itself and its mirror image. -/
theorem pairing_app_val (x : (DeltaN.{1} 1)ᵒᵖ)
    (c : Fin ((DeltaN.double.op ⋙ DeltaN.cut.{1} 1).obj x).card) :
    ((DeltaN.pairing.{1}.app x c).map Fin.val) =
      some (min (c : ℕ) (2 * (x.unop.shape 0).len - c)) := by
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv (DeltaN.double.obj x.unop).shape).surjective c
  change some (DeltaN.cellEquiv (DeltaN.addMarked.obj x.unop).shape (fun k => DeltaN.pairCell
    (x.unop.shape k).len ((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ d) k)) : ℕ) = _
  erw [DeltaN.cellEquiv_one, DeltaN.cellEquiv_one, Equiv.symm_apply_apply]
  rfl

/-- The composite of two inclusions of intervals is one. -/
theorem isInert_comp {n : ℕ} {X Y Z : DeltaN.{u} n} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : DeltaN.IsInert f) (hg : DeltaN.IsInert g) : DeltaN.IsInert (f ≫ g) := fun k i => by
  change ((g k).toOrderHom ((f k).toOrderHom i) : ℕ) =
    ((g k).toOrderHom ((f k).toOrderHom 0) : ℕ) + i
  rw [hg k ((f k).toOrderHom i), hg k ((f k).toOrderHom 0), hf k i]
  omega

/-- The double of an interval that keeps the last vertex is an interval. -/
theorem isInertMap_doubleMap {a b : SimplexCategory} {g : a ⟶ b} (hg : IsInertMap g)
    (hl : g.toOrderHom (Fin.last _) = Fin.last _) : IsInertMap (DeltaN.doubleMap g) := by
  intro (i : Fin (2 * a.len + 1 + 1))
  have hi := i.2
  have h0 : DeltaN.valFn g a.len = b.len :=
    (DeltaN.valFn_eq g (Fin.last _)).trans (congrArg Fin.val hl)
  have h1 := valFn_interval hg _ le_rfl
  rw [DeltaN.doubleMap_val, DeltaN.doubleMap_val]
  change _ = (if 0 ≤ a.len then DeltaN.valFn g 0 else _) + (i : ℕ)
  rw [if_pos (Nat.zero_le _)]
  split_ifs with h'
  · exact valFn_interval hg _ h'
  · have := valFn_interval hg (2 * a.len + 1 - (i : ℕ)) (by omega)
    omega

/-- The double of an interval that keeps the last vertex is inert. -/
theorem isInert_double_of_last {X Y : DeltaN.{u} 1} {f : X ⟶ Y} (hf : DeltaN.IsInert f)
    (hl : (f 0).toOrderHom (Fin.last _) = Fin.last _) : DeltaN.IsInert (DeltaN.double.map f) :=
  fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact isInertMap_doubleMap (hf 0) hl

/-- An outer cell of the double of `[1]` goes to a cell under the double of an interval. -/
theorem isInertMap_outer {b : SimplexCategory} {g : ⦋1⦌ ⟶ b} (hg : IsInertMap g) (i : Fin 2) :
    IsInertMap ((SimplexCategory.mkOfSucc (n := 3) ⟨2 * (i : ℕ), by omega⟩ :
      ⦋1⦌ ⟶ ⦋2 * (⦋1⦌ : SimplexCategory).len + 1⦌) ≫ DeltaN.doubleMap g) := by
  intro (j : Fin 2)
  have h1 := valFn_interval hg 1 le_rfl
  have hb := DeltaN.valFn_le g 1
  have key : ∀ m : Fin (2 * (⦋1⦌ : SimplexCategory).len + 1 + 1),
      ((DeltaN.doubleMap g).toOrderHom m : ℕ) = if (m : ℕ) ≤ 1 then DeltaN.valFn g m
        else 2 * b.len + 1 - DeltaN.valFn g (3 - m) := DeltaN.doubleMap_val g
  change ((DeltaN.doubleMap g).toOrderHom _ : ℕ) = ((DeltaN.doubleMap g).toOrderHom _ : ℕ) + j
  refine (key _).trans (Eq.trans ?_ (congrArg (· + (j : ℕ)) (key _).symm))
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The first and the last cell of the double of `[1]`. -/
def outerIndex (i : Fin 2) : DeltaN.Cell (DeltaN.double.obj (DeltaN.corolla.{u} 1)).shape :=
  fun _ => ⟨2 * (i : ℕ), by have := i.2; change _ < 3; omega⟩

/-- The inclusion of an outer cell in the double of `[1]`. -/
def outerCell (i : Fin 2) :
    DeltaN.corolla.{u} 1 ⟶ DeltaN.double.obj (DeltaN.corolla.{u} 1) :=
  DeltaN.cellHom.{u} _ (outerIndex.{u} i)

/-- An inclusion of a cell is inert. -/
theorem isInert_outerCell (i : Fin 2) : DeltaN.IsInert (outerCell.{u} i) := fun _ j => by
  fin_cases j <;> simp [outerCell, DeltaN.cellHom, DeltaN.corolla] <;> rfl

/-- The double of an inclusion of a cell carries the two outer cells to cells. -/
theorem isInert_outerCell_double {Y : DeltaN.{u} 1} {f : DeltaN.corolla.{u} 1 ⟶ Y}
    (hf : DeltaN.IsInert f) (i : Fin 2) :
    DeltaN.IsInert (outerCell i ≫ DeltaN.double.map f) := fun k => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact isInertMap_outer (hf 0) i

/-- The map from the cells of the double of `[1]` to two points that drops the middle cell. -/
def dropMiddle :
    (DeltaN.cut.{u} 1).obj (op (DeltaN.double.obj (DeltaN.corolla.{u} 1))) ⟶ FinPtd.of 2 :=
  fun j => if (j : ℕ) = 0 then some (0 : Fin 2) else if (j : ℕ) = 2 then some (1 : Fin 2) else none

/-- Dropping the middle cell and keeping one of the two points is the cut of that outer cell. -/
theorem dropMiddle_rho (i : Fin 2) :
    ComposableArrows.mk₁ ((DeltaN.cut.{u} 1).map (outerCell.{u} i).op) =
      ComposableArrows.mk₁ (dropMiddle.{u} ≫ FinPtd.rho.{u} 2 i) :=
  congrArg (fun f : (DeltaN.cut.{u} 1).obj (op (DeltaN.double.obj (DeltaN.corolla.{u} 1))) ⟶
    FinPtd.of 1 => ComposableArrows.mk₁ f) (funext fun (x : Fin 3) => by
        fin_cases i <;> fin_cases x <;> rfl)

/-- At the corolla, the pairing followed by the removal of the marked cell drops the middle cell
and folds the other two. -/
theorem pairing_skipMarked_corolla :
    ComposableArrows.mk₁ (DeltaN.pairing.{u}.app (op (DeltaN.corolla.{u} 1)) ≫
        (DeltaN.cut.{u} 1).map (DeltaN.skipMarked.{u}.app (DeltaN.corolla.{u} 1)).op) =
      ComposableArrows.mk₁ (dropMiddle.{u} ≫ FinPtd.fold.{u} 2) :=
  congrArg (fun f : (DeltaN.cut.{u} 1).obj (op (DeltaN.double.obj (DeltaN.corolla.{u} 1))) ⟶
    FinPtd.of 1 => ComposableArrows.mk₁ f) (funext fun (x : Fin 3) => by fin_cases x <;> rfl)

end FoundationalLemmas.RegularBimodule
