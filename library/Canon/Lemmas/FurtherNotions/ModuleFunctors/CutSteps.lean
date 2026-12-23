import Canon.InfinityCat.MarkedFinSet

/-!
# The steps of an interval that come after its vertices

Along the cut functor an interval becomes the set of its steps, with a base point and a marked
point.  Such a point is determined by the vertices that come before it: all of them for the marked
point, none for the base point.  In these terms the cut functor sends a map of intervals to the
inverse image along it.

## Main definitions and results

* `FurtherNotions.IsAfter`: a step, the base point or the marked point comes after a vertex.
* `FurtherNotions.isAfter_cut_map`: the cut functor in terms of vertices.
* `FurtherNotions.isAfter_ext`, `FurtherNotions.exists_isAfter`: steps as initial segments of vertices.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace FurtherNotions

variable {X Y : DeltaN.{u} 1}

/-- A step of an interval comes after the vertex `v`; the marked point comes after every vertex
and the base point after none. -/
def IsAfter (X : DeltaN.{u} 1) (x : MarkedPos Unit (DeltaN.numCells X.shape))
    (v : Fin ((X.shape 0).len + 1)) : Prop :=
  match x with
  | .base => False
  | .marked _ => True
  | .elem i => v ≤ ((DeltaN.cellEquiv X.shape).symm i 0).castSucc

/-- The image of a step under the cut functor comes after the vertices whose images come before the
step. -/
theorem isAfter_cutPos (f : Y ⟶ X) (c : DeltaN.Cell X.shape) (v : Fin ((Y.shape 0).len + 1)) :
    IsAfter Y (MarkedFin.cutPos f c) v ↔ (f 0).toOrderHom v ≤ (c 0).castSucc := by
  rw [MarkedFin.cutPos]
  cases h : DeltaN.cutCell f c with
  | some d =>
    obtain ⟨h₁, h₂⟩ := MarkedFin.lt_of_cutCell_eq_some f h
    dsimp only [IsAfter]
    rw [Equiv.symm_apply_apply]
    refine ⟨fun hv => ((f 0).toOrderHom.monotone hv).trans h₁, fun hv => ?_⟩
    by_contra hn
    exact absurd ((h₂.trans ((f 0).toOrderHom.monotone
      (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hn)))).trans hv) (not_le.2 Fin.castSucc_lt_succ)
  | none =>
    dsimp only
    split_ifs with hl
    · exact iff_of_true trivial (((f 0).toOrderHom.monotone (Fin.le_last v)).trans hl)
    · refine iff_of_false id fun hv => ?_
      exact absurd (((MarkedFin.le_of_cutCell_eq_none f h).resolve_right hl).trans
        (((f 0).toOrderHom.monotone (Fin.zero_le v)).trans hv)) (not_le.2 Fin.castSucc_lt_succ)

/-- **The cut functor takes inverse images of vertices.** -/
theorem isAfter_cut_map (f : Y ⟶ X) (x : MarkedPos Unit (DeltaN.numCells X.shape))
    (v : Fin ((Y.shape 0).len + 1)) :
    IsAfter Y (x.bind (MarkedFin.cut.map f.op)) v ↔ IsAfter X x ((f 0).toOrderHom v) := by
  match x with
  | .base => exact Iff.rfl
  | .marked _ => exact Iff.rfl
  | .elem i => exact isAfter_cutPos f _ v

/-- Only the marked point comes after the last vertex. -/
theorem isAfter_last_iff {x : MarkedPos Unit (DeltaN.numCells X.shape)} :
    IsAfter X x (Fin.last _) ↔ x = .marked () := by
  match x with
  | .base => exact iff_of_false id nofun
  | .marked _ => exact iff_of_true trivial rfl
  | .elem i => exact iff_of_false (not_le.2 (Fin.castSucc_lt_last _)) nofun

/-- A point is determined by the vertices before it. -/
theorem isAfter_ext {x y : MarkedPos Unit (DeltaN.numCells X.shape)}
    (h : ∀ v, IsAfter X x v ↔ IsAfter X y v) : x = y := by
  have hl : ∀ i : Fin (DeltaN.numCells X.shape), ¬ IsAfter X (.elem i) (Fin.last _) := fun i hi =>
    nomatch isAfter_last_iff.1 hi
  have h0 : ∀ i : Fin (DeltaN.numCells X.shape), IsAfter X (.elem i) 0 := fun i => Fin.zero_le _
  match x, y with
  | .base, .base => rfl
  | .base, .marked _ => exact ((h 0).2 trivial).elim
  | .base, .elem i => exact ((h 0).2 (h0 i)).elim
  | .marked _, .base => exact ((h 0).1 trivial).elim
  | .marked _, .marked _ => rfl
  | .marked _, .elem i => exact (hl i ((h _).1 trivial)).elim
  | .elem i, .base => exact ((h 0).1 (h0 i)).elim
  | .elem i, .marked _ => exact (hl i ((h _).2 trivial)).elim
  | .elem i, .elem j =>
    refine congrArg MarkedPos.elem ((DeltaN.cellEquiv X.shape).symm.injective (funext fun k => ?_))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact Fin.castSucc_injective _ (le_antisymm ((h _).1 le_rfl) ((h _).2 le_rfl))

/-- Every initial segment of vertices is that of the vertices before a point. -/
theorem exists_isAfter (X : DeltaN.{u} 1) {D : Fin ((X.shape 0).len + 1) → Prop}
    (hD : ∀ v w, v ≤ w → D w → D v) : ∃ x, ∀ v, IsAfter X x v ↔ D v := by
  by_cases h0 : D 0
  · by_cases hl : D (Fin.last _)
    · exact ⟨.marked (), fun v => iff_of_true trivial (hD v _ (Fin.le_last v) hl)⟩
    · obtain ⟨c, hc, hc'⟩ : ∃ c : Fin (X.shape 0).len, D c.castSucc ∧ ¬ D c.succ := by
        by_contra! h
        exact hl (Fin.induction (motive := D) h0 h _)
      refine ⟨.elem (DeltaN.cellEquiv X.shape fun k => Fin.cast (by rw [Subsingleton.elim k 0]) c),
        fun v => ?_⟩
      dsimp only [IsAfter]
      rw [Equiv.symm_apply_apply]
      refine ⟨fun hv => hD v _ hv hc, fun hv => ?_⟩
      by_contra hn
      exact hc' (hD _ v (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hn)) hv)
  · exact ⟨.base, fun v => iff_of_false id fun h => h0 (hD 0 v (Fin.zero_le v) h)⟩

end FurtherNotions
