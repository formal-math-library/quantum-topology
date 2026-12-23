import Canon.Lemmas.InfinityCat.BimodulePair
import Canon.Lemmas.InfinityCat.Proofs.BipointedCofinal

/-!
# The cells of the bar construction are cuts

The cut functor sends the object `[a + 2] ⟶ [2]` of the bar construction to the semi-inert map
that takes the two points to the first and the last cell, and a map of the bar construction moves
the cells as the inverse images of cuts.

## Main results

* `InfinityCat.DeltaN.cutArrow_bar_hom`
* `InfinityCat.DeltaN.cut_bar_map`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat.DeltaN

/-- The objects of the bar construction, below their structure maps. -/
abbrev barTarget (X : DeltaN.{u} 1) : Fin 1 → SimplexCategory :=
  fun _ ↦ ⦋(X.shape 0).len + 2⦌

/-- The cells of an object of the bar construction, numbered as cuts. -/
def barNum (X : DeltaN.{u} 1) : Fin ((X.shape 0).len + 2) ≃ Fin (numCells (barTarget X)) :=
  { toFun := fun j ↦ fun _ ↦ j
    invFun := fun c ↦ c 0
    left_inv := fun _ ↦ rfl
    right_inv := fun c ↦ funext fun k ↦ by obtain rfl := Subsingleton.elim k 0; rfl :
      Fin ((X.shape 0).len + 2) ≃ Cell (barTarget X) }.trans (cellEquiv (barTarget X))

/-- The two cells of `[2]`. -/
theorem cellEquiv_two (i : Fin 2) :
    (cellEquiv two fun _ ↦ i : Fin (numCells two)) = (i : Fin 2) := by
  refine Fin.ext ?_
  rw [cellEquiv_one]

/-- The semi-inert map of an object of the bar construction takes the two points to the first and
the last cell. -/
theorem cutArrow_bar_hom (X : DeltaN.{u} 1) (i : Fin 2) :
    (cutArrow.{u}.obj (op (bar.obj X))).obj.hom i =
      some (barNum X (if i = 0 then 0 else Fin.last _)) := by
  let last : Fin ((X.shape 0).len + 2) := if i = 0 then 0 else Fin.last _
  have key := (cut_map_eq_some_iff (X := of.{u} (barTarget X)) (Y := of.{u} two)
    (fun _ ↦ barCell (X.shape 0)) (fun _ ↦ i) (fun _ ↦ last)).2 fun k ↦ by
      change barCellFun _ (Fin.castSucc (if i = 0 then 0 else Fin.last _)) ≤ i.castSucc ∧
        i.succ ≤ barCellFun _ (Fin.succ (if i = 0 then 0 else Fin.last _))
      match i with
      | 0 =>
        rw [if_pos rfl, show Fin.succ (0 : Fin ((X.shape 0).len + 2)) =
          (0 : Fin ((X.shape 0).len + 1)).castSucc.succ from rfl, barCellFun_mid]
        exact ⟨le_rfl, le_rfl⟩
      | 1 =>
        rw [if_neg (by decide), barCellFun_last, ← Fin.succ_last, ← Fin.succ_castSucc,
          barCellFun_mid]
        exact ⟨le_rfl, le_rfl⟩
  rw [cellEquiv_two] at key
  exact key

/-- A map of the bar construction moves the cells as inverse images of cuts. -/
theorem cut_bar_map {X Y : DeltaN.{u} 1} (f : X ⟶ Y) (x : Fin ((Y.shape 0).len + 2)) :
    (cut.{u} 1).map (bar.map f).hom.left.op (barNum Y x) =
      some (barNum X (SimplexCategory.II.map' (f 0).toOrderHom x)) := by
  refine (cut_map_eq_some_iff (X := of.{u} (barTarget X)) (Y := of.{u} (barTarget Y))
    (fun _ ↦ barMap (f 0)) (fun _ ↦ x)
    (fun _ ↦ SimplexCategory.II.map' (f 0).toOrderHom x)).2 fun k ↦ ?_
  change barFun (f 0).toOrderHom (Fin.castSucc (SimplexCategory.II.map' (f 0).toOrderHom x)) ≤
      x.castSucc ∧
    x.succ ≤ barFun (f 0).toOrderHom (Fin.succ (SimplexCategory.II.map' (f 0).toOrderHom x))
  have h := fun j ↦ BipointedFin.map'_le_castSucc_iff (f 0).toOrderHom x j
  generalize SimplexCategory.II.map' (f 0).toOrderHom x = d at h
  constructor
  · induction d using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ j =>
      rw [← Fin.succ_castSucc, barFun_mid]
      have hj : ¬ j.succ ≤ j.castSucc := not_le.2 Fin.castSucc_lt_succ
      rw [h j, Fin.le_def, Fin.val_castSucc] at hj
      rw [Fin.le_def]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  · induction d using Fin.lastCases with
    | last => rw [barFun_last, ← Fin.succ_last]; exact Fin.succ_le_succ_iff.2 (Fin.le_last _)
    | cast j =>
      rw [barFun_mid, Fin.succ_le_succ_iff]
      exact (h j).1 le_rfl

end InfinityCat.DeltaN
