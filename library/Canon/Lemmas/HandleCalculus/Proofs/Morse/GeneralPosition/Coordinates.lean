import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coordinate subspaces

The inclusion of and the projection to the coordinates with a given property, and the dimensions
of the spaces of the last coordinates.

## Main definitions

* `coordIncl p`, `coordProj p`: the inclusion and the projection.
-/

noncomputable section

open Module

namespace HandleCalculus.GeneralPosition

variable {n : ℕ} (p : Fin n → Prop) [DecidablePred p]

/-- The inclusion of the coordinates with the property `p`, the others set to zero. -/
def coordIncl : EuclideanSpace ℝ {l // p l} →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun l => if h : p l then z ⟨l, h⟩ else 0
      map_add' := fun y z => by ext l; by_cases h : p l <;> simp [h]
      map_smul' := fun c y => by ext l; by_cases h : p l <;> simp [h] }

/-- The projection to the coordinates with the property `p`. -/
def coordProj : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ {l // p l} :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun l => y l
      map_add' := fun y z => by ext l; simp
      map_smul' := fun c y => by ext l; simp }

variable {p}

/-- A coordinate of the inclusion. -/
@[simp]
theorem coordIncl_apply (z : EuclideanSpace ℝ {l // p l}) (l : Fin n) :
    coordIncl p z l = if h : p l then z ⟨l, h⟩ else 0 := rfl

/-- A coordinate of the projection. -/
@[simp]
theorem coordProj_apply (y : EuclideanSpace ℝ (Fin n)) (l : {l // p l}) :
    coordProj p y l = y l := rfl

/-- Projecting after including is the identity. -/
theorem coordProj_coordIncl (z : EuclideanSpace ℝ {l // p l}) :
    coordProj p (coordIncl p z) = z := by
  ext l; simp [l.2]

/-- Including after projecting is the identity on vectors with no other coordinates. -/
theorem coordIncl_coordProj {y : EuclideanSpace ℝ (Fin n)} (h : ∀ l, ¬p l → y l = 0) :
    coordIncl p (coordProj p y) = y := by
  ext l; by_cases hl : p l <;> simp [hl, h]

/-- The last `n - j` coordinates span a space of dimension `n - j`. -/
theorem finrank_coord_ge (n j : ℕ) :
    finrank ℝ (EuclideanSpace ℝ {l : Fin n // j ≤ (l : ℕ)}) = n - j := by
  rw [finrank_euclideanSpace]
  rcases le_or_gt j n with h | h
  · have := Fintype.card_subtype_compl fun l : Fin n => (l : ℕ) < j
    simpa [not_lt, Fintype.card_fin_lt_of_le h] using this
  · rw [Nat.sub_eq_zero_of_le h.le, Fintype.card_eq_zero_iff]
    exact ⟨fun l => absurd l.2 (by omega)⟩

/-- Leaving out one of the last `n - i` coordinates drops the dimension by one. -/
theorem finrank_coord_ge_ne {i : ℕ} {k : Fin n} (hk : i ≤ (k : ℕ)) :
    finrank ℝ (EuclideanSpace ℝ {l : Fin n // i ≤ (l : ℕ) ∧ l ≠ k}) + 1 = n - i := by
  classical
  rw [← finrank_coord_ge n i, finrank_euclideanSpace, finrank_euclideanSpace,
    Fintype.card_subtype, Fintype.card_subtype]
  have e : (Finset.univ.filter fun l : Fin n => i ≤ (l : ℕ) ∧ l ≠ k) =
      (Finset.univ.filter fun l : Fin n => i ≤ (l : ℕ)).erase k := by
    ext l; simp [and_comm]
  rw [e, Finset.card_erase_add_one (by simp [hk])]

end HandleCalculus.GeneralPosition

end
