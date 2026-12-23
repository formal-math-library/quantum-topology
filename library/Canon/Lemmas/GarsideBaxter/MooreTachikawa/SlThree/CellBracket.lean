/-
The coordinates of the cell of the trinion of SL₃ and their brackets.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Model

/-!
# The cell coordinates of the trinion of `SL₃`

On the cell where the entry `t` of the tensor at `(0, 0, 0)` is invertible there are twenty-two
coordinates: `t`, the entries `v` of the tensor next to it, the entries `u` of the first rows of
the moments, the entries `z` of the cotensor away from the index `0` and the entry `h` of the
first moment at `(0, 0)`.  Their brackets form a matrix that is invertible with `t`.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.CellVar`, `cellVar`: the coordinates of the cell.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.eq_zero_of_sum_mul_bracketTable`: a covector killed by
  the brackets with all the coordinates of the cell is zero where `t` is invertible.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The coordinates of the cell. -/
inductive CellVar
  /-- The entry of the tensor at `(0, 0, 0)`. -/
  | t
  /-- An entry of the tensor that differs from it in the leg `l`. -/
  | v (l : Fin 3) (i : Fin 2)
  /-- An entry of the first row of the moment of the leg `l`. -/
  | u (l : Fin 3) (i : Fin 2)
  /-- An entry of the cotensor with no index `0`. -/
  | z (w : Fin 3 → Fin 2)
  /-- The entry of the first moment at `(0, 0)`. -/
  | h
  deriving DecidableEq, Fintype

/-- A coordinate of the cell as a coordinate. -/
def cellVar : CellVar → Var
  | .t => .tensor 0
  | .v l i => .tensor (update 0 l i.succ)
  | .u l i => .moment l 0 i.succ
  | .z w => .cotensor fun l ↦ (w l).succ
  | .h => .moment 0 0 0

/-- The index of the cotensor that is paired with a given one. -/
def oppositeIndex (w : Fin 3 → Fin 2) : Fin 3 → Fin 2 :=
  fun l ↦ (w l).rev

variable {i : CellVar}

/-- Two indices that agree in a leg have sign `0`. -/
theorem legSign_eq_zero {u v : Fin 3 → Fin 3} (w : Fin 3 → Fin 3) {l : Fin 3} (h : u l = v l) :
    legSign u v w = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ l) (det_zero_of_row_eq (i := 0) (j := 1) (by simp) ?_)
  exact funext fun c ↦ congrArg (fun r ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) r c) h

/-- The brackets with `t`. -/
theorem bracketTable_cellVar_t (hi : i ≠ .h) : bracketTable (cellVar .t) (cellVar i) = 0 := by
  cases i with
  | h => exact absurd rfl hi
  | t =>
    simp only [cellVar, bracketTable, neg_eq_zero]
    exact Finset.sum_eq_zero fun w _ ↦ by rw [legSign_eq_zero w (l := 0) rfl, zero_smul]
  | v l j =>
    simp only [cellVar, bracketTable, neg_eq_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [legSign_eq_zero w (l := l + 1)
      (by simp [update_of_ne, (by decide : ∀ l : Fin 3, l + 1 ≠ l) l]), zero_smul]
  | u l j =>
    simp [cellVar, bracketTable, (Fin.succ_ne_zero j).symm]
  | z w =>
    simp only [cellVar, bracketTable, neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ ↦ if_neg fun h ↦ ?_
    have := congrFun h (l + 1)
    rw [update_of_ne ((by decide : ∀ l : Fin 3, l + 1 ≠ l) l),
      update_of_ne ((by decide : ∀ l : Fin 3, l + 1 ≠ l) l)] at this
    exact Fin.succ_ne_zero _ this.symm

/-- The bracket of `t` with `h`. -/
theorem bracketTable_cellVar_t_h :
    bracketTable (cellVar .t) (cellVar .h) = (2 / 3 : ℂ) • X (cellVar .t) := by
  simp [cellVar, bracketTable]
  module

/-- The brackets with the first rows of the moments. -/
theorem bracketTable_cellVar_u {l : Fin 3} {j : Fin 2} (hi : i ≠ .h) (hv : i ≠ .v l j) :
    bracketTable (cellVar (.u l j)) (cellVar i) = 0 := by
  have h0 : (0 : Fin 3) ≠ j.succ := (Fin.succ_ne_zero j).symm
  cases i with
  | h => exact absurd rfl hi
  | t => simp [cellVar, bracketTable, h0]
  | v l' j' =>
    simp only [cellVar, bracketTable, if_neg h0, zero_sub, neg_eq_zero]
    refine if_neg fun h ↦ ?_
    rcases eq_or_ne l' l with rfl | hl
    · rw [update_self] at h
      exact hv (by rw [Fin.succ_injective _ h])
    · rw [update_of_ne hl.symm] at h
      exact h0 h
  | u l' j' => simp [cellVar, bracketTable, (Fin.succ_ne_zero _).symm]
  | z w => simp [cellVar, bracketTable, h0]

/-- The bracket of an entry `u` with its partner. -/
theorem bracketTable_cellVar_u_v (l : Fin 3) (j : Fin 2) :
    bracketTable (cellVar (.u l j)) (cellVar (.v l j)) = (-1 : ℂ) • X (cellVar .t) := by
  simp only [cellVar, bracketTable, update_self, if_true, if_neg (Fin.succ_ne_zero j).symm,
    update_idem, zero_sub, neg_one_smul]
  rw [update_eq_self_iff.2 (by simp)]

/-- The brackets with the entries next to `t`. -/
theorem bracketTable_cellVar_v {l : Fin 3} {j : Fin 2} (hi : i ≠ .h) (hu : i ≠ .u l j) :
    bracketTable (cellVar (.v l j)) (cellVar i) = 0 := by
  have h0 : ∀ j : Fin 2, (0 : Fin 3) ≠ j.succ := fun j ↦ (Fin.succ_ne_zero j).symm
  cases i with
  | h => exact absurd rfl hi
  | t =>
    simp only [cellVar, bracketTable, neg_eq_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [legSign_eq_zero w (l := l + 1)
      (by simp [update_of_ne, (by decide : ∀ l : Fin 3, l + 1 ≠ l) l]), zero_smul]
  | v l' j' =>
    simp only [cellVar, bracketTable, neg_eq_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    obtain ⟨m, hm, hm'⟩ := (by decide : ∀ l l' : Fin 3, ∃ m, m ≠ l ∧ m ≠ l') l l'
    rw [legSign_eq_zero w (l := m) (by simp [update_of_ne, hm, hm']), zero_smul]
  | u l' j' =>
    simp only [cellVar, bracketTable, if_neg (h0 j'), sub_zero]
    refine if_neg fun h ↦ ?_
    rcases eq_or_ne l l' with rfl | hl
    · rw [update_self] at h
      exact hu (by rw [Fin.succ_injective _ h])
    · rw [update_of_ne hl.symm] at h
      exact h0 _ h
  | z w =>
    simp only [cellVar, bracketTable, neg_eq_zero]
    refine Finset.sum_eq_zero fun m _ ↦ if_neg fun h ↦ ?_
    obtain ⟨m', hm, hm'⟩ := (by decide : ∀ l l' : Fin 3, ∃ m, m ≠ l ∧ m ≠ l') l m
    have := congrFun h m'
    rw [update_of_ne hm', update_of_ne hm', update_of_ne hm] at this
    exact Fin.succ_ne_zero _ this.symm

/-- The bracket of an entry next to `t` with its partner. -/
theorem bracketTable_cellVar_v_u (l : Fin 3) (j : Fin 2) :
    bracketTable (cellVar (.v l j)) (cellVar (.u l j)) = X (cellVar .t) := by
  simp only [cellVar, bracketTable, update_self, if_true, if_neg (Fin.succ_ne_zero j).symm,
    update_idem, sub_zero]
  rw [update_eq_self_iff.2 (by simp)]

/-- The brackets with the entries of the cotensor. -/
theorem bracketTable_cellVar_z {w : Fin 3 → Fin 2} (hi : i ≠ .h)
    (hw : i ≠ .z (oppositeIndex w)) : bracketTable (cellVar (.z w)) (cellVar i) = 0 := by
  cases i with
  | h => exact absurd rfl hi
  | t =>
    simp only [cellVar, bracketTable]
    refine Finset.sum_eq_zero fun l _ ↦ if_neg fun h ↦ ?_
    have := congrFun h (l + 1)
    rw [update_of_ne ((by decide : ∀ l : Fin 3, l + 1 ≠ l) l),
      update_of_ne ((by decide : ∀ l : Fin 3, l + 1 ≠ l) l)] at this
    exact Fin.succ_ne_zero _ this.symm
  | v l j =>
    simp only [cellVar, bracketTable]
    refine Finset.sum_eq_zero fun m _ ↦ if_neg fun h ↦ ?_
    obtain ⟨m', hm, hm'⟩ := (by decide : ∀ l l' : Fin 3, ∃ m, m ≠ l ∧ m ≠ l') l m
    have := congrFun h m'
    rw [update_of_ne hm', update_of_ne hm', update_of_ne hm] at this
    exact Fin.succ_ne_zero _ this.symm
  | u l j => simp [cellVar, bracketTable, (Fin.succ_ne_zero j).symm]
  | z w' =>
    obtain ⟨l, hl⟩ : ∃ l, w' l = w l := by
      by_contra hne
      simp only [not_exists] at hne
      exact hw (congrArg CellVar.z (funext fun l ↦
        (by decide : ∀ a b : Fin 2, b ≠ a → b = a.rev) (w l) (w' l) (hne l)))
    simp only [cellVar, bracketTable]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [legSign_eq_zero x (l := l) (by rw [hl]), zero_smul]

/-- The bracket of an entry of the cotensor with its partner. -/
theorem exists_bracketTable_cellVar_z (w : Fin 3 → Fin 2) :
    ∃ c : ℂ, c ≠ 0 ∧ bracketTable (cellVar (.z w)) (cellVar (.z (oppositeIndex w))) =
      c • X (cellVar .t) := by
  refine ⟨legSign (fun l ↦ (w l).succ) (fun l ↦ (oppositeIndex w l).succ) 0,
    Finset.prod_ne_zero_iff.2 fun l _ ↦ ?_, ?_⟩
  · simp only [oppositeIndex, InvariantTheory.levi, det_fin_three, submatrix_apply]
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (w l) with h | h <;> rw [h] <;>
      simp (config := { decide := true }) [one_apply]
  · simp only [cellVar, bracketTable]
    refine Finset.sum_eq_single 0 (fun x _ hx ↦ ?_) (by simp)
    obtain ⟨l, hl⟩ := ne_iff.1 hx
    have h3 : x l = (w l).succ ∨ x l = (oppositeIndex w l).succ :=
      (by decide : ∀ a : Fin 3, ∀ b : Fin 2, a ≠ 0 → a = b.succ ∨ a = b.rev.succ) (x l) (w l)
        (by simpa using hl)
    rw [show legSign (fun l ↦ (w l).succ) (fun l ↦ (oppositeIndex w l).succ) x = 0 from
      Finset.prod_eq_zero (Finset.mem_univ l) (by
        rcases h3 with h | h
        · exact det_zero_of_row_eq (i := 0) (j := 2) (by decide)
            (funext fun c ↦ congrArg (fun r ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) r c) h.symm)
        · exact det_zero_of_row_eq (i := 1) (j := 2) (by decide)
            (funext fun c ↦ congrArg (fun r ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) r c) h.symm)),
      zero_smul]

variable {B : Type*} [CommRing B] [Algebra ℂ B] (φ : VarPolynomial →ₐ[ℂ] B)

/-- A covector on the cell killed by the brackets with all coordinates of the cell is zero where
`t` is invertible. -/
theorem eq_zero_of_sum_mul_bracketTable (ht : IsUnit (φ (X (cellVar .t)))) {c : CellVar → B}
    (hc : ∀ k, ∑ i, c i * φ (bracketTable (cellVar k) (cellVar i)) = 0) : c = 0 := by
  classical
  have key : ∀ k i₀ (a : ℂ), a ≠ 0 →
      bracketTable (cellVar k) (cellVar i₀) = a • X (cellVar .t) →
      (∀ i, i ≠ i₀ → c i * φ (bracketTable (cellVar k) (cellVar i)) = 0) → c i₀ = 0 := by
    intro k i₀ a ha h h'
    have := hc k
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ h' i hi) (by simp), h, map_smul,
      mul_smul_comm] at this
    exact ht.mul_left_eq_zero.1 ((smul_eq_zero_iff_right ha).1 this)
  have hh : c .h = 0 := key .t .h _ (by norm_num) bracketTable_cellVar_t_h fun i hi ↦ by
    rw [bracketTable_cellVar_t hi, map_zero, mul_zero]
  have hv : ∀ l j, c (.v l j) = 0 := fun l j ↦
    key (.u l j) (.v l j) _ (by norm_num) (bracketTable_cellVar_u_v l j) fun i hi ↦ by
      rcases eq_or_ne i .h with rfl | hi'
      · rw [hh, zero_mul]
      · rw [bracketTable_cellVar_u hi' hi, map_zero, mul_zero]
  have hu : ∀ l j, c (.u l j) = 0 := fun l j ↦
    key (.v l j) (.u l j) 1 one_ne_zero (by rw [bracketTable_cellVar_v_u, one_smul]) fun i hi ↦ by
      rcases eq_or_ne i .h with rfl | hi'
      · rw [hh, zero_mul]
      · rw [bracketTable_cellVar_v hi' hi, map_zero, mul_zero]
  have hz : ∀ w, c (.z w) = 0 := fun w ↦ by
    obtain ⟨a, ha, h⟩ := exists_bracketTable_cellVar_z (oppositeIndex w)
    rw [show oppositeIndex (oppositeIndex w) = w from funext fun l ↦ Fin.rev_rev _] at h
    refine key _ _ a ha h fun i hi ↦ ?_
    rcases eq_or_ne i .h with rfl | hi'
    · rw [hh, zero_mul]
    · rw [bracketTable_cellVar_z hi'
        (by rwa [show oppositeIndex (oppositeIndex w) = w from funext fun l ↦ Fin.rev_rev _]),
        map_zero, mul_zero]
  funext i
  cases i with
  | h => exact hh
  | v l j => exact hv l j
  | u l j => exact hu l j
  | z w => exact hz w
  | t =>
    refine key .h .t (-(2 / 3)) (by norm_num) ?_ fun i hi ↦ ?_
    · simp only [cellVar, bracketTable, Pi.zero_apply, if_true]
      rw [update_eq_self_iff.2 (by simp)]
      module
    · cases i with
      | t => exact absurd rfl hi
      | h => rw [hh, zero_mul]
      | v l j => rw [hv, zero_mul]
      | u l j => rw [hu, zero_mul]
      | z w => rw [hz, zero_mul]

end GarsideBaxter.MooreTachikawa.SlThree
