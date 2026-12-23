/-
Extensions of the Cartan matrices `B n` and `C n` by a vertex joined to one vertex: those of
finite type are `B (n + 1)`, `C (n + 1)`, `C 3` and `F₄` up to relabelling.
-/
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixExtend

/-!
# Extensions of the Cartan matrices of types `B` and `C`

The matrices `B n` and `C n` are the path on the vertices `0, …, n - 1` whose last bond is
double, pointing to the last vertex in `B n` and away from it in `C n`. Joining a new vertex to
the vertex `0` by a simple bond gives `B (n + 1)`, `C (n + 1)`; joining it to the last vertex
gives `C 3` from `B 2` and `F₄` from `B 3` and `C 3`; no other extension is of finite type.

## Main results

* `CartanMatrix.isStandard_extend_B`: an extension of `B n` (`2 ≤ n`) of finite type is standard.
* `CartanMatrix.isStandard_extend_C`: an extension of `C n` (`3 ≤ n`) of finite type is standard.
-/

namespace CartanMatrix

open Matrix

variable {n m : ℕ} {p : Fin n} {b : ℤ}

/-! ### Type `B` -/

/-- Joining a new vertex to the first vertex of `B n` by a simple bond gives `B (n + 1)`, the new
vertex being the first. -/
theorem extend_B_submatrix_cases (hn : 2 ≤ n) (hp : p.val = 0) :
    (extend (B n) p (-1)).submatrix (Fin.cases (Fin.last n) Fin.castSucc)
      (Fin.cases (Fin.last n) Fin.castSucc) = B (n + 1) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [submatrix_apply, Fin.cases_zero, Fin.cases_succ, extend_castSucc_castSucc,
      extend_last_castSucc, extend_castSucc_last, extend_last_last, B, of_apply,
      Fin.ext_iff, Fin.val_succ, Fin.val_zero] <;> grind

/-- The restriction of `B n` to its last `m ≥ 2` vertices is `B m`. -/
theorem B_submatrix_add (hm : 2 ≤ m) (hmn : m ≤ n) :
    (B n).submatrix (fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n))
      (fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n)) = B m := by
  ext i j
  simp only [B, of_apply, Fin.ext_iff, submatrix_apply]
  grind

/-- If an extension of `B n` is of finite type, so is the extension of the `B m` on the last `m`
vertices, when the new vertex is attached to one of them. -/
theorem IsFiniteType.extend_B_window (h : IsFiniteType (extend (B n) p b)) (hm : 2 ≤ m)
    (hmn : m ≤ n) (p' : Fin m) (hp : p.val = p'.val + (n - m)) :
    IsFiniteType (extend (B m) p' b) := by
  have hg : Function.Injective fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n) :=
    fun a c hac => by simpa [Fin.ext_iff] using hac
  have hp' : (⟨p' + (n - m), by omega⟩ : Fin n) = p := Fin.ext hp.symm
  exact IsFiniteType.extend_of_submatrix hg (B_submatrix_add hm hmn) (by simpa only [hp'] using h)

/-- A path of five vertices whose second bond is double, pointing to the end (an affine diagram),
does not occur in finite type. -/
theorem not_isFiniteType_extend_B_four (hb : b ≤ -1) : ¬IsFiniteType (extend (B 4) 3 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 3, 2, 1] (by decide) le_rfl hb

/-- Two consecutive multiple bonds do not occur in finite type. -/
theorem not_isFiniteType_extend_B_two (hb : b ≤ -2) : ¬IsFiniteType (extend (B 2) 1 b) :=
  not_isFiniteType_extend_of_le ![2, 2, 1] (by decide) (by decide) hb

/-- Joining a new vertex to an inner vertex of `B n` does not give a matrix of finite type. -/
theorem not_isFiniteType_extend_B_of_pos (hp : 1 ≤ p.val) (hpn : p.val + 2 ≤ n) (hb : b ≤ -1) :
    ¬IsFiniteType (extend (B n) p b) := fun h => by
  refine h.false_of_chain (m := n - 2 - p.val) (fun k => ⟨p.val + k.val, by omega⟩)
    (fun a c hac => by simpa [Fin.ext_iff] using hac) (fun k => ?_)
    {Fin.last n, ⟨p.val - 1, by omega⟩} {⟨n - 1, by omega⟩} ?_ ?_ ?_ (fun _ => 1)
    (fun _ => zero_le_one) ?_ ?_ ?_ ?_
  · simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    grind
  · intro j hj k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_last] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · intro j hj k
    simp only [Finset.mem_singleton, Fin.ext_iff] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · simp only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_last]
    omega
  · rw [Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega)]
    simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero] <;> grind
  · rw [Finset.sum_singleton]
    simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_last]
    grind
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_last]
    grind

/-- Joining a new vertex to a vertex of `B n` other than the last by a multiple bond does not give
a matrix of finite type. -/
theorem not_isFiniteType_extend_B_of_le (hpn : p.val + 2 ≤ n) (hb : b ≤ -2) :
    ¬IsFiniteType (extend (B n) p b) := fun h => by
  refine h.false_of_chain (m := n - 2 - p.val) (fun k => ⟨p.val + k.val, by omega⟩)
    (fun a c hac => by simpa [Fin.ext_iff] using hac) (fun k => ?_)
    {Fin.last n} {⟨n - 1, by omega⟩} ?_ ?_ ?_ (fun _ => 1) (fun _ => zero_le_one) ?_ ?_ ?_ ?_
  · simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    grind
  · intro j hj k
    simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_last] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · intro j hj k
    simp only [Finset.mem_singleton, Fin.ext_iff] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · simp only [Finset.disjoint_singleton_right, Finset.mem_singleton, Fin.ext_iff, Fin.val_last]
    omega
  · rw [Finset.sum_singleton]
    simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · rw [Finset.sum_singleton]
    simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_last]
    grind
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp only [extend, B, of_apply, Fin.ext_iff, Fin.val_last]
    grind

/-- An extension of `B n`, for `2 ≤ n`, of finite type by a vertex joined to one vertex is
standard. -/
theorem isStandard_extend_B (hn : 2 ≤ n) (p : Fin n) (hb : b ≤ -1)
    (h : IsFiniteType (extend (B n) p b)) : IsStandard (extend (B n) p b) := by
  have hpn := p.isLt
  by_cases hlast : p.val + 1 = n
  · by_cases hb2 : b ≤ -2
    · exact absurd (h.extend_B_window (m := 2) le_rfl hn 1 (by simp; omega))
        (not_isFiniteType_extend_B_two hb2)
    obtain rfl : b = -1 := by omega
    by_cases h4 : 4 ≤ n
    · exact absurd (h.extend_B_window (m := 4) (by omega) h4 3 (by simp; omega))
        (not_isFiniteType_extend_B_four le_rfl)
    obtain rfl | rfl : n = 2 ∨ n = 3 := by omega
    · obtain rfl : p = 1 := Fin.ext (by simp; omega)
      exact (IsDynkin.C 3 le_rfl).isStandard (f := ![2, 1, 0]) (by decide) (by decide)
    · obtain rfl : p = 2 := Fin.ext (by simp; omega)
      exact IsDynkin.F₄.isStandard_of_eq (by decide)
  by_cases hp0 : 1 ≤ p.val
  · exact absurd h (not_isFiniteType_extend_B_of_pos hp0 (by omega) hb)
  by_cases hb2 : b ≤ -2
  · exact absurd h (not_isFiniteType_extend_B_of_le (by omega) hb2)
  obtain rfl : b = -1 := by omega
  exact (IsDynkin.B (n + 1) (by omega)).isStandard (cases_last_castSucc_bijective n)
    (extend_B_submatrix_cases hn (by omega))

/-! ### Type `C` -/

/-- Joining a new vertex to the first vertex of `C n` by a simple bond gives `C (n + 1)`, the new
vertex being the first. -/
theorem extend_C_submatrix_cases (hn : 2 ≤ n) (hp : p.val = 0) :
    (extend (C n) p (-1)).submatrix (Fin.cases (Fin.last n) Fin.castSucc)
      (Fin.cases (Fin.last n) Fin.castSucc) = C (n + 1) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [submatrix_apply, Fin.cases_zero, Fin.cases_succ, extend_castSucc_castSucc,
      extend_last_castSucc, extend_castSucc_last, extend_last_last, C, of_apply,
      Fin.ext_iff, Fin.val_succ, Fin.val_zero] <;> grind

/-- The restriction of `C n` to its last `m ≥ 2` vertices is `C m`. -/
theorem C_submatrix_add (hm : 2 ≤ m) (hmn : m ≤ n) :
    (C n).submatrix (fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n))
      (fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n)) = C m := by
  ext i j
  simp only [C, of_apply, Fin.ext_iff, submatrix_apply]
  grind

/-- If an extension of `C n` is of finite type, so is the extension of the `C m` on the last `m`
vertices, when the new vertex is attached to one of them. -/
theorem IsFiniteType.extend_C_window (h : IsFiniteType (extend (C n) p b)) (hm : 2 ≤ m)
    (hmn : m ≤ n) (p' : Fin m) (hp : p.val = p'.val + (n - m)) :
    IsFiniteType (extend (C m) p' b) := by
  have hg : Function.Injective fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n) :=
    fun a c hac => by simpa [Fin.ext_iff] using hac
  have hp' : (⟨p' + (n - m), by omega⟩ : Fin n) = p := Fin.ext hp.symm
  exact IsFiniteType.extend_of_submatrix hg (C_submatrix_add hm hmn) (by simpa only [hp'] using h)

/-- A path of five vertices whose second bond is double, pointing away from the end (an affine
diagram), does not occur in finite type. -/
theorem not_isFiniteType_extend_C_four (hb : b ≤ -1) : ¬IsFiniteType (extend (C 4) 3 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 3, 4, 2] (by decide) le_rfl hb

/-- Two multiple bonds pointing away from a vertex do not occur in finite type. -/
theorem not_isFiniteType_extend_C_two (hb : b ≤ -2) : ¬IsFiniteType (extend (C 2) 1 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 1] (by decide) (by decide) hb

/-- Joining a new vertex to an inner vertex of `C n` does not give a matrix of finite type. -/
theorem not_isFiniteType_extend_C_of_pos (hp : 1 ≤ p.val) (hpn : p.val + 2 ≤ n) (hb : b ≤ -1) :
    ¬IsFiniteType (extend (C n) p b) := fun h => by
  refine h.false_of_chain (m := n - 2 - p.val) (fun k => ⟨p.val + k.val, by omega⟩)
    (fun a c hac => by simpa [Fin.ext_iff] using hac) (fun k => ?_)
    {Fin.last n, ⟨p.val - 1, by omega⟩} {⟨n - 1, by omega⟩} ?_ ?_ ?_
    (fun j => if j.val = n - 1 then 2 else 1) (fun _ => by positivity) ?_ ?_ ?_ ?_
  · simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    grind
  · intro j hj k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_last] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · intro j hj k
    simp only [Finset.mem_singleton, Fin.ext_iff] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · simp only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_last]
    omega
  · rw [Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega)]
    simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero] <;> grind
  · rw [Finset.sum_singleton]
    simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_last]
    grind
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_last]
    grind

/-- Joining a new vertex to a vertex of `C n` other than the last by a multiple bond does not give
a matrix of finite type. -/
theorem not_isFiniteType_extend_C_of_le (hpn : p.val + 2 ≤ n) (hb : b ≤ -2) :
    ¬IsFiniteType (extend (C n) p b) := fun h => by
  refine h.false_of_chain (m := n - 2 - p.val) (fun k => ⟨p.val + k.val, by omega⟩)
    (fun a c hac => by simpa [Fin.ext_iff] using hac) (fun k => ?_)
    {Fin.last n} {⟨n - 1, by omega⟩} ?_ ?_ ?_
    (fun j => if j.val = n - 1 then 2 else 1) (fun _ => by positivity) ?_ ?_ ?_ ?_
  · simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    grind
  · intro j hj k
    simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_last] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · intro j hj k
    simp only [Finset.mem_singleton, Fin.ext_iff] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · simp only [Finset.disjoint_singleton_right, Finset.mem_singleton, Fin.ext_iff, Fin.val_last]
    omega
  · rw [Finset.sum_singleton]
    simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · rw [Finset.sum_singleton]
    simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_last]
    grind
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp only [extend, C, of_apply, Fin.ext_iff, Fin.val_last]
    grind

/-- An extension of `C n`, for `3 ≤ n`, of finite type by a vertex joined to one vertex is
standard. -/
theorem isStandard_extend_C (hn : 3 ≤ n) (p : Fin n) (hb : b ≤ -1)
    (h : IsFiniteType (extend (C n) p b)) : IsStandard (extend (C n) p b) := by
  have hpn := p.isLt
  by_cases hlast : p.val + 1 = n
  · by_cases hb2 : b ≤ -2
    · exact absurd (h.extend_C_window (m := 2) le_rfl (by omega) 1 (by simp; omega))
        (not_isFiniteType_extend_C_two hb2)
    obtain rfl : b = -1 := by omega
    by_cases h4 : 4 ≤ n
    · exact absurd (h.extend_C_window (m := 4) (by omega) h4 3 (by simp; omega))
        (not_isFiniteType_extend_C_four le_rfl)
    obtain rfl : n = 3 := by omega
    obtain rfl : p = 2 := Fin.ext (by simp; omega)
    exact IsDynkin.F₄.isStandard (f := ![3, 2, 1, 0]) (by decide) (by decide)
  by_cases hp0 : 1 ≤ p.val
  · exact absurd h (not_isFiniteType_extend_C_of_pos hp0 (by omega) hb)
  by_cases hb2 : b ≤ -2
  · exact absurd h (not_isFiniteType_extend_C_of_le (by omega) hb2)
  obtain rfl : b = -1 := by omega
  exact (IsDynkin.C (n + 1) (by omega)).isStandard (cases_last_castSucc_bijective n)
    (extend_C_submatrix_cases (by omega) (by omega))

end CartanMatrix
