/-
Extensions of the Cartan matrix `D n` by a vertex joined to one vertex: those of finite type are
`D (n + 1)`, `E₆`, `E₇` and `E₈` up to relabelling.
-/
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixExtend

/-!
# Extensions of the Cartan matrix of type `D`

The matrix `D n` is the path on the vertices `0, …, n - 3` with the two further vertices `n - 2`
and `n - 1` joined to `n - 3`. Joining a new vertex by a simple bond to the vertex `0` gives
`D (n + 1)`; joining it to `n - 2` or to `n - 1` gives `D 5`, `E₆`, `E₇`, `E₈` for `n = 4`, `5`,
`6`, `7`; no other extension is of finite type.

## Main result

* `CartanMatrix.isStandard_extend_D`: an extension of `D n` (`4 ≤ n`) of finite type is standard.
-/

namespace CartanMatrix

open Matrix

variable {n m : ℕ} {p : Fin n} {b : ℤ}

/-- Joining a new vertex to the first vertex of `D n` by a simple bond gives `D (n + 1)`, the new
vertex being the first. -/
theorem extend_D_submatrix_cases (hn : 4 ≤ n) (hp : p.val = 0) :
    (extend (D n) p (-1)).submatrix (Fin.cases (Fin.last n) Fin.castSucc)
      (Fin.cases (Fin.last n) Fin.castSucc) = D (n + 1) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [submatrix_apply, Fin.cases_zero, Fin.cases_succ, extend_castSucc_castSucc,
      extend_last_castSucc, extend_castSucc_last, extend_last_last, D, of_apply,
      Fin.ext_iff, Fin.val_succ, Fin.val_zero] <;> grind

/-- The restriction of `D n` to its last `m ≥ 3` vertices is `D m`. -/
theorem D_submatrix_add (hm : 3 ≤ m) (hmn : m ≤ n) :
    (D n).submatrix (fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n))
      (fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n)) = D m := by
  ext i j
  simp only [D, of_apply, Fin.ext_iff, submatrix_apply]
  grind (splits := 20)

/-- If an extension of `D n` is of finite type, so is the extension of the `D m` on the last `m`
vertices, when the new vertex is attached to one of them. -/
theorem IsFiniteType.extend_D_window (h : IsFiniteType (extend (D n) p b)) (hm : 3 ≤ m)
    (hmn : m ≤ n) (p' : Fin m) (hp : p.val = p'.val + (n - m)) :
    IsFiniteType (extend (D m) p' b) := by
  have hg : Function.Injective fun k : Fin m => (⟨k + (n - m), by omega⟩ : Fin n) :=
    fun a c hac => by simpa [Fin.ext_iff] using hac
  have hp' : (⟨p' + (n - m), by omega⟩ : Fin n) = p := Fin.ext hp.symm
  exact IsFiniteType.extend_of_submatrix hg (D_submatrix_add hm hmn) (by simpa only [hp'] using h)

/-- A vertex with three legs of lengths `1`, `2`, `5` (the affine diagram of type `E₈`), the new
vertex prolonging the last vertex of `D 8`, does not occur in finite type. -/
theorem not_isFiniteType_extend_D_eight_seven (hb : b ≤ -1) :
    ¬IsFiniteType (extend (D 8) 7 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 3, 4, 5, 6, 3, 4, 2] (by decide) le_rfl hb

/-- A vertex with three legs of lengths `1`, `2`, `5` (the affine diagram of type `E₈`), the new
vertex prolonging the vertex before the last of `D 8`, does not occur in finite type. -/
theorem not_isFiniteType_extend_D_eight_six (hb : b ≤ -1) : ¬IsFiniteType (extend (D 8) 6 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 3, 4, 5, 6, 4, 3, 2] (by decide) le_rfl hb

/-- A vertex with four neighbours does not occur in finite type. -/
theorem not_isFiniteType_extend_D_four_one (hb : b ≤ -1) : ¬IsFiniteType (extend (D 4) 1 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 1, 1, 1] (by decide) le_rfl hb

/-- A vertex with three neighbours, the last of which carries a multiple bond, does not occur in
finite type. -/
theorem not_isFiniteType_extend_D_four_three (hb : b ≤ -2) : ¬IsFiniteType (extend (D 4) 3 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 1, 2, 1] (by decide) (by decide) hb

/-- A vertex with three neighbours, the second of which carries a multiple bond, does not occur
in finite type. -/
theorem not_isFiniteType_extend_D_four_two (hb : b ≤ -2) : ¬IsFiniteType (extend (D 4) 2 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 2, 1, 1] (by decide) (by decide) hb

/-- Joining a new vertex to an inner vertex of the path of `D n` other than the branch vertex
does not give a matrix of finite type. -/
theorem not_isFiniteType_extend_D_of_pos (hp : 1 ≤ p.val) (hpn : p.val + 4 ≤ n) (hb : b ≤ -1) :
    ¬IsFiniteType (extend (D n) p b) := fun h => by
  refine h.false_of_chain (m := n - 3 - p.val) (fun k => ⟨p.val + k.val, by omega⟩)
    (fun a c hac => by simpa [Fin.ext_iff] using hac) (fun k => ?_)
    {Fin.last n, ⟨p.val - 1, by omega⟩} {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} ?_ ?_ ?_
    (fun _ => 1) (fun _ => zero_le_one) ?_ ?_ ?_ ?_
  · simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    grind
  · intro j hj k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_last] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · intro j hj k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_last]
    omega
  · rw [Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega)]
    simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero] <;> grind
  · rw [Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]
    simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_last]
    grind
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_last] <;> grind

/-- Joining a new vertex by a multiple bond to a vertex of the path of `D n` other than the
branch vertex does not give a matrix of finite type. -/
theorem not_isFiniteType_extend_D_of_le (hpn : p.val + 4 ≤ n) (hb : b ≤ -2) :
    ¬IsFiniteType (extend (D n) p b) := fun h => by
  refine h.false_of_chain (m := n - 3 - p.val) (fun k => ⟨p.val + k.val, by omega⟩)
    (fun a c hac => by simpa [Fin.ext_iff] using hac) (fun k => ?_)
    {Fin.last n} {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} ?_ ?_ ?_
    (fun _ => 1) (fun _ => zero_le_one) ?_ ?_ ?_ ?_
  · simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    grind
  · intro j hj k
    simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_last] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · intro j hj k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj
    simp only [ne_eq, Fin.ext_iff]
    omega
  · simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_last]
    omega
  · rw [Finset.sum_singleton]
    simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    grind
  · rw [Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]
    simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_last]
    grind
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      simp only [extend, D, of_apply, Fin.ext_iff, Fin.val_last] <;> grind

/-- An extension of `D n`, for `4 ≤ n`, of finite type by a vertex joined to one vertex is
standard. -/
theorem isStandard_extend_D (hn : 4 ≤ n) (p : Fin n) (hb : b ≤ -1)
    (h : IsFiniteType (extend (D n) p b)) : IsStandard (extend (D n) p b) := by
  have hpn := p.isLt
  by_cases h3 : p.val + 3 = n
  · exact absurd (h.extend_D_window (m := 4) (by omega) hn 1 (by simp; omega))
      (not_isFiniteType_extend_D_four_one hb)
  by_cases h2 : p.val + 2 = n
  · by_cases hb2 : b ≤ -2
    · exact absurd (h.extend_D_window (m := 4) (by omega) hn 2 (by simp; omega))
        (not_isFiniteType_extend_D_four_two hb2)
    obtain rfl : b = -1 := by omega
    by_cases h8 : 8 ≤ n
    · exact absurd (h.extend_D_window (m := 8) (by omega) h8 6 (by simp; omega))
        (not_isFiniteType_extend_D_eight_six le_rfl)
    obtain rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    · obtain rfl : p = 2 := Fin.ext (by simp; omega)
      exact (IsDynkin.D 5 (by decide)).isStandard (f := ![4, 2, 1, 0, 3]) (by decide) (by decide)
    · obtain rfl : p = 3 := Fin.ext (by simp; omega)
      exact IsDynkin.E₆.isStandard (f := ![0, 4, 1, 2, 3, 5]) (by decide) (by decide)
    · obtain rfl : p = 4 := Fin.ext (by simp; omega)
      exact IsDynkin.E₇.isStandard (f := ![6, 5, 4, 3, 2, 1, 0]) (by decide) (by decide)
    · obtain rfl : p = 5 := Fin.ext (by simp; omega)
      exact IsDynkin.E₈.isStandard (f := ![7, 6, 5, 4, 3, 2, 1, 0]) (by decide) (by decide)
  by_cases h1 : p.val + 1 = n
  · by_cases hb2 : b ≤ -2
    · exact absurd (h.extend_D_window (m := 4) (by omega) hn 3 (by simp; omega))
        (not_isFiniteType_extend_D_four_three hb2)
    obtain rfl : b = -1 := by omega
    by_cases h8 : 8 ≤ n
    · exact absurd (h.extend_D_window (m := 8) (by omega) h8 7 (by simp; omega))
        (not_isFiniteType_extend_D_eight_seven le_rfl)
    obtain rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    · obtain rfl : p = 3 := Fin.ext (by simp; omega)
      exact (IsDynkin.D 5 (by decide)).isStandard (f := ![4, 3, 1, 0, 2]) (by decide) (by decide)
    · obtain rfl : p = 4 := Fin.ext (by simp; omega)
      exact IsDynkin.E₆.isStandard (f := ![0, 3, 1, 2, 4, 5]) (by decide) (by decide)
    · obtain rfl : p = 5 := Fin.ext (by simp; omega)
      exact IsDynkin.E₇.isStandard (f := ![6, 4, 5, 3, 2, 1, 0]) (by decide) (by decide)
    · obtain rfl : p = 6 := Fin.ext (by simp; omega)
      exact IsDynkin.E₈.isStandard (f := ![7, 5, 6, 4, 3, 2, 1, 0]) (by decide) (by decide)
  by_cases hp0 : 1 ≤ p.val
  · exact absurd h (not_isFiniteType_extend_D_of_pos hp0 (by omega) hb)
  by_cases hb2 : b ≤ -2
  · exact absurd h (not_isFiniteType_extend_D_of_le (by omega) hb2)
  obtain rfl : b = -1 := by omega
  exact (IsDynkin.D (n + 1) (by omega)).isStandard (cases_last_castSucc_bijective n)
    (extend_D_submatrix_cases hn (by omega))

end CartanMatrix
