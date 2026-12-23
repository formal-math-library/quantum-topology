/-
Extensions of the Cartan matrix `A n` by a vertex joined to one vertex: those of finite type are
`A (n + 1)`, `B (n + 1)`, `D (n + 1)`, `E₆`, `E₇`, `E₈` and `G₂` up to relabelling.
-/
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixExtend

/-!
# Extensions of the Cartan matrix of type `A`

The matrix `A n` is the path on the vertices `0, …, n - 1`. Joining a new vertex to the vertex
`p` by a simple bond gives `A (n + 1)` when `p` is an end, `D (n + 1)` when `p` is next to an
end, `E₆`, `E₇`, `E₈` when `p` is third from an end and `n` is `5`, `6`, `7`, and otherwise a
matrix containing the affine diagram of type `E₇` or `E₈`. A double bond gives `B (n + 1)` at
an end, a triple bond gives `G₂` for `n = 1`, and no other bond is of finite type.

## Main result

* `CartanMatrix.isStandard_extend_A`: an extension of `A n` of finite type is standard.
-/

namespace CartanMatrix

open Matrix

variable {n m : ℕ} {p : Fin n} {b : ℤ}

/-- Joining a new vertex to the last vertex of `A n` by a simple bond gives `A (n + 1)`. -/
theorem extend_A_eq_A (hp : p.val + 1 = n) : extend (A n) p (-1) = A (n + 1) := by
  ext i j
  simp only [extend, A, of_apply, Fin.ext_iff]
  grind

/-- Joining a new vertex to the vertex before the last of `A n` by a simple bond gives
`D (n + 1)`. -/
theorem extend_A_eq_D (hp : p.val + 2 = n) (hn : 3 ≤ n) : extend (A n) p (-1) = D (n + 1) := by
  ext i j
  simp only [extend, A, D, of_apply, Fin.ext_iff]
  grind

/-- Joining a new vertex to the last vertex of `A n` by a double bond pointing to the new vertex
gives `B (n + 1)`. -/
theorem extend_A_eq_B (hp : p.val + 1 = n) : extend (A n) p (-2) = B (n + 1) := by
  ext i j
  simp only [extend, A, B, of_apply, Fin.ext_iff]
  grind

/-- The restriction of `A n` to `m` consecutive vertices is `A m`. -/
theorem A_submatrix_add (off : ℕ) (h : m + off ≤ n) :
    (A n).submatrix (fun k : Fin m => (⟨k + off, by omega⟩ : Fin n))
      (fun k : Fin m => (⟨k + off, by omega⟩ : Fin n)) = A m := by
  ext i j
  simp only [A, of_apply, Fin.ext_iff, submatrix_apply]
  grind

/-- Reversing the order of the vertices does not change `A n`. -/
theorem A_submatrix_rev (n : ℕ) : (A n).submatrix Fin.rev Fin.rev = A n := by
  ext i j
  simp only [A, of_apply, Fin.ext_iff, submatrix_apply, Fin.val_rev]
  grind

/-- If an extension of `A n` is of finite type, so is the extension of the `A m` on `m`
consecutive vertices among which is the vertex where the new vertex is attached. -/
theorem IsFiniteType.extend_A_window (h : IsFiniteType (extend (A n) p b)) (off : ℕ)
    (hoff : m + off ≤ n) (p' : Fin m) (hp : p.val = p'.val + off) :
    IsFiniteType (extend (A m) p' b) := by
  have hg : Function.Injective fun k : Fin m => (⟨k + off, by omega⟩ : Fin n) :=
    fun a c hac => by simpa [Fin.ext_iff] using hac
  have hp' : (⟨p' + off, by omega⟩ : Fin n) = p := Fin.ext hp.symm
  exact IsFiniteType.extend_of_submatrix hg (A_submatrix_add off hoff) (by simpa only [hp'] using h)

/-- A vertex with three legs of lengths `1`, `3`, `3` (the affine diagram of type `E₇`) does not
occur in finite type. -/
theorem not_isFiniteType_extend_A_seven (hb : b ≤ -1) : ¬IsFiniteType (extend (A 7) 3 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 3, 4, 3, 2, 1, 2] (by decide) le_rfl hb

/-- A vertex with three legs of lengths `1`, `2`, `5` (the affine diagram of type `E₈`) does not
occur in finite type. -/
theorem not_isFiniteType_extend_A_eight (hb : b ≤ -1) : ¬IsFiniteType (extend (A 8) 5 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 3, 4, 5, 6, 4, 2, 3] (by decide) le_rfl hb

/-- A vertex with two neighbours and a multiple bond to a third does not occur in finite type. -/
theorem not_isFiniteType_extend_A_three (hb : b ≤ -2) : ¬IsFiniteType (extend (A 3) 1 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 1, 1] (by decide) (by decide) hb

/-- A vertex with a neighbour and a triple bond to another does not occur in finite type. -/
theorem not_isFiniteType_extend_A_two (hb : b ≤ -3) : ¬IsFiniteType (extend (A 2) 1 b) :=
  not_isFiniteType_extend_of_le ![1, 2, 1] (by decide) (by decide) hb

/-- An extension of `A n` of finite type at a vertex of the second half of the path is
standard. -/
theorem isStandard_extend_A_of_le (hp : n ≤ 2 * p.val + 1) (hb : -3 ≤ b) (hb' : b ≤ -1)
    (h : IsFiniteType (extend (A n) p b)) : IsStandard (extend (A n) p b) := by
  have hpn := p.isLt
  obtain rfl | rfl | rfl : b = -1 ∨ b = -2 ∨ b = -3 := by omega
  · by_cases h3 : p.val + 4 ≤ n
    · exact absurd (h.extend_A_window (m := 7) (p.val - 3) (by omega) 3 (by simp; omega))
        (not_isFiniteType_extend_A_seven le_rfl)
    by_cases h0 : p.val + 1 = n
    · exact (IsDynkin.A (n + 1) (by omega)).isStandard_of_eq (extend_A_eq_A h0)
    by_cases h1 : p.val + 2 = n
    · exact (IsDynkin.D (n + 1) (by omega)).isStandard_of_eq (extend_A_eq_D h1 (by omega))
    by_cases h8 : 8 ≤ n
    · exact absurd (h.extend_A_window (m := 8) (n - 8) (by omega) 5 (by simp; omega))
        (not_isFiniteType_extend_A_eight le_rfl)
    obtain rfl | rfl | rfl : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    · obtain rfl : p = 2 := Fin.ext (by simp; omega)
      exact IsDynkin.E₆.isStandard (f := ![0, 5, 1, 2, 3, 4]) (by decide) (by decide)
    · obtain rfl : p = 3 := Fin.ext (by simp; omega)
      exact IsDynkin.E₇.isStandard (f := ![5, 6, 4, 3, 2, 1, 0]) (by decide) (by decide)
    · obtain rfl : p = 4 := Fin.ext (by simp; omega)
      exact IsDynkin.E₈.isStandard (f := ![6, 7, 5, 4, 3, 2, 1, 0]) (by decide) (by decide)
  · by_cases h0 : p.val + 1 = n
    · exact (IsDynkin.B (n + 1) (by omega)).isStandard_of_eq (extend_A_eq_B h0)
    · exact absurd (h.extend_A_window (m := 3) (p.val - 1) (by omega) 1 (by simp; omega))
        (not_isFiniteType_extend_A_three le_rfl)
  · by_cases h1 : n = 1
    · subst h1
      obtain rfl : p = 0 := Subsingleton.elim p 0
      exact IsDynkin.G₂.isStandard_of_eq (by decide)
    · exact absurd (h.extend_A_window (m := 2) (p.val - 1) (by omega) 1 (by simp; omega))
        (not_isFiniteType_extend_A_two le_rfl)

/-- An extension of `A n` of finite type by a vertex joined to one vertex, with bond `-3 ≤ b`,
is standard. -/
theorem isStandard_extend_A (p : Fin n) (hb : -3 ≤ b) (hb' : b ≤ -1)
    (h : IsFiniteType (extend (A n) p b)) : IsStandard (extend (A n) p b) := by
  by_cases hp : n ≤ 2 * p.val + 1
  · exact isStandard_extend_A_of_le hp hb hb' h
  · have h' : IsFiniteType (extend (A n) p.rev b) :=
      IsFiniteType.extend_of_submatrix Fin.rev_injective (A_submatrix_rev n) (by simpa using h)
    have hs := isStandard_extend_A_of_le (p := p.rev) (by simp only [Fin.val_rev]; omega) hb hb' h'
    simpa using hs.extend_of_submatrix Fin.rev_bijective (A_submatrix_rev n)

end CartanMatrix
