/-
Extensions of the exceptional Cartan matrices by a vertex joined to one vertex: those of finite
type are `E₇` (from `E₆`) and `E₈` (from `E₇`) up to relabelling.
-/
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixExtend

/-!
# Extensions of the exceptional Cartan matrices

Joining a new vertex to the vertex `p` of `E₆`, `E₇`, `E₈`, `F₄` or `G₂` gives a matrix of finite
type in three cases only: `E₆` with a simple bond at either end of its long leg gives `E₇`, and
`E₇` with a simple bond at the end of its long leg gives `E₈`. In every other case the file gives
a nonzero vector `x ≥ 0` with `x i * (M *ᵥ x) i ≤ 0` for all `i`.

## Main results

* `CartanMatrix.isStandard_extend_E₆`, `CartanMatrix.isStandard_extend_E₇`: an extension of `E₆`
  or `E₇` of finite type is standard.
* `CartanMatrix.not_isFiniteType_extend_E₈`, `CartanMatrix.not_isFiniteType_extend_F₄`,
  `CartanMatrix.not_isFiniteType_extend_G₂`: no extension of `E₈`, `F₄`, `G₂` is of finite type.
-/

namespace CartanMatrix

open Matrix

variable {b : ℤ}

/-- No extension of `E₆` by a vertex joined to one vertex by a multiple bond is of finite type. -/
theorem not_isFiniteType_extend_E₆ (p : Fin 6) (hb : b ≤ -2) : ¬IsFiniteType (extend E₆ p b) := by
  fin_cases p
  · exact not_isFiniteType_extend_of_le ![2, 1, 2, 2, 1, 0, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![1, 2, 2, 3, 2, 1, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![1, 1, 2, 2, 1, 0, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 1, 0, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 1, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 2, 1] (by decide) (by decide) hb

/-- An extension of `E₆` of finite type by a vertex joined to one vertex is standard. -/
theorem isStandard_extend_E₆ (p : Fin 6) (hb : b ≤ -1) (h : IsFiniteType (extend E₆ p b)) :
    IsStandard (extend E₆ p b) := by
  by_cases hb2 : b ≤ -2
  · exact absurd h (not_isFiniteType_extend_E₆ p hb2)
  obtain rfl : b = -1 := by omega
  fin_cases p
  · exact IsDynkin.E₇.isStandard (f := ![5, 1, 4, 3, 2, 0, 6]) (by decide) (by decide)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![1, 2, 2, 3, 2, 1, 1] (by decide) le_rfl le_rfl)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![1, 1, 2, 2, 1, 0, 1] (by decide) le_rfl le_rfl)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![0, 1, 1, 2, 1, 0, 1] (by decide) le_rfl le_rfl)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 1, 1] (by decide) le_rfl le_rfl)
  · exact IsDynkin.E₇.isStandard_of_eq (by decide)

/-- No extension of `E₇` by a vertex joined to one vertex by a multiple bond is of finite type. -/
theorem not_isFiniteType_extend_E₇ (p : Fin 7) (hb : b ≤ -2) : ¬IsFiniteType (extend E₇ p b) := by
  fin_cases p
  · exact not_isFiniteType_extend_of_le ![2, 2, 3, 4, 3, 2, 1, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![1, 2, 2, 3, 2, 1, 0, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![1, 1, 2, 2, 1, 0, 0, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 1, 0, 0, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 1, 0, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 2, 1, 1] (by decide) (by decide) hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 2, 2, 1] (by decide) (by decide) hb

/-- An extension of `E₇` of finite type by a vertex joined to one vertex is standard. -/
theorem isStandard_extend_E₇ (p : Fin 7) (hb : b ≤ -1) (h : IsFiniteType (extend E₇ p b)) :
    IsStandard (extend E₇ p b) := by
  by_cases hb2 : b ≤ -2
  · exact absurd h (not_isFiniteType_extend_E₇ p hb2)
  obtain rfl : b = -1 := by omega
  fin_cases p
  · exact absurd h
      (not_isFiniteType_extend_of_le ![2, 2, 3, 4, 3, 2, 1, 1] (by decide) le_rfl le_rfl)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![1, 2, 2, 3, 2, 1, 0, 1] (by decide) le_rfl le_rfl)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![1, 1, 2, 2, 1, 0, 0, 1] (by decide) le_rfl le_rfl)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![0, 1, 1, 2, 1, 0, 0, 1] (by decide) le_rfl le_rfl)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 1, 0, 1] (by decide) le_rfl le_rfl)
  · exact absurd h
      (not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 2, 1, 1] (by decide) le_rfl le_rfl)
  · exact IsDynkin.E₈.isStandard_of_eq (by decide)

/-- No extension of `E₈` by a vertex joined to one vertex is of finite type. -/
theorem not_isFiniteType_extend_E₈ (p : Fin 8) (hb : b ≤ -1) : ¬IsFiniteType (extend E₈ p b) := by
  fin_cases p
  · exact not_isFiniteType_extend_of_le ![2, 2, 3, 4, 3, 2, 1, 0, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![1, 2, 2, 3, 2, 1, 0, 0, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![1, 1, 2, 2, 1, 0, 0, 0, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 1, 0, 0, 0, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 1, 0, 0, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 2, 1, 0, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![0, 1, 1, 2, 2, 2, 2, 1, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![2, 3, 4, 6, 5, 4, 3, 2, 1] (by decide) le_rfl hb

/-- No extension of `F₄` by a vertex joined to one vertex is of finite type. -/
theorem not_isFiniteType_extend_F₄ (p : Fin 4) (hb : b ≤ -1) : ¬IsFiniteType (extend F₄ p b) := by
  fin_cases p
  · exact not_isFiniteType_extend_of_le ![2, 3, 2, 1, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![1, 2, 1, 0, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![0, 2, 2, 1, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![2, 4, 3, 2, 1] (by decide) le_rfl hb

/-- No extension of `G₂` by a vertex joined to one vertex is of finite type. -/
theorem not_isFiniteType_extend_G₂ (p : Fin 2) (hb : b ≤ -1) : ¬IsFiniteType (extend G₂ p b) := by
  fin_cases p
  · exact not_isFiniteType_extend_of_le ![2, 1, 1] (by decide) le_rfl hb
  · exact not_isFiniteType_extend_of_le ![3, 2, 1] (by decide) le_rfl hb

end CartanMatrix
