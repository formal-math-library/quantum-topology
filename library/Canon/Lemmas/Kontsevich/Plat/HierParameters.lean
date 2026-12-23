import Canon.Lemmas.Kontsevich.Plat.WordPath

/-!
# Hierarchical parameters of a word path

The base points `x j = ε ^ (n - 1 - j)` and the radii `δ p = ε ^ (n - p)` are the parameters of
a word path (`Kontsevich.Plat.wordPath`) at the scale `ε`: every base point is `ε` times the
next one, the last one is `1`, and the radius at the place `p` is `ε ^ 2` times the base point
at the place `p + 1`. In the scale in which `x (p + 1) = 1`, the slide of a letter at `p` goes
from `ε` to `1 - 2 * ε ^ 2`, the points to the left of `p` lie within `ε ^ 2` of the origin and
the points to the right of `p + 1` lie beyond `ε⁻¹`.

## Main definitions

* `Kontsevich.Plat.hierBase n ε`, `Kontsevich.Plat.hierRadius n ε`: the parameters.

## Main statements

* `Kontsevich.Plat.isAdmissible_hier`: the parameters are admissible for `0 < ε < 1 / 2`.
-/

open scoped ContDiff

namespace Kontsevich.Plat

variable {n : ℕ}

/-- The hierarchical base points at the scale `ε`: the place `j` of `n` is at
`ε ^ (n - 1 - j)`. -/
def hierBase (n : ℕ) (ε : ℝ) (j : Fin n) : ℝ :=
  ε ^ (n - 1 - j.val)

/-- The hierarchical radii at the scale `ε`: the half turn of a letter at the place `p` of `n`
has radius `ε ^ (n - p)`. -/
def hierRadius (n : ℕ) (ε : ℝ) (p : Fin (n - 1)) : ℝ :=
  ε ^ (n - p.val)

/-- Every hierarchical base point is `ε` times the next one. -/
theorem hierBase_eq_mul_succ (ε : ℝ) (p : Fin (n - 1)) :
    hierBase n ε ⟨p.val, by omega⟩ = ε * hierBase n ε ⟨p.val + 1, by omega⟩ := by
  have hp := p.isLt
  rw [hierBase, hierBase, ← pow_succ']
  congr 1
  simp only
  omega

/-- The hierarchical radius at the place `p` is `ε` times the base point at `p`. -/
theorem hierRadius_eq_mul_base (ε : ℝ) (p : Fin (n - 1)) :
    hierRadius n ε p = ε * hierBase n ε ⟨p.val, by omega⟩ := by
  have hp := p.isLt
  rw [hierRadius, hierBase, ← pow_succ']
  congr 1
  simp only
  omega

/-- The hierarchical radius at the place `p` is `ε ^ 2` times the base point at `p + 1`. -/
theorem hierRadius_eq_mul_succ (ε : ℝ) (p : Fin (n - 1)) :
    hierRadius n ε p = ε ^ 2 * hierBase n ε ⟨p.val + 1, by omega⟩ := by
  rw [hierRadius_eq_mul_base, hierBase_eq_mul_succ]
  ring

/-- The hierarchical base points are positive. -/
theorem hierBase_pos {ε : ℝ} (hε : 0 < ε) (j : Fin n) : 0 < hierBase n ε j :=
  pow_pos hε _

/-- The hierarchical radii are positive. -/
theorem hierRadius_pos {ε : ℝ} (hε : 0 < ε) (p : Fin (n - 1)) : 0 < hierRadius n ε p :=
  pow_pos hε _

/-- The hierarchical base points increase strictly for `0 < ε < 1`. -/
theorem strictMono_hierBase {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : StrictMono (hierBase n ε) := by
  intro i j hij
  have hj := j.isLt
  exact pow_lt_pow_right_of_lt_one₀ hε hε1 (by
    have : i.val < j.val := hij
    omega)

/-- The length of the slide of a letter at the place `p` for the hierarchical parameters: the
slide goes from `ε` to `1 - 2 * ε ^ 2` in the scale of the base point at `p + 1`. -/
theorem slideLength_hier (ε : ℝ) (p : Fin (n - 1)) :
    slideLength (hierBase n ε) (hierRadius n ε) p =
      hierBase n ε ⟨p.val + 1, by omega⟩ * (1 - 2 * ε ^ 2 - ε) := by
  rw [slideLength, hierRadius_eq_mul_succ, hierBase_eq_mul_succ]
  ring

/-- The hierarchical parameters are admissible for `0 < ε < 1 / 2`. -/
theorem isAdmissible_hier {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    IsAdmissible (hierBase n ε) (hierRadius n ε) := by
  refine ⟨strictMono_hierBase hε (by linarith), hierRadius_pos hε, fun p => ?_⟩
  rw [slideLength_hier]
  exact mul_pos (hierBase_pos hε _) (by nlinarith)

end Kontsevich.Plat
