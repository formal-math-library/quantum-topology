/-
The torsion of two representations of free groups that agree on a surface group.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.Fox
import Canon.Lemmas.Gauge.SplittingTorsion.FourTerm

/-!
# The torsion of a representation of a marked splitting

A marked splitting gives the words `wU` and `wV` of the generators of the surface in the free
generators of the two handlebodies, and the relator `R` of the surface.  Representations `u` and
`v` of the two free groups that agree on the surface give the complex
`ℝⁿ → (ℝⁿ)^(2g) → (ℝⁿ)^(2g) → ℝⁿ` with the maps `(u - 1; v - 1)`, `[J wU | -J wV]` and the
derivatives of `R`.

* `Gauge.SplittingTorsion.pairTorsion`: its torsion.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

variable {α β ι n : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
  [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- The torsion of the representations `u` and `v` of the free groups on `α` and `β`, for the
words `wU` and `wV` of the generators `ι` of a surface and its relator `R`. -/
def pairTorsion (R : FreeGroup ι) (wU : ι → FreeGroup α) (wV : ι → FreeGroup β)
    (u : FreeGroup α →* Matrix n n ℝ) (v : FreeGroup β →* Matrix n n ℝ) : ℝ :=
  fourTermTorsion (fromRows (foxColumn u) (foxColumn v))
    (fromCols (foxJacobian u wU) (-foxJacobian v wV)) (fox (u.comp (FreeGroup.lift wU)) R)

end Gauge.SplittingTorsion
