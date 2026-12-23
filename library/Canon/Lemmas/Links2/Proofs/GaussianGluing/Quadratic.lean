import Canon.Aarhus.Proofs.ClosedValue
import Canon.Lemmas.Links2.Proofs.GaussianGluing.StrutPairing

/-!
# The quadratic of a Gaussian series

The proofs on the negative-dimensional integral take the combination `½ ∑ Λ x y • s_{xy}` of struts
`s_{xy}`.  It is the official combination of struts of the matrix `½ Λ`.

## Main results

* `Published2.Links.GaussianGluing.coloured_colouredStrut`: the struts agree.
* `Published2.Links.GaussianGluing.coloured_quadratic`: so do their combinations.
-/

open Jacobi FiniteTypeFoundations

namespace Published2.Links.GaussianGluing

variable {K : Type} [Field K] {p : ℕ}

/-- A strut of the proofs is the official strut with the same colours. -/
theorem coloured_colouredStrut (x y : Colour p) :
    coloured K p (colouredStrut K x y) = DiagramSpace.strut K x y := by
  refine (coloured_of (SmallDiagram.strandChord x y)).trans
    (congrArg (DiagramSpace.of K SmallDiagram.strut.graph) (funext fun l => ?_))
  change Fin 2 at l
  fin_cases l
  · exact SmallDiagram.strandChord_site_zero x y
  · exact SmallDiagram.strandChord_site_one x y

/-- For every square matrix `Λ`, the quadratic `½ ∑ Λ x y • s_{xy}` of the proofs is the official
combination of struts of the matrix `½ Λ`. -/
theorem coloured_quadratic [CharZero K] (Λ : Matrix (Colour p) (Colour p) K) :
    coloured K p (Jacobi.quadratic Λ) = DiagramSpace.strutsOfMatrix K ((2 : K)⁻¹ • Λ) := by
  simp only [Jacobi.quadratic, map_smul, map_sum, coloured_colouredStrut,
    DiagramSpace.strutsOfMatrix, Matrix.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

end Published2.Links.GaussianGluing
