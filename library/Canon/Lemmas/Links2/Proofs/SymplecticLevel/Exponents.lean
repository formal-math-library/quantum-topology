import Canon.Lemmas.TensorCat.SymplecticLevel.Exponents
import Canon.Published2.SymplecticLevel

/-!
# The exponents of diagrams at equal rank and level

For the symplectic fusion category with rank and level `N` the exponents of a diagram,
`TensorCat.SymplecticLevel.expo`, are the entries of its shifted weight in the reversed order, so
that the weights and the eigenvalue built from them are the official ones.

## Main results

* `Published2.Links.SymplecticLevel.expo_rev`
* `Published2.Links.SymplecticLevel.weight_eq_quantumDimension`
* `Published2.Links.SymplecticLevel.boxValue_eq_vectorEigenvalue`
-/

namespace Published2.Links.SymplecticLevel

open Real TensorCat.SymplecticLevel Published2.SymplecticLevel

variable (N : ℕ) (μ : YoungDiagram)

/-- The exponents of a diagram, `TensorCat.SymplecticLevel.expo`, are the entries of its shifted
weight, `Published2.SymplecticLevel.shiftedWeight`, in the reversed order. -/
theorem expo_rev (i : Fin N) : expo N μ i.rev = shiftedWeight N μ i := by
  rw [expo, shiftedWeight, Fin.rev_rev, Fin.val_rev]
  omega

private theorem expo_bot (i : Fin N) : (expo N ⊥ i : ℝ) = (i : ℕ) + 1 := by
  simp [expo, YoungDiagram.rowLen]

private theorem sineDet_expo :
    sineDet (levelAngle N 1) (fun b => (expo N μ b : ℝ)) = (sineMatrix N N μ ⊥).det := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm, ← Matrix.det_transpose]
  refine congrArg Matrix.det (Matrix.ext fun a b => congrArg sin ?_)
  rw [Fin.revPerm_apply, Fin.revPerm_apply, ← expo_rev, ← expo_rev, Fin.rev_rev, Fin.rev_rev,
    expo_bot, levelAngle]
  ring

/-- The weight of a diagram, `TensorCat.SymplecticLevel.weight`, is the quantum dimension at rank
and level `N`, `Published2.SymplecticLevel.quantumDimension`. -/
theorem weight_eq_quantumDimension : weight N μ = quantumDimension N N μ := by
  rw [quantumDimension, sMatrix, ← sineDet_expo, ← sineDet_expo, weight]
  simp only [expo_bot]

/-- The eigenvalue of the one-box diagram, `TensorCat.SymplecticLevel.boxValue`, is the eigenvalue
of the vector representation at the unit object at rank and level `N`,
`Published2.SymplecticLevel.vectorEigenvalue`. -/
theorem boxValue_eq_vectorEigenvalue : boxValue N = vectorEigenvalue N N ⊥ := by
  rw [boxValue, vectorEigenvalue, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.revPerm_apply, ← expo_rev, expo_bot, levelAngle]
  ring_nf

end Published2.Links.SymplecticLevel
