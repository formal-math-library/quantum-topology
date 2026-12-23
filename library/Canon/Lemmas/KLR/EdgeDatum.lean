import Canon.KLR.ParameterPolynomials
import Canon.Lemmas.KLR.RankSingle
import Canon.QuantumGroup.CartanDatum

/-!
# The simply laced Cartan datum with two vertices and one edge

The datum of two vertices `i`, `j` with `i · i = 2` and `i · j = -1`, with the parameter
polynomials `Q_ij(u, v) = Q_ji(u, v) = u + v`.
-/

namespace KLRAlgebra.K0

/-- The Cartan datum of two vertices joined by an edge: `i · i = 2` and `i · j = -1`. -/
def edgeDatum : QuantumGroup.CartanDatum (Fin 2) where
  cartan := Matrix.of fun i j => if i = j then 2 else -1
  d _ := 1
  cartan_diag i := by simp
  cartan_nonpos i j h := by simp [h]
  d_pos _ := Nat.one_pos
  symm i j := by simp [eq_comm]

/-- The parameter polynomials of the edge: `u + v` off the diagonal, `0` on it. -/
noncomputable def edgeParameters : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ :=
  fun i j => if i = j then 0 else MvPolynomial.X 0 + MvPolynomial.X 1

/-- `edgeParameters` is a choice of parameter polynomials of the edge. -/
theorem isParameterPolynomials_edgeParameters :
    KLR.IsParameterPolynomials edgeDatum edgeParameters where
  diag i := if_pos rfl
  isWeightedHomogeneous i j hij := by
    simp only [edgeParameters, if_neg hij, edgeDatum, Matrix.of_apply]
    norm_num
    exact (MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 2] : Fin 2 → ℤ) 0).add
      (MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 2] : Fin 2 → ℤ) 1)
  isUnit_coeff i j hij := by
    simp [edgeParameters, if_neg hij, edgeDatum, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
  symm i j := by
    by_cases h : i = j
    · simp [edgeParameters, h]
    · simp [edgeParameters, h, Ne.symm h, add_comm]

instance : Fact (KLR.IsParameterPolynomials edgeDatum edgeParameters) :=
  ⟨isParameterPolynomials_edgeParameters⟩

end KLRAlgebra.K0
