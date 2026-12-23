/-
The polynomials of an orientation of a graph as parameter polynomials of the Cartan datum.
-/
import Canon.KLR.OrientedDatum
import Canon.KLR.ParameterPolynomials

/-!
# The matrix of an orientation is a choice of parameter polynomials

* `KLRAlgebra.orientedDatum_swap`: `Q j i (u, v) = Q i j (v, u)` for the matrix of a quiver.
* `KLRAlgebra.isParameterPolynomials_orientedDatum`: for an orientation of a simple graph the
  matrix is a choice of parameter polynomials of the Cartan datum of the graph.
-/

universe u v w

namespace KLRAlgebra

open MvPolynomial

variable {I : Type u} {k : Type v} [CommRing k]

/-- Exchanging the variables of `Q i j` gives `Q j i`. -/
theorem orientedDatum_swap (Γ : Quiver.{w} I) (i j : I) :
    orientedDatum (k := k) Γ j i = rename (Equiv.swap 0 1) (orientedDatum (k := k) Γ i j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [orientedDatum]
  · simp only [orientedDatum, if_neg hij, if_neg (Ne.symm hij), map_mul, map_pow, map_neg,
      map_one, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← neg_sub (X 0) (X 1 : MvPolynomial (Fin 2) k),
      neg_pow (X 0 - X 1 : MvPolynomial (Fin 2) k), ← mul_assoc, ← pow_add,
      Nat.add_comm (Nat.card (Γ.Hom j i))]
    congr 1
    rw [← Nat.add_assoc, pow_add _ (_ + _), ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The matrix of an orientation of a simple graph is a choice of parameter polynomials of the
Cartan datum of the graph. -/
theorem isParameterPolynomials_orientedDatum (D : Digraph I)
    [hD : Fact (D.toSimpleGraphStrict = ⊥)] :
    KLR.IsParameterPolynomials (graphCartanDatum D.toSimpleGraphInclusive)
      (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) where
  diag i := by simp [orientedDatum]
  isWeightedHomogeneous i j hij := by
    have h := (instFactOrientedDatumWeighted (k := k) D).out i j hij
    simpa [QuantumGroup.CartanDatum.pairing, (graphCartanDatum _).cartan_diag,
      graphCartanDatum, graphForm] using h
  isUnit_coeff i j hij := by
    rw [coeff_single_orientedDatum_oriented D hD.out hij]
    exact isUnit_one.neg.pow _
  symm i j := orientedDatum_swap _ i j

end KLRAlgebra
