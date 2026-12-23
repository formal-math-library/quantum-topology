import Canon.Cluster.QuantumSeed
import Canon.Lemmas.Cluster.LaurentFrame

/-!
# A quantum seed over the rational numbers

The quantum seed of type `A₁` with one frozen index, at `v = 2`, in the skew field of fractions of
its quantum torus.
-/

noncomputable section

namespace Published3.RationalSeed

open Cluster Matrix Skein
open Cluster.LaurentFrame (two J J_skew)

/-- The quantum seed with the indices `0` and `1`, of which `0` is exchangeable, with the column
`(0, 1)` as exchange matrix, over the rational numbers at `v = 2`. -/
def seed : QuantumSeed two (QuantumTorus.FractionField ℚ two (TorusModel.form J))
    ({0} : Finset (Fin 2)) where
  B := Matrix.of fun i _ => ![0, 1] i
  Λ := J
  M := TorusModel.monomial two J
  principal_skew := by decide
  Λ_skew := J_skew
  compatible := ⟨fun _ => 1, fun _ => Int.one_pos, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]⟩
  M_mul := TorusModel.monomial_mul two J
  M_linearIndependent := TorusModel.linearIndependent_monomial two J
  M_fractions := TorusModel.exists_fraction two J

end Published3.RationalSeed

end
