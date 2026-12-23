import Canon.KLR.ParameterPolynomials
import Canon.Lemmas.KLR.RankSingle
import Canon.QuantumGroup.CartanDatum

/-!
# A Cartan datum with one vertex and symmetrizer two

The datum of one vertex `i` with `i · i = 4`, on which the form differs from the Cartan matrix.
Its only matrix `Q` is the zero matrix.
-/

namespace KLRAlgebra.K0

/-- The Cartan datum of one vertex `i` with `i · i = 4`. -/
def oneVertexDatum : QuantumGroup.CartanDatum Unit where
  cartan := Matrix.of fun _ _ => 2
  d _ := 2
  cartan_diag _ := rfl
  cartan_nonpos _ _ h := absurd rfl h
  d_pos _ := Nat.two_pos
  symm _ _ := rfl

instance : Fact (IsHomogeneous oneVertexDatum.pairing
    (0 : Unit → Unit → MvPolynomial (Fin 2) ℚ)) :=
  ⟨fun _ _ h => absurd rfl h⟩

/-- With one vertex the zero matrix is the only choice of parameter polynomials. -/
instance : Fact (KLR.IsParameterPolynomials oneVertexDatum
    (0 : Unit → Unit → MvPolynomial (Fin 2) ℚ)) :=
  ⟨{ diag := fun _ => rfl
     isWeightedHomogeneous := fun _ _ h => absurd rfl h
     isUnit_coeff := fun _ _ h => absurd rfl h
     symm := fun _ _ => (map_zero _).symm }⟩

/-- The class `[R(i)]` of the vertex in `K₀(R)`. -/
noncomputable abbrev oneVertexClass :
    DirectSum (Multiset Unit) fun μ =>
      K₀ oneVertexDatum.pairing (0 : Unit → Unit → MvPolynomial (Fin 2) ℚ) μ :=
  singleClass oneVertexDatum.pairing (Q := 0) ()

end KLRAlgebra.K0
