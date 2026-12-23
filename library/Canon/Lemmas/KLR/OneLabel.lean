import Canon.KLR.ParameterPolynomials

/-!
# Parameter polynomials for one label

Everything here is a helper; no notion of the library is defined in this file.

With one label there is no pair of different labels, so the zero matrix is a choice of
parameter polynomials for every Cartan datum on the label and over every ring.  The Cartan
datum of `sl₂` with this choice is the smallest example of the data from which the diagram
algebras of Khovanov–Lauda–Rouquier and Webster are built.
-/

namespace KLR

/-- With at most one label, the zero matrix is a choice of parameter polynomials. -/
theorem isParameterPolynomials_zero {I : Type*} [Subsingleton I] (C : QuantumGroup.CartanDatum I)
    (k : Type*) [CommRing k] :
    IsParameterPolynomials C (fun _ _ => (0 : MvPolynomial (Fin 2) k)) where
  diag _ := rfl
  isWeightedHomogeneous i j h := absurd (Subsingleton.elim i j) h
  isUnit_coeff i j h := absurd (Subsingleton.elim i j) h
  symm _ _ := (map_zero _).symm

/-- The Cartan datum of `sl₂`: one label, Cartan matrix `(2)` and symmetrizer `1`. -/
def slTwoDatum : QuantumGroup.CartanDatum Unit where
  cartan _ _ := 2
  d _ := 1
  cartan_diag _ := rfl
  cartan_nonpos i j h := absurd (Subsingleton.elim i j) h
  d_pos _ := Nat.one_pos
  symm _ _ := rfl

/-- The parameter polynomials of `sl₂` over `k`: the zero matrix. -/
noncomputable def slTwoParameters (k : Type*) [CommRing k] :
    {Q : Unit → Unit → MvPolynomial (Fin 2) k // IsParameterPolynomials slTwoDatum Q} :=
  ⟨fun _ _ => 0, isParameterPolynomials_zero slTwoDatum k⟩

end KLR
