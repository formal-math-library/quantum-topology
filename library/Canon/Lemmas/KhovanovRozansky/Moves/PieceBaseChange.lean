import Canon.Lemmas.KhovanovRozansky.Moves.Perm
import Canon.Lemmas.MatrixFactorization.BaseChangeIso
import Canon.Lemmas.MatrixFactorization.BaseChangeTensor
import Canon.Lemmas.MatrixFactorization.Rename

/-!
# Base change of complexes of graded factorizations with their potentials

A homomorphism `ψ` of polynomial algebras that takes every variable to a polynomial of degree `2`
carries a complex of graded factorizations of `w` to a complex of graded factorizations of
`ψ w`, term by term.  Renaming the variables along a map `f`, injective or not, is the case
`ψ = MvPolynomial.rename f`.  Base change keeps the equivalence of complexes, and it commutes
with the tensor product of complexes, with its unit and with the tensor product of a list of
complexes.

* `KhovanovRozansky.complex.Piece.baseChange`: the base change of a complex with its potential.
* `KhovanovRozansky.complex.Piece.Equiv.baseChange`: base changes of equivalent complexes are
  equivalent.
* `KhovanovRozansky.complex.Piece.baseChange_tensor`, `baseChange_unit`, `baseChange_tensorList`:
  base change of tensor products.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι κ : Type} {n : ℕ}

namespace complex.Piece

variable (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)

/-- The base change of a complex of graded factorizations with its potential along a homomorphism
of polynomial algebras that takes every variable to a polynomial of degree `2`. -/
noncomputable def baseChange (P : Piece ι n) : Piece κ n :=
  ⟨ψ P.1, ((baseChangeFunctor ψ hψ n P.1).mapHomologicalComplex (ComplexShape.up ℤ)).obj P.2⟩

/-- Base changes of equivalent complexes are equivalent. -/
theorem Equiv.baseChange {P Q : Piece ι n} (h : P.Equiv Q) :
    (P.baseChange ψ hψ).Equiv (Q.baseChange ψ hψ) := by
  obtain ⟨w₁, X⟩ := P
  obtain ⟨w₂, Y⟩ := Q
  obtain ⟨hw, he⟩ := h
  dsimp only at hw
  subst hw
  exact ⟨rfl, ComplexEquiv.map (baseChangeFunctor ψ hψ n w₁)
    (fun _ _ h => GradedFactorization.Homotopic.baseChange ψ hψ h) he⟩

/-- The base change of a tensor product of complexes is the tensor product of the base
changes. -/
theorem baseChange_tensor (P Q : Piece ι n) :
    ((P.tensor Q).baseChange ψ hψ).Equiv ((P.baseChange ψ hψ).tensor (Q.baseChange ψ hψ)) := by
  obtain ⟨e⟩ := nonempty_iso_baseChange_tensorComplex ψ hψ P.2 Q.2
  exact ⟨map_add ψ P.1 Q.1, ComplexEquiv.of_iso e⟩

/-- A factorization placed in cohomological degree `0` that is isomorphic to the base change of
another one: the complexes with their potentials are equivalent. -/
theorem equiv_ofFactorization_baseChange {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}
    (h : w' = ψ w) (M : GradedFactorization ι n w) (N : GradedFactorization κ n w')
    (e : (ofEqFunctor h).obj N ≅ M.baseChange ψ hψ) :
    (ofFactorization N).Equiv ((ofFactorization M).baseChange ψ hψ) :=
  ⟨h, ComplexEquiv.of_iso
    ((HomologicalComplex.singleMapHomologicalComplex (ofEqFunctor h) (ComplexShape.up ℤ) 0).app N ≪≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso e ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex (baseChangeFunctor ψ hψ n w)
        (ComplexShape.up ℤ) 0).app M).symm)⟩

/-- The base change of the unit of the tensor product of complexes is the unit. -/
theorem baseChange_unit : ((unit ι n).baseChange ψ hψ).Equiv (unit κ n) :=
  (equiv_ofFactorization_baseChange ψ hψ (map_zero ψ).symm _ _
    (GradedFactorization.isoBaseChange ψ hψ (map_zero ψ).symm
      (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0)
      (GradedFactorization.zeroDifferential κ n Unit (fun _ => 0) fun _ => 0)
      (_root_.Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun (g g' : Unit) => by
        show Finsupp.basisSingleOne.repr
            ((0 : (Unit →₀ MvPolynomial κ ℚ) →ₗ[MvPolynomial κ ℚ] (Unit →₀ MvPolynomial κ ℚ))
              (Finsupp.basisSingleOne g)) g' =
          ψ (Finsupp.basisSingleOne.repr
            ((0 : (Unit →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Unit →₀ MvPolynomial ι ℚ))
              (Finsupp.basisSingleOne g)) g')
        simp))).symm

/-- The base change of the tensor product of a list of complexes is the tensor product of the
base changes. -/
theorem baseChange_tensorList : ∀ l : List (Piece ι n),
    ((tensorList l).baseChange ψ hψ).Equiv (tensorList (l.map (baseChange ψ hψ)))
  | [] => baseChange_unit ψ hψ
  | [_] => Equiv.refl _
  | P :: Q :: l =>
    (baseChange_tensor ψ hψ P (tensorList (Q :: l))).trans
      ((Equiv.refl _).tensor (baseChange_tensorList (Q :: l)))

end complex.Piece

end KhovanovRozansky
