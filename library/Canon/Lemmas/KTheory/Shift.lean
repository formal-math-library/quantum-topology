import Canon.KTheory.Shift

/-!
# Lemmas on the action of Laurent polynomials on split Grothendieck groups

The values of the action on the classes of objects: `T ^ n • [X] = [X⟦n⟧]`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace KTheory

namespace SplitK0

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The monomial `T ^ n` acts by the homomorphism induced by the shift functor `⟦n⟧`. -/
theorem laurentAction_T (n : ℤ) :
    laurentAction C (LaurentPolynomial.T n) = map (shiftFunctor C n) := by
  change AddMonoidAlgebra.lift ℤ (AddMonoid.End (SplitK0 C)) ℤ (shiftHom C)
    (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- A Laurent polynomial acts on the split Grothendieck group through `laurentAction`. -/
theorem smul_def (p : LaurentPolynomial ℤ) (x : SplitK0 C) : p • x = laurentAction C p x :=
  rfl

/-- The monomial `T ^ n` sends the class of `X` to the class of `X⟦n⟧`. -/
theorem T_smul_of (n : ℤ) (X : C) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • of X = of (X⟦n⟧) := by
  rw [smul_def, laurentAction_T]
  exact map_of _ X

/-- An integer constant acts on the split Grothendieck group as the integer multiple. -/
theorem C_smul (k : ℤ) (x : SplitK0 C) :
    (LaurentPolynomial.C k : LaurentPolynomial ℤ) • x = k • x := by
  rw [smul_def]
  have h : laurentAction C (LaurentPolynomial.C k) = (k : AddMonoid.End (SplitK0 C)) := by
    change AddMonoidAlgebra.lift ℤ (AddMonoid.End (SplitK0 C)) ℤ (shiftHom C)
      (AddMonoidAlgebra.single 0 k) = _
    rw [AddMonoidAlgebra.lift_single]
    simp
  rw [h]
  simp

end SplitK0

end KTheory
