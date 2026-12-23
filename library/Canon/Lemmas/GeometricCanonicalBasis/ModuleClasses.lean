import Canon.Lemmas.KTheory.Shift
import Canon.FurtherNotions.GeometricCanonicalBasis.GrothendieckGroup

/-!
# Classes in the Grothendieck group of Lusztig's sheaves

The class of a complex in the module `K` depends only on its isomorphism class, it is additive, and
the powers of the variable act on it by shifts.
-/

universe u

open CategoryTheory CategoryTheory.Limits KTheory LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis.LusztigModule

attribute [local instance] HasDerivedCategory.standard hasBinaryBiproducts_of_finite_biproducts

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime] {d : I → ℕ} {A B C : AdicComplex ℓ (repSpace out inn k d)}
  (hA : lusztigCategory out inn k ℓ d A) (hB : lusztigCategory out inn k ℓ d B)

/-- Isomorphic complexes have the same class. -/
theorem of_eq_of_iso (e : A ≅ B) : of A hA = of B hB := by
  classical
  exact congrArg (DirectSum.of (fun d => SplitK0 (lusztigCategory out inn k ℓ d).FullSubcategory) d)
    (SplitK0.of_iso ((lusztigCategory out inn k ℓ d).isoMk (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) e))

/-- The class of a direct sum is the sum of the classes. -/
theorem of_eq_add_of_iso (hC : lusztigCategory out inn k ℓ d C) (e : C ≅ A ⊞ B) :
    of C hC = of A hA + of B hB := by
  classical
  let ι := (lusztigCategory out inn k ℓ d).ι
  have := preservesBinaryBiproducts_of_preservesBiproducts ι
  refine (congrArg (DirectSum.of (fun d => SplitK0 (lusztigCategory out inn k ℓ d).FullSubcategory)
    d) (SplitK0.of_eq_add_of_iso ((lusztigCategory out inn k ℓ d).isoMk (X := ⟨C, hC⟩)
      (e ≪≫ (ι.mapBiprod ⟨A, hA⟩ ⟨B, hB⟩).symm)))).trans (map_add _ _ _)

/-- The powers of the variable act by shifts. -/
theorem T_smul_of (n : ℤ) :
    (T n : ℤ[T;T⁻¹]) • of A hA = of (A⟦n⟧) ((lusztigCategory out inn k ℓ d).le_shift n _ hA) := by
  classical
  let P := lusztigCategory out inn k ℓ d
  let X : P.FullSubcategory := ⟨A, hA⟩
  let Y : P.FullSubcategory := ⟨A⟦n⟧, P.le_shift n _ hA⟩
  have h : (T n : ℤ[T;T⁻¹]) • SplitK0.of X = SplitK0.of Y :=
    (SplitK0.T_smul_of n X).trans (SplitK0.of_iso (P.isoMk ((P.ι.commShiftIso n).app X)))
  exact (DirectSum.of_smul ℤ[T;T⁻¹] (M := fun d =>
    SplitK0 (lusztigCategory out inn k ℓ d).FullSubcategory) d (T n) _).symm.trans
      (congrArg (DirectSum.of _ d) h)

end ComparisonTheorems.GeometricCanonicalBasis.LusztigModule
