import Canon.Lemmas.GeometricCanonicalBasis.ShiftSumsBasis
import Canon.FurtherNotions.GeometricCanonicalBasis.GrothendieckGroup

/-!
# Bases of the Grothendieck group of Lusztig's sheaves

The classes of representatives of Lusztig's simple perverse sheaves form a basis of the module `K`
over `ℤ[v, v⁻¹]`, if their endomorphism rings are local and none of them is isomorphic to a shift of
another one or to a proper shift of itself.
-/

universe w u

open CategoryTheory LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ}
  [Fact ℓ.Prime]

/-- The classes of representatives of Lusztig's simple perverse sheaves form a basis of the module
`K` over `ℤ[v, v⁻¹]`. -/
theorem exists_basis_lusztigModule {B : (I → ℕ) → Type w}
    (M : ∀ d, B d → AdicComplex ℓ (repSpace out inn k d))
    (hM : ∀ d b, lusztigSheaves out inn k ℓ d (M d b))
    (hrep : ∀ d X, lusztigSheaves out inn k ℓ d X → ∃ b, Nonempty (X ≅ M d b))
    (hend : ∀ d b, IsLocalRing (End (M d b)))
    (hinj : ∀ d b b' (s : ℤ), Nonempty (M d b ≅ (M d b')⟦s⟧) → b = b' ∧ s = 0) :
    ∃ β : Module.Basis (Σ d, B d) ℤ[T;T⁻¹] (LusztigModule out inn k ℓ), ∀ d b,
      β ⟨d, b⟩ = LusztigModule.of (M d b) (le_shiftSums _ _ (hM d b)) := by
  classical
  choose β hβ using fun d => exists_basis_shiftSums _ (M d) (hM d) (hrep d) (hend d) (hinj d)
  refine ⟨DFinsupp.basis β, fun d b => (dfinsuppBasis_apply β d b).trans ?_⟩
  rw [hβ]
  rfl

end ComparisonTheorems.GeometricCanonicalBasis
