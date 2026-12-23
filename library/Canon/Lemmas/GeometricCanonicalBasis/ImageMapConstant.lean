import Canon.Lemmas.GeometricCanonicalBasis.ConstantEnd
import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.ImageMapSmooth
import Canon.Lemmas.GeometricCanonicalBasis.IrreducibleConstant

/-!
# Complexes with constant inverse image on the exact sequences

The morphism `imageMap` from the exact sequences `0 → W → V → T → 0` of representations to the
representations on `V` with a stable subspace has sections over the members of an open cover. So a
complex on the second variety is the constant sheaf if its inverse image is.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] [Infinite k]
  {t w : I → ℕ} {ℓ : ℕ} [Fact ℓ.Prime]

/-- A complex on the variety of the representations with a stable subspace is the constant sheaf if
its inverse image on the exact sequences is. -/
theorem nonempty_iso_constant_of_pullback_imageMap
    {M : AdicComplex ℓ (flagScheme out inn k (t + w) ![t, w])}
    (e : (AdicComplex.pullback ℓ (imageMap out inn k t w)).obj M ≅ .constant ℓ _) :
    Nonempty (M ≅ .constant ℓ _) := by
  have := irreducibleSpace_flagScheme out inn k (d := t + w) (ν := ![t, w])
    fun i => Fin.sum_univ_two _
  obtain ⟨s, hs, cover⟩ := exists_section_imageMap out inn k t w
  have key σ : (AdicComplex.pullback ℓ (s σ ≫ imageMap out inn k t w)).obj M ≅ .constant ℓ _ :=
    (AdicComplex.pullbackComp ℓ _ _).symm.app M ≪≫ (AdicComplex.pullback ℓ (s σ)).mapIso e ≪≫
      AdicComplex.pullbackConstantIso ℓ (s σ)
  obtain ⟨m, ⟨i⟩⟩ := AdicComplex.exists_iso_constant_of_forall_exists (K := M) fun x => by
    obtain ⟨σ, hσ⟩ := cover x
    exact ⟨_, s σ ≫ imageMap out inn k t w, 0, (hs σ).1, hσ,
      ⟨key σ ≪≫ ((shiftFunctorZero _ ℤ).app _).symm⟩⟩
  obtain ⟨σ, x, -⟩ := cover (Classical.arbitrary _)
  have : Nonempty 𝔸(ChartIndex out inn ![t, w]; Spec (.of k)) := ⟨x⟩
  obtain rfl := eq_zero_of_constant_iso_shift ((key σ).symm ≪≫
    (AdicComplex.pullback ℓ _).mapIso i ≪≫ ((AdicComplex.pullback ℓ _).commShiftIso m).app _ ≪≫
      (shiftFunctor _ m).mapIso (AdicComplex.pullbackConstantIso ℓ _))
  exact ⟨i ≪≫ (shiftFunctorZero _ ℤ).app _⟩

end ComparisonTheorems.GeometricCanonicalBasis
