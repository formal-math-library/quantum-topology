import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.TensorProduct
import Canon.FurtherNotions.GeometricCanonicalBasis.Induction

/-!
# Induced complexes

Lusztig's induction is invariant under isomorphisms and compatible with shifts and direct sums.
-/

universe u

open CategoryTheory Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard
  preservesBinaryBiproducts_of_preservesBiproducts

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  {t w : I → ℕ} {ℓ : ℕ} [Fact ℓ.Prime] {A A' : AdicComplex ℓ (repSpace out inn k t)}
  {B B' : AdicComplex ℓ (repSpace out inn k w)} {C C' : AdicComplex ℓ (repSpace out inn k (t + w))}

namespace AdicComplex.IsInduced

/-- Lusztig's induction is invariant under isomorphisms. -/
theorem of_iso (h : IsInduced A B C) (e : A ≅ A') (f : B ≅ B') (g : C ≅ C') :
    IsInduced A' B' C' := by
  obtain ⟨M, hM, hT, ⟨i⟩⟩ := h
  exact ⟨M, hM, hT.of_iso ((AdicComplex.pullback ℓ _).mapIso e)
    ((AdicComplex.pullback ℓ _).mapIso f) (.refl _), ⟨g.symm ≪≫ i⟩⟩

/-- Lusztig's induction commutes with shifts of the first complex. -/
theorem shift_left (h : IsInduced A B C) (n : ℤ) : IsInduced (A⟦n⟧) B (C⟦n⟧) := by
  obtain ⟨M, hM, hT, ⟨i⟩⟩ := h
  refine ⟨M⟦n⟧, ObjectProperty.le_shift _ n _ hM, (hT.shift n).of_iso
    (((AdicComplex.pullback ℓ _).commShiftIso n).app A).symm (.refl _)
    (((AdicComplex.pullback ℓ _).commShiftIso n).app M).symm,
    ⟨(shiftFunctor _ n).mapIso i ≪≫ (shiftComm _ _ _).symm ≪≫ (shiftFunctor _ _).mapIso
      (((AdicComplex.pushforward ℓ _).commShiftIso n).app M).symm⟩⟩

/-- Lusztig's induction commutes with shifts of the second complex. -/
theorem shift_right (h : IsInduced A B C) (n : ℤ) : IsInduced A (B⟦n⟧) (C⟦n⟧) := by
  obtain ⟨M, hM, hT, ⟨i⟩⟩ := h
  refine ⟨M⟦n⟧, ObjectProperty.le_shift _ n _ hM, (hT.symm.shift n).symm.of_iso (.refl _)
    (((AdicComplex.pullback ℓ _).commShiftIso n).app B).symm
    (((AdicComplex.pullback ℓ _).commShiftIso n).app M).symm,
    ⟨(shiftFunctor _ n).mapIso i ≪≫ (shiftComm _ _ _).symm ≪≫ (shiftFunctor _ _).mapIso
      (((AdicComplex.pushforward ℓ _).commShiftIso n).app M).symm⟩⟩

/-- Lusztig's induction commutes with direct sums of the first complexes. -/
theorem biprod_left (h : IsInduced A B C) (h' : IsInduced A' B C') :
    IsInduced (A ⊞ A') B (C ⊞ C') := by
  obtain ⟨M, hM, hT, ⟨i⟩⟩ := h
  obtain ⟨M', hM', hT', ⟨i'⟩⟩ := h'
  exact ⟨M ⊞ M', shiftSums_biprod _ hM hM', (hT.biprod hT').of_iso
    ((AdicComplex.pullback ℓ _).mapBiprod A A').symm (.refl _)
    ((AdicComplex.pullback ℓ _).mapBiprod M M').symm,
    ⟨biprod.mapIso i i' ≪≫ ((shiftFunctor _ _).mapBiprod _ _).symm ≪≫
      (shiftFunctor _ _).mapIso ((AdicComplex.pushforward ℓ _).mapBiprod M M').symm⟩⟩

end AdicComplex.IsInduced

end ComparisonTheorems.GeometricCanonicalBasis
