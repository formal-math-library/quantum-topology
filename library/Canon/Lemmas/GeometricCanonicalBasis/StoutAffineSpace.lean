import Canon.Lemmas.GeometricCanonicalBasis.CoordinateSubspace
import Canon.Lemmas.GeometricCanonicalBasis.Line.StoutLine
import Canon.Lemmas.GeometricCanonicalBasis.LocallyNoetherian
import Canon.Lemmas.GeometricCanonicalBasis.PointStout
import Canon.Lemmas.GeometricCanonicalBasis.StoutOpen

/-!
# Stout perverse sheaves on affine spaces

The inverse image of a stout perverse sheaf on an affine space, shifted by the dimension of this
space, is stout. This follows from the case of a line.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Scheme.{u}} [CompactSpace S] {k : Type u} [Field k]
  [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) (f : S ⟶ Spec (.of k)) [LocallyOfFiniteType f]

include hℓ f

/-- The inverse image of a stout perverse sheaf on an affine space, shifted by the dimension of the
affine space, is stout. -/
theorem AdicComplex.IsStout.pullback_affineSpace {P : AdicComplex ℓ S} (hP : P.IsStout)
    (J : Type u) [Finite J] :
    (((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj P)⟦(Nat.card J : ℤ)⟧).IsStout := by
  have e {X Y : Scheme.{u}} (g : Y ⟶ X) (q : X ⟶ S) (n : ℤ) : (AdicComplex.pullback ℓ g).obj
      (((AdicComplex.pullback ℓ q).obj P)⟦n⟧) ≅ ((AdicComplex.pullback ℓ (g ≫ q)).obj P)⟦n⟧ :=
    ((AdicComplex.pullback ℓ g).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso ((AdicComplex.pullbackComp ℓ g q).app P)
  have hi {X Y : Scheme.{u}} (g : Y ⟶ X) [IsIso g] (q : X ⟶ S) [LocallyOfFiniteType q]
      [QuasiCompact q] {n : ℤ} (h : (((AdicComplex.pullback ℓ q).obj P)⟦n⟧).IsStout) :
      (((AdicComplex.pullback ℓ (g ≫ q)).obj P)⟦n⟧).IsStout := by
    have := QuasiCompact.compactSpace_of_compactSpace q
    have := noetherianSpace_of_locallyOfFiniteType (q ≫ f)
    exact isStout_of_iso (e g q n) (h.pullback_of_isIso (q ≫ f) g)
  refine Finite.induction_empty_option (P := fun J => ∀ [Finite J],
    (((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj P)⟦(Nat.card J : ℤ)⟧).IsStout) ?_ ?_ ?_ J
  · intro J B σ h _
    have := Finite.of_equiv _ σ.symm
    have := isIso_coordinateInclusion S σ.symm.bijective
    rw [← coordinateInclusion_over S σ.symm, ← Nat.card_congr σ]
    exact hi _ _ h
  · intro _
    rw [Nat.card_of_isEmpty, Nat.cast_zero, ← Category.comp_id (𝔸(PEmpty.{u + 1}; S) ↘ S)]
    exact hi _ _ (isStout_of_iso ((AdicComplex.pullbackId ℓ).symm.app P ≪≫
      (shiftFunctorZero _ ℤ).symm.app _) hP)
  · intro B _ h _
    rw [← AffineSpace.reindex_over some S, ← optionIso_hom_over_assoc]
    refine hi _ _ (isStout_of_iso ?_ (isStout_pullback_line hℓ (𝔸(B; S) ↘ S ≫ f) h))
    exact (shiftFunctor _ (1 : ℤ)).mapIso (e _ _ _) ≪≫
      ((shiftFunctorAdd' _ (Nat.card B : ℤ) 1 _ (by rw [Finite.card_option]; simp)).app _).symm

end ComparisonTheorems.GeometricCanonicalBasis
