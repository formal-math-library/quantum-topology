import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.ExactFunctors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedOver
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.RegularTwist

/-!
# Twists of direct images

The twists by units commute with the restrictions to closed substacks and with direct images. So the
direct images of the twists of the constant sheaf on a closed substack are twists of each other.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_closedPart_unitTwist_iso`: closed substacks.
* `FurtherNotions.WebsterWilliamson.nonempty_directImage_unitTwist_iso`: direct images.
* `FurtherNotions.WebsterWilliamson.ClosedOver.nonempty_homology_image_iso`: the direct images of the
  twists of the constant sheaf.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- The twists by units commute with the restrictions to a closed substack. -/
theorem nonempty_closedPart_unitTwist_iso {R : Type} [CommRing R] (u : Rˣ) (U : OpenPart S)
    (b : Bool) : Nonempty (closedPart F R U b ⋙ (unitTwist S F u).mapDerivedPlus ≅
      (unitTwist S F u).mapDerivedPlus ⋙ closedPart F R U b) := by
  have : (unitTwist S F u).IsEquivalence := (unitTwistEquivalence S F u).isEquivalence_functor
  have : (unitTwist S F u⁻¹).IsEquivalence := (unitTwistEquivalence S F u).isEquivalence_inverse
  have h (v : Rˣ) (K : WeilSheaf S F R) (hK : IsZero ((restriction F R U).obj K)) :
      IsZero ((restriction F R U).obj ((unitTwist S F v).obj K)) :=
    (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
      (isZero_restriction_iff_subsingleton _).1 hK p hp
  exact nonempty_closedPart_mapDerivedPlus_iso (G := unitTwist S F u) (G' := unitTwist S F u⁻¹)
    (unitTwistEquivalence S F u).toAdjunction (unitTwistEquivalence S F u).symm.toAdjunction
      (h u) (h u⁻¹) b

/-- The twists by units commute with direct images. -/
theorem nonempty_directImage_unitTwist_iso {R : Type} [CommRing R] (u : Rˣ) {φ : Map T S}
    (hφ : φ.IsSmooth) :
    Nonempty ((inverseImage (F := F) hφ R).rightAdjoint.rightDerivedFunctorPlus ⋙
        (unitTwist S F u).mapDerivedPlus ≅
      (unitTwist T F u).mapDerivedPlus ⋙
        (inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus) := by
  have (S : QuotientStack k) : (unitTwist S F u).IsEquivalence :=
    (unitTwistEquivalence S F u).isEquivalence_functor
  exact nonempty_directImage_mapDerivedPlus_iso (G' := unitTwist T F u⁻¹) (H' := unitTwist S F u⁻¹)
    hφ (unitTwistEquivalence T F u).symm.toAdjunction (unitTwistEquivalence S F u).symm.toAdjunction
      (NatIso.ofComponents fun K ↦ Iso.refl _)

/-- The direct images of the twists of the constant sheaf are twists of each other. -/
theorem ClosedOver.nonempty_homology_image_iso {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (P : ClosedOver S) {b n b' i j : ℤ} (h : b + n = b') (hij : 2 * n + j = i) :
    Nonempty ((Plus.homologyFunctor _ j).obj (P.image F ℓ b') ≅
      (unitTwist S F (twistUnit k ℓ n)).obj ((Plus.homologyFunctor _ i).obj (P.image F ℓ b))) := by
  subst h hij
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] P.closed false
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] P.support true
  let _ := (inverseImage (F := F) P.isSmooth ℤ_[ℓ]).rightAdjoint.rightDerivedPlusCommShift
  let u := twistUnit k ℓ n
  let G := (closedPart F ℤ_[ℓ] P.closed false ⋙ closedPart F ℤ_[ℓ] P.support true) ⋙
    (inverseImage (F := F) P.isSmooth ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus
  obtain ⟨e₁⟩ := nonempty_closedPart_unitTwist_iso (F := F) u P.closed false
  obtain ⟨e₂⟩ := nonempty_closedPart_unitTwist_iso (F := F) u P.support true
  obtain ⟨e₃⟩ := nonempty_directImage_unitTwist_iso (F := F) u P.isSmooth
  let X := constantTwist F ℓ P.source b
  let i (b : ℤ) : (unitTwist P.source F u).obj (constantSheaf F ℓ ∅ b) ≅
      constantSheaf F ℓ ∅ (b + n) := _root_.WebsterWilliamson.constantTwist F ∅ rfl
  let e₄ : constantTwist F ℓ P.source (b + n) ≅
      ((unitTwist P.source F u).mapDerivedPlus.obj X)⟦2 * n⟧ :=
    (shiftFunctorAdd' _ (2 * b) (2 * n) (2 * (b + n)) (by ring)).app _ ≪≫
      (shiftFunctor _ (2 * n)).mapIso (twistIso i b).symm
  let e₅ : G.obj ((unitTwist P.source F u).mapDerivedPlus.obj X) ≅
      (unitTwist S F u).mapDerivedPlus.obj (G.obj X) :=
    (inverseImage P.isSmooth ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.mapIso
      ((closedPart F ℤ_[ℓ] P.support true).mapIso (e₁.symm.app X) ≪≫ e₂.symm.app _) ≪≫
        e₃.symm.app _
  exact ⟨(Plus.homologyFunctor _ j).mapIso (G.mapIso e₄ ≪≫ (G.commShiftIso (2 * n)).app _ ≪≫
      (shiftFunctor _ (2 * n)).mapIso e₅) ≪≫ (homologyShiftIso _ (2 * n) j).app _ ≪≫
        ((unitTwist S F u).mapDerivedPlusHomologyIso (2 * n + j)).app _⟩

end FurtherNotions.WebsterWilliamson
