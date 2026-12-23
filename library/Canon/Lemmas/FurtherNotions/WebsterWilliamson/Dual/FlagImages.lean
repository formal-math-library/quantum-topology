import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FramedLines
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothImages

/-!
# The inverse images of direct images from the flags of a web

Let all strands of a web be decomposed into lines. The inverse image of a direct image from the
quotient stack of the decompositions is the direct image from the stack of the pairs of two
decompositions.

## Main definitions

* `FurtherNotions.WebsterWilliamson.framedPullbackIso`: the inverse images to the pairs.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_flagImageIso`
-/

open CategoryTheory Functor WebsterWilliamson QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} (W : Web N) {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The two inverse images from the web to the pairs of decompositions are the same. -/
def framedPullbackIso (hφ : (W.fromFlags.map k).IsSmooth) :
    (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus ⋙
        (inverseImage (W.isSmooth_firstLines k) ℤ_[ℓ]).mapDerivedPlus ≅
      (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus ⋙
        (inverseImage W.isSmooth_secondLines ℤ_[ℓ]).mapDerivedPlus :=
  derivedPlusCompIso (squareCompositeIso ℓ hφ (W.isSmooth_firstLines k) W.isSmooth_secondLines hφ
      (W.linesTranslation k)) ≪≫
    (derivedPlusCompIso (compositeIso F ℓ hφ W.isSmooth_secondLines _ rfl)).symm

theorem isIso_mateEquiv_framedPullbackIso [Finite W.Edge] (hφ : (W.fromFlags.map k).IsSmooth) :
    IsIso (mateEquiv (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ ℤ_[ℓ])).derivedPlus
      (Adjunction.ofIsLeftAdjoint (inverseImage (W.isSmooth_firstLines k) ℤ_[ℓ])).derivedPlus
        (.mk _ _ _ _ (framedPullbackIso W F ℓ hφ).hom)).natTrans := by
  have := Web.isIso_mateEquiv_decompositionSquare (F := F) (.id (W.stack k)) hφ
  exact isIso_mateEquiv_derivedPlus_of_isLocalEquivalence ℓ hφ (W.isSmooth_firstLines k)
    W.isSmooth_secondLines hφ (W.linesTranslation k) (W.isSmooth_decompositionsMap _ hφ)
    (W.isLocalEquivalence_toDecompositions k) (W.isLocalEquivalence_framedToDecompositions k) rfl
    rfl (W.frameTranslation k) (W.decompositionsTranslation _ _)
    (Web.decompositionAdjunction F (.id (W.stack k)))
    (Web.decompositionAdjunction F ((Map.id (W.stack k)).comp (W.fromFlags.map k)))
    fun _ ↦ (congrArg (_ * ·) (one_mul _)).trans (inv_mul_cancel _)

/-- The inverse image of a direct image from the decompositions into lines is the direct image from
the pairs of two decompositions. -/
theorem exists_flagImageIso [Finite W.Edge] (hφ : (W.fromFlags.map k).IsSmooth) :
    ∃ β : (inverseImage (F := F) hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus ⋙
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus ≅
      (inverseImage W.isSmooth_secondLines ℤ_[ℓ]).mapDerivedPlus ⋙
        (inverseImage (W.isSmooth_firstLines k) ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus,
      ∀ K, (inverseImage (W.isSmooth_firstLines k) ℤ_[ℓ]).mapDerivedPlus.map (β.hom.app K) ≫
          (Adjunction.ofIsLeftAdjoint (inverseImage (W.isSmooth_firstLines k)
            ℤ_[ℓ])).derivedPlus.counit.app _ =
        (framedPullbackIso W F ℓ hφ).hom.app _ ≫
          (inverseImage W.isSmooth_secondLines ℤ_[ℓ]).mapDerivedPlus.map
            ((Adjunction.ofIsLeftAdjoint (inverseImage hφ ℤ_[ℓ])).derivedPlus.counit.app K) := by
  have := isIso_mateEquiv_framedPullbackIso W F ℓ hφ
  exact ⟨asIso (mateEquiv _ _ (.mk _ _ _ _ (framedPullbackIso W F ℓ hφ).hom)).natTrans,
    mateEquiv_counit _ _ _⟩

end FurtherNotions.WebsterWilliamson
