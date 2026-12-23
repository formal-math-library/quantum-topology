import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedClassMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClassSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportLifts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ImageTwists
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SourceExt

/-!
# The duals of direct images

Let `φ : T ⟶ S` be a smooth map of quotient stacks, and `Z` a closed substack of `T`. By purity, a
twist of the constant sheaf on `Z` has the same sections with support in `Z` as the constant sheaf
of `T`. So, up to a kernel that a scalar kills, the cohomology of the dual of a complex on `S` with
a map from another twist to its inverse image is a part of that of the direct image of a twist.

## Main results

* `FurtherNotions.WebsterWilliamson.ClosedOver.embedsUpTo_image`
-/

open CategoryTheory DerivedCategory Functor Limits Opposite WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson.ClosedOver

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (P : ClosedOver S)
  (hP : P.HasFullSupport) {b b' n j : ℤ} {r : ℤ_[ℓ]} {K : Plus (WeilSheaf S F ℤ_[ℓ])}

include hP

/-- If purity holds for the closed part, then the direct image of a twist of its constant sheaf is
that of the sections with support there. -/
theorem nonempty_image_iso {t : (closedPart F ℤ_[ℓ] P.closed false).obj
      (constantTwist F ℓ P.source b) ⟶ constantTwist F ℓ P.source b'}
    (ht : IsIso ((closedPart F ℤ_[ℓ] P.closed true).map t)) :
    Nonempty (P.image F ℓ b ≅ (P.direct F ℓ).obj
      ((closedPart F ℤ_[ℓ] P.closed true).obj (constantTwist F ℓ P.source b'))) := by
  let X := (closedPart F ℤ_[ℓ] P.closed false).obj (constantTwist F ℓ P.source b)
  have h₁ : IsIso ((fromSupport F ℤ_[ℓ] P.support).app X) := isIso_fromSupport hP X
  have h₂ : IsIso ((fromSupport F ℤ_[ℓ] P.closed).app X) :=
    isIso_fromSupport_app ((isZero_extension_true_iff _).2 fun n ↦
      isZero_restriction_homology_closedPart _ n)
  exact ⟨(P.direct F ℓ).mapIso (@asIso _ _ _ _ _ h₁ ≪≫ (@asIso _ _ _ _ _ h₂).symm ≪≫
    @asIso _ _ _ _ _ ht)⟩

/-- **The dual of a complex** with a map from a twist of the constant sheaf on a closed substack to
its inverse image, if purity holds for the closed substack. -/
theorem embedsUpTo_image (hb : b + n = b')
    {t : (closedPart F ℤ_[ℓ] P.closed false).obj (constantTwist F ℓ P.source b) ⟶
      constantTwist F ℓ P.source 0} (ht : IsIso ((closedPart F ℤ_[ℓ] P.closed true).map t))
    (ν : (closedPart F ℤ_[ℓ] P.closed false).obj (constantTwist F ℓ P.source (-n)) ⟶
      (inverseImage P.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj K)
    (h : ∀ (X : Chart S F) (x : ((derivedRestriction _ ℤ_[ℓ]).obj X).obj K ⟶
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ ℤ_[ℓ]) 1 ∅))⟦j⟧),
      ((derivedFamily (pulledRestriction (etaleTopology P.source F) ℤ_[ℓ]
          (chartMap P.isSmooth))).obj X).map ν ≫
        ((derivedImageIso F ℤ_[ℓ] P.isSmooth).hom.app K).app X ≫
          (inverseImage P.isSmooth ℤ_[ℓ]).mapDerivedPlus.map x = 0 → r • x = 0) :
    EmbedsUpTo (r * ℓ)
      (((sheafMaps (etaleTopology S F) ℤ_[ℓ]).obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ ℤ_[ℓ]) 1 ∅))⟦j⟧)).obj (op K))
      ((Plus.homologyFunctor _ j).obj (P.image F ℓ b')) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] P.closed false
  obtain ⟨e₁⟩ := P.nonempty_homology_image_iso (F := F) (ℓ := ℓ) (j := j) hb rfl
  obtain ⟨e₂⟩ := P.nonempty_image_iso hP ht
  let e := ((closedPart F ℤ_[ℓ] P.closed false).commShiftIso (2 * (-n))).app
    ((Plus.singleFunctor _ 0).obj (constantSheaf (S := P.source) F ℓ ∅ (-n)))
  let e₃ : constantTwist F ℓ P.source 0 ≅ (Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ ℤ_[ℓ]) 1 ∅) :=
    (shiftFunctorZero' _ (2 * 0) (mul_zero 2)).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso
      (eqToIso (congrArg (locallyConstantSheaf F _ · ∅) (by simp)))
  refine (embedsUpTo_ext_directImage (r := r) (u := twistUnit k ℓ (-n)) P.isSmooth P.closed
    (show 2 * n + j + 2 * (-n) = j by ring) (e.inv ≫ ν) fun X x hx ↦ h X x ?_).of_iso
      (Iso.refl _) ?_
  · let E := (derivedFamily (pulledRestriction (etaleTopology P.source F) ℤ_[ℓ]
      (chartMap P.isSmooth))).obj X
    refine (cancel_epi (E.mapIso e.symm).hom).1 (Eq.trans ?_ (hx.trans comp_zero.symm))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (E.map_comp e.inv ν).symm)
  · refine eqToIso ?_ ≪≫ (unitTwist S F (twistUnit k ℓ n)).mapIso ((Plus.homologyFunctor _ _).mapIso
      ((P.direct F ℓ).mapIso ((closedPart F ℤ_[ℓ] P.closed true).mapIso e₃.symm) ≪≫ e₂.symm)) ≪≫
        e₁.symm
    rw [← zpow_neg, neg_neg]
    rfl

end FurtherNotions.WebsterWilliamson.ClosedOver
