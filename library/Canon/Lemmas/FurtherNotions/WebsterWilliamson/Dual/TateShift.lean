import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DoubleShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.RegularTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.UnitShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Translation

/-!
# Tate twists with a shift by two

The Chern classes are maps from complexes of sheaves to their Tate twists with a shift by two. These
commute with the inverse images for smooth maps of quotient stacks.

## Main definitions

* `WebsterWilliamson.tateShift F S ℓ`: the Tate twist with a shift by two.
* `WebsterWilliamson.tateShiftPullIso F ℓ hφ`: its inverse image for a smooth map.
* `WebsterWilliamson.tateShiftConstantIso F S ℓ h`: its value for a constant sheaf.

## Main results

* `WebsterWilliamson.tateShiftPullIso_comp`: the inverse images for a composite.
* `WebsterWilliamson.tateShiftPullIso_translation`: the inverse images for two related maps.
-/

open CategoryTheory DerivedCategory Limits
open StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (S : QuotientStack k) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The Tate twist with a shift by two. -/
abbrev tateShift : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
    Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
  doubleShift (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (unitTwist S F (twistUnit k ℓ 1))

/-- The Tate twist of a constant sheaf. -/
def tateShiftConstantIso {b b' : ℤ} (h : b + 1 = b') :
    (tateShift F S ℓ).obj (FurtherNotions.WebsterWilliamson.constantTwist F ℓ S b) ≅
      FurtherNotions.WebsterWilliamson.constantTwist F ℓ S b' :=
  (shiftFunctor _ (2 : ℤ)).mapIso (shiftIso _ (2 * b) (constantTwist F ∅ h)) ≪≫
    (shiftFunctorAdd' _ (2 * b) 2 (2 * b') (by lia)).symm.app _

variable {S} {T U : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth)

/-- The inverse image of a twist. -/
def unitTwistPullIso (u : ℤ_[ℓ]ˣ) : unitTwist S F u ⋙ inverseImage hφ ℤ_[ℓ] ≅
    inverseImage hφ ℤ_[ℓ] ⋙ unitTwist T F u :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

/-- The inverse image of a Tate twist with a shift by two. -/
def tateShiftPullIso : tateShift F S ℓ ⋙ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus ≅
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus ⋙ tateShift F T ℓ :=
  doubleShiftIso (unitTwistPullIso F ℓ hφ _)

variable {F} (N : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])))

section

variable {θ : Map U T} (hθ : θ.IsSmooth) {π : Map U S} (hπ : π.IsSmooth) (h : φ.comp θ = π)

theorem isPasting_tateShiftPullIso :
    IsPasting (tateShiftPullIso F ℓ hφ) (tateShiftPullIso F ℓ hθ) (tateShiftPullIso F ℓ hπ)
      (derivedPlusCompIso (compositeIso F ℓ hφ hθ hπ h)) :=
  IsPasting.doubleShiftIso fun _ ↦ by
    subst h
    exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl))

/-- The inverse images of a Tate twist for a composite of two maps. -/
theorem tateShiftPullIso_comp :
    (inverseImage hθ ℤ_[ℓ]).mapDerivedPlus.map ((tateShiftPullIso F ℓ hφ).hom.app N) ≫
        (tateShiftPullIso F ℓ hθ).hom.app _ ≫ (tateShift F U ℓ).map
          ((derivedPlusCompIso (compositeIso F ℓ hφ hθ hπ h)).hom.app N) =
      (derivedPlusCompIso (compositeIso F ℓ hφ hθ hπ h)).hom.app ((tateShift F S ℓ).obj N) ≫
        (tateShiftPullIso F ℓ hπ).hom.app N :=
  isPasting_tateShiftPullIso ℓ @hφ @hθ @hπ h N

end

section

variable {φ' : Map T S} (hφ' : φ'.IsSmooth) (t : Map.Translation φ φ')

theorem respects_tateShiftPullIso :
    Respects (NatIso.mapDerivedPlus (t.inverseImageIso F hφ hφ' ℤ_[ℓ])).hom
      (tateShiftPullIso F ℓ hφ') (tateShiftPullIso F ℓ hφ) :=
  Respects.doubleShiftIso fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
    (Category.comp_id _).trans (((congrArg (· • _) (zpow_zero _)).trans (one_smul _ _)).trans
      (Category.id_comp _).symm)))

/-- The inverse images of a Tate twist for two related maps. -/
theorem tateShiftPullIso_translation :
    (NatIso.mapDerivedPlus (t.inverseImageIso F hφ hφ' ℤ_[ℓ])).hom.app ((tateShift F S ℓ).obj N) ≫
        (tateShiftPullIso F ℓ hφ).hom.app N =
      (tateShiftPullIso F ℓ hφ').hom.app N ≫ (tateShift F T ℓ).map
        ((NatIso.mapDerivedPlus (t.inverseImageIso F hφ hφ' ℤ_[ℓ])).hom.app N) :=
  respects_tateShiftPullIso ℓ @hφ @hφ' t N

end

end WebsterWilliamson
