/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PushAdjunction
import Canon.Lemmas.FurtherTheory.OblomkovSlice.Equivalence

/-!
# The restriction of maps to the slice

Maps of factorizations restrict to the slice, and a map is the pullback of its restriction.

## Main definitions

* `FurtherTheory.GSlice.restrictMap`: the restriction of a map.

## Main results

* `FurtherTheory.GSlice.slicePullback_map_restrictMap`
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory.GSlice

variable {n ℓ : ℕ} {F : (configurationSpace n (ℓ + 1)).Point → ℂ} {F₀ : (sliceSpace n ℓ).Point → ℂ}
  (hF : ∀ z, F₀ (toSlice z) = F z) {X Y : MixedFactorization (configurationSpace n (ℓ + 1)) F}

/-- The restriction of a map to the slice. -/
def restrictMap (f : X ⟶ Y) : restrictObj X hF ⟶ restrictObj Y hF where
  field := restrictField f.field
  homogeneous := isHomogeneous_restrictField f.homogeneous
  comm m hm := extendForm_injective (ρ := Y.rep) <|
    have hf := extendForm_act_restrict (X := X) (Y := Y) f.homogeneous
    (hf _).trans ((congrArg (actMap f) (extendForm_totalOp_restrict (X := X) hm)).trans
      ((f.comm _ (extendForm_mem_cochains X.rational hm)).trans
        ((congrArg Y.total (hf m)).symm.trans (extendForm_totalOp_restrict (X := Y)
          (BorelSpace.act_mem_cochains (isHomogeneous_restrictField f.homogeneous).regular
            hm)).symm)))

/-- A map is the pullback of its restriction to the slice. -/
theorem slicePullback_map_restrictMap (f : X ⟶ Y) :
    (slicePullback hF).map (restrictMap hF f) ≫ (slicePullbackRestrictIso hF Y).hom =
      (slicePullbackRestrictIso hF X).hom ≫ f := by
  refine hom_ext_of_const fun (w : X.carrier) => ?_
  have h₁ : actMap ((slicePullback hF).map (restrictMap hF f)) (Forms.single ∅ fun _ => w) =
      fun T z => f.field T (ofSlice (toSlice z)) w := funext fun T => funext fun z =>
      BorelSpace.act_single_const w T z
  have h₂ : actMap (slicePullbackRestrictIso hF X).hom (Forms.single ∅ fun _ => w) =
      Forms.single ∅ fun z => X.rep (frame z) w := by
    refine (BorelSpace.act_single_empty_of_even X.sign_sign (fun z v => X.sign_rep (frame z) v)
      _).trans (funext fun T => funext fun z => ?_)
    by_cases hT : T = ∅
    · subst hT
      rfl
    · exact (congrArg (X.rep (frame z)) (congrFun (Forms.single_apply_ne hT _) z)).trans
        ((map_zero _).trans (congrFun (Forms.single_apply_ne hT _) z).symm)
  rw [actMap_comp, actMap_comp, h₁, h₂]
  refine (BorelSpace.act_single_empty_of_even Y.sign_sign (fun z v => Y.sign_rep (frame z) v)
    _).trans ?_
  rw [actMap, BorelSpace.act, Forms.mul_single_empty]
  exact funext fun T => funext fun z => (apply_frame f.homogeneous T z w).symm

end FurtherTheory.GSlice
