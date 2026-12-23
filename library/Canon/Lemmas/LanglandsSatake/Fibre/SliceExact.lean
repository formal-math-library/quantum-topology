/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutPullback
import Canon.Lemmas.LanglandsSatake.Fibre.RationalSliceZeros
import Canon.Lemmas.LanglandsSatake.Fibre.SliceImage

/-!
# Slices at functions of the parameters are exact

On a product of a smooth variety with smooth parameters the direct image of the fibre at the zeros
of a function of the parameters is exact and linear: `O[1/r]` pulls back to `O[1/r]`.

## Main results

* `LanglandsSatake.exact_sliceImage_parameterFunction`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The slice at the inverse image of a function of the second factor is exact and linear. -/
theorem exact_sliceImage_appTop {X S Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth S.hom] [Smooth Z.hom] (p : Z ⟶ X) (q : Z ⟶ S)
    (H : IsPullback p.left q.left X.hom S.hom) [Flat q.left] (r : Γ(S.left, ⊤)) :
    PreservesFiniteLimits (sliceImage p (q.left.appTop r)) ∧
      PreservesFiniteColimits (sliceImage p (q.left.appTop r)) ∧
      (sliceImage p (q.left.appTop r)).Additive ∧ (sliceImage p (q.left.appTop r)).Linear k :=
  have := isIso_localFunctionsPullback q r
  exact_sliceImage p q H (asIso (localFunctionsPullback q r)) (localFunctionsPullback_unit q r)

/-- **The slice at a function of the parameters is exact and linear.** -/
theorem exact_sliceImage_parameterFunction (X : SmoothVariety k) [Smooth X.obj.hom]
    [Smooth (X.obj ⨯ baseOver k R).hom] (r : R) :
    PreservesFiniteLimits
        (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)) ∧
      PreservesFiniteColimits
        (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)) ∧
      (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).Additive ∧
      (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).Linear k := by
  let S := parameterVariety k R
  have : Smooth (baseOver k R).hom := S.property.1
  have H : IsPullback (prod.fst : X.obj ⨯ baseOver k R ⟶ _).left
      (prod.snd : X.obj ⨯ baseOver k R ⟶ _).left X.obj.hom (baseOver k R).hom :=
    isPullback_prodVariety X S
  have : Flat (prod.snd : X.obj ⨯ baseOver k R ⟶ _).left :=
    MorphismProperty.of_isPullback (P := @Flat) H inferInstance
  let r₀ : Γ((baseOver k R).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r
  exact exact_sliceImage_appTop _ _ H r₀

end LanglandsSatake

end
