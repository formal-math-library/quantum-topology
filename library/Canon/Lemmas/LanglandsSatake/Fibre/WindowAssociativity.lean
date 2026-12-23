/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.CarriedSections
import Canon.Lemmas.LanglandsSatake.Convolution.PullbackIdentitySections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Generated
import Canon.Lemmas.LanglandsSatake.ExternalProduct.MapPairing
import Canon.Lemmas.LanglandsSatake.Fibre.AssociatedEquation

/-!
# The equation of associated pairings in the system of inverse images

Comparisons of external products over a product of a map with an identity, followed by the
comparison of the inverse image along the identity, are the comparisons in the associativity of
pairings.  So associated pairings meet their equation written with the comparisons of the system of
inverse images along smooth maps.

## Main results

* `LanglandsSatake.IsPairingPullback.comp_idIso_right`, `comp_idIso_left`
* `LanglandsSatake.IsAssociatedPairings.equation_compare`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_prod

section Identity

variable {k : Type u} [Field k] [CharZero k] {Z X' Y' X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X'.hom] [Smooth Y'.hom]

/-- On the opens of the space. -/
theorem transferPullbackIdIso_apply_restrict {P : Over (Spec (CommRingCat.of k))} [Smooth P.hom]
    (N : SheafOfModules.{u} (differentialOperatorSheaf P)) (O : P.left.Opens)
    (n : DSections N O) :
    ((transferPullbackIdIso P).hom.app N).val.app (op ((𝟙 P : P ⟶ P).left ⁻¹ᵁ O))
        (transferUnitOn (𝟙 P) N le_rfl n) =
      restrictDSection N (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O) n :=
  (transferPullbackIdIso_apply N O n).trans (restrictDSection_self N _ n).symm

/-- Following the comparison on the right by that of an identity. -/
theorem IsPairingPullback.comp_idIso_right {F : X' ⨯ Y' ⟶ Z} {a : X' ⟶ X} {p : Z ⟶ X}
    {q : Z ⟶ Y'} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X')}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} {φ : DModulePairing p q M N E}
    {u' : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {θ : transferPullback F E ⟶
      ((externalProduct X' Y').obj M').obj (transferPullback (𝟙 Y') N)}
    (hθ : IsPairingPullback F φ (externalPairing X' Y' M' (transferPullback (𝟙 Y') N)) u'
      (fun _ => transferUnitOn (𝟙 Y') N le_rfl) θ) :
    IsPairingPullback F φ (externalPairing X' Y' M' N) u'
      (fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y' : Y' ⟶ Y').left ⁻¹ᵁ O ≤ O))
      (θ ≫ ((externalProduct X' Y').map (𝟙 M')).app _ ≫
        ((externalProduct X' Y').obj M').map ((transferPullbackIdIso Y').hom.app N)) := by
  intro W U V m n hW hW'
  let g : ((externalProduct X' Y').obj M').obj (transferPullback (𝟙 Y') N) ⟶
      ((externalProduct X' Y').obj M').obj N :=
    ((externalProduct X' Y').map (𝟙 M')).app (transferPullback (𝟙 Y') N) ≫
      ((externalProduct X' Y').obj M').map ((transferPullbackIdIso Y').hom.app N)
  refine (congrArg (g.val.app (op W)) (hθ W U V m n hW hW')).trans ?_
  refine (PresheafOfModules.naturality_apply g.val (homOfLE hW').op _).trans ?_
  refine congrArg (fun z => restrictDSection (((externalProduct X' Y').obj M').obj N) hW' z) ?_
  refine (externalProduct_map_externalPairing (𝟙 M') _ _ _ _ _).trans ?_
  exact congrArg (fun z => (externalPairing X' Y' M' N).app _ _ (u' U m) z)
    (transferPullbackIdIso_apply_restrict N V n)

/-- Following the comparison on the left by that of an identity. -/
theorem IsPairingPullback.comp_idIso_left {F : X' ⨯ Y' ⟶ Z} {b : Y' ⟶ Y} {p : Z ⟶ X'}
    {q : Z ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X')}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} {φ : DModulePairing p q M N E}
    {v' : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {θ : transferPullback F E ⟶
      ((externalProduct X' Y').obj (transferPullback (𝟙 X') M)).obj N'}
    (hθ : IsPairingPullback F φ (externalPairing X' Y' (transferPullback (𝟙 X') M) N')
      (fun _ => transferUnitOn (𝟙 X') M le_rfl) v' θ) :
    IsPairingPullback F φ (externalPairing X' Y' M N')
      (fun O => restrictDSection M (le_of_eq rfl : (𝟙 X' : X' ⟶ X').left ⁻¹ᵁ O ≤ O)) v'
      (θ ≫ ((externalProduct X' Y').map ((transferPullbackIdIso X').hom.app M)).app N' ≫
        ((externalProduct X' Y').obj M).map (𝟙 N')) := by
  intro W U V m n hW hW'
  let g : ((externalProduct X' Y').obj (transferPullback (𝟙 X') M)).obj N' ⟶
      ((externalProduct X' Y').obj M).obj N' :=
    ((externalProduct X' Y').map ((transferPullbackIdIso X').hom.app M)).app N' ≫
      ((externalProduct X' Y').obj M).map (𝟙 N')
  refine (congrArg (g.val.app (op W)) (hθ W U V m n hW hW')).trans ?_
  refine (PresheafOfModules.naturality_apply g.val (homOfLE hW').op _).trans ?_
  refine congrArg (fun z => restrictDSection (((externalProduct X' Y').obj M).obj N') hW' z) ?_
  refine (externalProduct_map_externalPairing _ (𝟙 N') _ _ _ _).trans ?_
  exact congrArg (fun z => (externalPairing X' Y' M N').app _ _ z (v' V n))
    (transferPullbackIdIso_apply_restrict M U m)

end Identity

variable {k : Type u} [Field k] [CharZero k] {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom] [Smooth W.hom]

/-- The comparisons of composites take `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
theorem isPullbackComposition_transferPullbackCompareIso {X Y Z : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] (g : X ⟶ Y) (f : Y ⟶ Z) [Smooth g.left]
    [Smooth f.left] {h : X ⟶ Z} (e : g ≫ f = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    IsPullbackComposition e M ((transferPullbackCompareIso g f e).hom.app M) := by
  subst e
  exact isPullbackComposition_compMap (k := k) (Q := ⟨X, inferInstance⟩) (P := ⟨Y, inferInstance⟩)
    (W := ⟨Z, inferInstance⟩) ⟨g, inferInstance⟩ ⟨f, inferInstance⟩ rfl M

/-- **Associated pairings meet the equation of moved classes**: with the comparisons of composites of
the system of inverse images and comparisons of external products followed by those of identities. -/
theorem IsAssociatedPairings.equation_compare
    {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
    [Smooth μPQ.left] [Smooth μUR.left] [Smooth μQR.left] [Smooth μPV.left]
    {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
      prod.map μPQ (𝟙 R) ≫ μUR}
    {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
    {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
    {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
    {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
    {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
    {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
    {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((externalProduct P Q).obj MP).obj MQ) i}
    {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((externalProduct U R).obj MU).obj MR) i}
    {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((externalProduct Q R).obj MQ).obj MR) i}
    {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW')
      (((externalProduct P V).obj MP).obj MV) i}
    {α : MW ⟶ MW'}
    (h : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      x y x' y' α)
    {FL : (P ⨯ Q) ⨯ R ⟶ U ⨯ R} (hL : prod.map μPQ (𝟙 R) = FL) [Smooth FL.left]
    {FR : P ⨯ (Q ⨯ R) ⟶ P ⨯ V} (hR : prod.map (𝟙 P) μQR = FR) [Smooth FR.left]
    {T : (P ⨯ Q) ⨯ R ⟶ P ⨯ (Q ⨯ R)} (hT : (prod.associator P Q R).hom = T) [Smooth T.left]
    (e : T ≫ FR ≫ μPV = FL ≫ μUR)
    [PreservesFiniteLimits (modulePullback FL)] [PreservesFiniteColimits (modulePullback FL)]
    [PreservesFiniteLimits (modulePullback FR)] [PreservesFiniteColimits (modulePullback FR)]
    [PreservesFiniteLimits (modulePullback T)] [PreservesFiniteColimits (modulePullback T)]
    {θ : (modulePullback FL).obj (((externalProduct U R).obj MU).obj MR) ⟶
      ((externalProduct (P ⨯ Q) R).obj (transferPullback μPQ MU)).obj (transferPullback (𝟙 R) MR)}
    (hθ : IsPairingPullback FL (externalPairing U R MU MR)
      (externalPairing (P ⨯ Q) R (transferPullback μPQ MU) (transferPullback (𝟙 R) MR))
      (fun _ => transferUnitOn μPQ MU le_rfl) (fun _ => transferUnitOn (𝟙 R) MR le_rfl) θ)
    {θ' : (modulePullback FR).obj (((externalProduct P V).obj MP).obj MV) ⟶
      ((externalProduct P (Q ⨯ R)).obj (transferPullback (𝟙 P) MP)).obj (transferPullback μQR MV)}
    (hθ' : IsPairingPullback FR (externalPairing P V MP MV)
      (externalPairing P (Q ⨯ R) (transferPullback (𝟙 P) MP) (transferPullback μQR MV))
      (fun _ => transferUnitOn (𝟙 P) MP le_rfl) (fun _ => transferUnitOn μQR MV le_rfl) θ')
    {a : (modulePullback T).obj
      (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR)) ⟶
        ((externalProduct (P ⨯ Q) R).flip.obj MR).obj (((externalProduct P Q).obj MP).obj MQ)}
    (ha : IsPairingAssociator T (externalPairing P Q MP MQ)
      (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj MP).obj MQ) MR)
      (externalPairing Q R MQ MR)
      (externalPairing P (Q ⨯ R) MP (((externalProduct Q R).obj MQ).obj MR)) a) :
    gradedComp (gradedPre ((transferPullbackCompareIso FL μUR rfl).hom.app MW)
        (gradedPost (gradedMap (modulePullback FL) y)
          (θ ≫ ((externalProduct (P ⨯ Q) R).map (𝟙 (transferPullback μPQ MU))).app _ ≫
            ((externalProduct (P ⨯ Q) R).obj (transferPullback μPQ MU)).map
              ((transferPullbackIdIso R).hom.app MR))))
        (gradedMap ((externalProduct (P ⨯ Q) R).flip.obj MR) x) =
      gradedPre ((modulePullback (FL ≫ μUR)).map α ≫
          (transferPullbackCompareIso T (FR ≫ μPV) e).hom.app MW')
        (gradedPost (gradedMap (modulePullback T)
          (gradedComp (gradedPre ((transferPullbackCompareIso FR μPV rfl).hom.app MW')
            (gradedPost (gradedMap (modulePullback FR) y')
              (θ' ≫ ((externalProduct P (Q ⨯ R)).map
                  ((transferPullbackIdIso P).hom.app MP)).app _ ≫
                ((externalProduct P (Q ⨯ R)).obj MP).map (𝟙 (transferPullback μQR MV)))))
              (gradedMap ((externalProduct P (Q ⨯ R)).obj MP) x'))) a) := by
  have : Smooth (FR ≫ μPV).left := inferInstanceAs (Smooth (FR.left ≫ μPV.left))
  subst hL hR hT
  exact h.equation (isGeneratedBy_externalPairing U R MU MR)
    (isGeneratedBy_externalPairing P V MP MV) (isGeneratedBy_externalPairing Q R MQ MR)
    (isGeneratedBy_externalPairing P (Q ⨯ R) MP _) hθ.comp_idIso_right hθ'.comp_idIso_left
    (isPullbackComposition_transferPullbackCompareIso _ _ _ MW)
    (isPullbackComposition_transferPullbackCompareIso _ _ _ MW')
    (isPullbackComposition_transferPullbackCompareIso _ _ _ MW') ha

end LanglandsSatake
end
