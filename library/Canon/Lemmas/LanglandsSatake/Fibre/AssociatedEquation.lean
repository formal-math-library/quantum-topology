/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.PairingAssociativity
import Canon.Lemmas.LanglandsSatake.Fibre.ComparisonUnique

/-!
# The equation of associated pairings with any comparisons

As the comparisons of inverse images, of external products and of their associativity are unique,
associated pairings meet their equation with any comparisons fixed on sections, in particular with
those of the system of inverse images and external products of smooth spaces.

## Main results

* `LanglandsSatake.IsAssociatedPairings.equation`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]
  {ext : ∀ X Y : Over (Spec (CommRingCat.of k)),
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
  [∀ X Y (M : SheafOfModules.{u} (differentialOperatorSheaf X)), ((ext X Y).obj M).Additive]
  [∀ X Y (N : SheafOfModules.{u} (differentialOperatorSheaf Y)), ((ext X Y).flip.obj N).Additive]
  {pair : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) prod.snd M N (((ext X Y).obj M).obj N)}
  {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom]
  [Smooth (P ⨯ Q).hom] [Smooth (Q ⨯ R).hom] [Smooth W.hom] [Smooth (U ⨯ R).hom] [Smooth (P ⨯ V).hom] [Smooth (P ⨯ (Q ⨯ R)).hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
  {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i}
  {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) i}
  {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i}
  {α : MW ⟶ MW'}
  [PreservesFiniteLimits ((ext (P ⨯ Q) R).flip.obj MR)]
  [PreservesFiniteColimits ((ext (P ⨯ Q) R).flip.obj MR)]
  [PreservesFiniteLimits ((ext P (Q ⨯ R)).obj MP)]
  [PreservesFiniteColimits ((ext P (Q ⨯ R)).obj MP)]
  [PreservesFiniteLimits (modulePullback (prod.map μPQ (𝟙 R)))]
  [PreservesFiniteColimits (modulePullback (prod.map μPQ (𝟙 R)))]
  [PreservesFiniteLimits (modulePullback (prod.map (𝟙 P) μQR))]
  [PreservesFiniteColimits (modulePullback (prod.map (𝟙 P) μQR))]
  [PreservesFiniteLimits (modulePullback (prod.associator P Q R).hom)]
  [PreservesFiniteColimits (modulePullback (prod.associator P Q R).hom)]

/-- **The equation of associated pairings** with any comparisons fixed on sections. -/
theorem IsAssociatedPairings.equation
    (h : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α)
    (hUR : IsGeneratedBy (((ext U R).obj MU).obj MR)
      (pairingSections (pair U R MU MR) Set.univ Set.univ))
    (hPV : IsGeneratedBy (((ext P V).obj MP).obj MV)
      (pairingSections (pair P V MP MV) Set.univ Set.univ))
    (hQR : IsGeneratedBy (((ext Q R).obj MQ).obj MR)
      (pairingSections (pair Q R MQ MR) Set.univ Set.univ))
    (hPQR : IsGeneratedBy (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR))
      (pairingSections (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) Set.univ Set.univ))
    {θ : (modulePullback (prod.map μPQ (𝟙 R))).obj (((ext U R).obj MU).obj MR) ⟶
      ((ext (P ⨯ Q) R).flip.obj MR).obj ((modulePullback μPQ).obj MU)}
    (hθ : IsPairingPullback (prod.map μPQ (𝟙 R)) (pair U R MU MR)
      (pair (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
      (fun _ => transferUnitOn μPQ MU le_rfl)
      (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ)
    {θ' : (modulePullback (prod.map (𝟙 P) μQR)).obj (((ext P V).obj MP).obj MV) ⟶
      ((ext P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV)}
    (hθ' : IsPairingPullback (prod.map (𝟙 P) μQR) (pair P V MP MV)
      (pair P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
      (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn μQR MV le_rfl) θ')
    {γ : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
      (modulePullback (prod.map μPQ (𝟙 R))).obj ((modulePullback μUR).obj MW)}
    (hγ : IsPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW γ)
    {γ' : (modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW' ⟶
      (modulePullback (prod.map (𝟙 P) μQR)).obj ((modulePullback μPV).obj MW')}
    (hγ' : IsPullbackComposition (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW' γ')
    {γT : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW' ⟶
      (modulePullback (prod.associator P Q R).hom).obj
        ((modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW')}
    (hγT : IsPullbackComposition hμ MW' γT)
    {a : (modulePullback (prod.associator P Q R).hom).obj
      (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR)) ⟶
      ((ext (P ⨯ Q) R).flip.obj MR).obj (((ext P Q).obj MP).obj MQ)}
    (ha : IsPairingAssociator (prod.associator P Q R).hom (pair P Q MP MQ)
      (pair (P ⨯ Q) R (((ext P Q).obj MP).obj MQ) MR) (pair Q R MQ MR)
      (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) a) :
    gradedComp (gradedPre γ (gradedPost (gradedMap (modulePullback (prod.map μPQ (𝟙 R))) y) θ))
        (gradedMap ((ext (P ⨯ Q) R).flip.obj MR) x) =
      gradedPre ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).map α ≫ γT)
        (gradedPost (gradedMap (modulePullback (prod.associator P Q R).hom)
          (gradedComp (gradedPre γ' (gradedPost (gradedMap
            (modulePullback (prod.map (𝟙 P) μQR)) y') θ'))
              (gradedMap ((ext P (Q ⨯ R)).obj MP) x'))) a) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, θ₁, θ₁', γ₁, γ₁', γT₁, a₁, h₁, h₁', g₁, g₁', gT₁, a₁', e⟩ :=
    h
  rw [IsPairingPullback.eq (by simp) (by simp) hUR hθ h₁,
    IsPairingPullback.eq (by simp) (by simp) hPV hθ' h₁', hγ.eq g₁, hγ'.eq g₁', hγT.eq gT₁,
    IsPairingAssociator.eq (by simp [prod.lift_fst])
      (by simp [prod.lift_fst, prod.lift_snd_assoc])
      (by simp [prod.lift_snd, prod.lift_snd_assoc]) hPQR hQR ha a₁']
  exact e

end LanglandsSatake

end
