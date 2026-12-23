import Canon.LanglandsSatake.PairingAssociativity
import Canon.Lemmas.LanglandsSatake.ExternalProduct.MapPairing

/-!
# Associated pairings from given comparisons

Pairings are associated as soon as their equation holds for comparisons of inverse images and of
external products with the values on sections, along maps that are equal to those of the
threefold product. A comparison of pairings followed by maps of the factors is the comparison
with the composite values on sections.

## Main results

* `LanglandsSatake.isAssociatedPairings_of_comparisons`
* `LanglandsSatake.IsPairingPullback.comp_externalProduct_map`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  Opposite

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

section Associated

variable {ext : ∀ X Y : Over (Spec (CommRingCat.of k)),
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
  [Smooth (P ⨯ Q).hom] [Smooth (Q ⨯ R).hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
  [PreservesFiniteLimits ((ext (P ⨯ Q) R).flip.obj MR)]
  [PreservesFiniteColimits ((ext (P ⨯ Q) R).flip.obj MR)]
  [PreservesFiniteLimits ((ext P (Q ⨯ R)).obj MP)]
  [PreservesFiniteColimits ((ext P (Q ⨯ R)).obj MP)]
  {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
  {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i}
  {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) i}
  {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i}
  {α : MW ⟶ MW'}

/-- **Associated pairings from given comparisons** along maps equal to those of the threefold
product. -/
theorem isAssociatedPairings_of_comparisons {g : (P ⨯ Q) ⨯ R ⟶ U ⨯ R}
    {g' : P ⨯ (Q ⨯ R) ⟶ P ⨯ V} {t : (P ⨯ Q) ⨯ R ⟶ P ⨯ (Q ⨯ R)}
    (hg : g = prod.map μPQ (𝟙 R)) (hg' : g' = prod.map (𝟙 P) μQR)
    (ht : t = (prod.associator P Q R).hom)
    [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
    [PreservesFiniteLimits (modulePullback g')] [PreservesFiniteColimits (modulePullback g')]
    [PreservesFiniteLimits (modulePullback t)] [PreservesFiniteColimits (modulePullback t)]
    {hgt : t ≫ g' ≫ μPV = g ≫ μUR}
    {θ : (modulePullback g).obj (((ext U R).obj MU).obj MR) ⟶
      ((ext (P ⨯ Q) R).flip.obj MR).obj ((modulePullback μPQ).obj MU)}
    {θ' : (modulePullback g').obj (((ext P V).obj MP).obj MV) ⟶
      ((ext P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV)}
    {γ : (modulePullback (g ≫ μUR)).obj MW ⟶
      (modulePullback g).obj ((modulePullback μUR).obj MW)}
    {γ' : (modulePullback (g' ≫ μPV)).obj MW' ⟶
      (modulePullback g').obj ((modulePullback μPV).obj MW')}
    {γT : (modulePullback (g ≫ μUR)).obj MW' ⟶
      (modulePullback t).obj ((modulePullback (g' ≫ μPV)).obj MW')}
    {a : (modulePullback t).obj (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR)) ⟶
      ((ext (P ⨯ Q) R).flip.obj MR).obj (((ext P Q).obj MP).obj MQ)}
    (hθ : IsPairingPullback g (pair U R MU MR) (pair (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
      (fun _ => transferUnitOn μPQ MU le_rfl)
      (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ)
    (hθ' : IsPairingPullback g' (pair P V MP MV)
      (pair P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
      (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn μQR MV le_rfl) θ')
    (hγ : IsPullbackComposition (rfl : g ≫ μUR = _) MW γ)
    (hγ' : IsPullbackComposition (rfl : g' ≫ μPV = _) MW' γ')
    (hγT : IsPullbackComposition hgt MW' γT)
    (ha : IsPairingAssociator t (pair P Q MP MQ)
      (pair (P ⨯ Q) R (((ext P Q).obj MP).obj MQ) MR) (pair Q R MQ MR)
      (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) a)
    (h : gradedComp (gradedPre γ (gradedPost (gradedMap (modulePullback g) y) θ))
        (gradedMap ((ext (P ⨯ Q) R).flip.obj MR) x) =
      gradedPre ((modulePullback (g ≫ μUR)).map α ≫ γT)
        (gradedPost (gradedMap (modulePullback t)
          (gradedComp (gradedPre γ' (gradedPost (gradedMap (modulePullback g') y') θ'))
            (gradedMap ((ext P (Q ⨯ R)).obj MP) x'))) a)) :
    IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α := by
  subst hg hg' ht
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, θ, θ', γ, γ', γT, a, hθ, hθ', hγ,
    hγ', hγT, ha, h⟩

end Associated

variable [CharZero k] {X Y Z X' Y' : Over (Spec (CommRingCat.of k))}
  [Smooth X'.hom] [Smooth Y'.hom] {p : Z ⟶ X} {q : Z ⟶ Y}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M' M'' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  {N' N'' : SheafOfModules.{u} (differentialOperatorSheaf Y')}

/-- **A comparison of pairings followed by maps of the factors.** -/
theorem IsPairingPullback.comp_externalProduct_map {F : X' ⨯ Y' ⟶ Z} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {φ : DModulePairing p q M N E}
    {u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {u' : ∀ U : X.left.Opens, DSections M U →+ DSections M'' (a.left ⁻¹ᵁ U)}
    {v' : ∀ V : Y.left.Opens, DSections N V →+ DSections N'' (b.left ⁻¹ᵁ V)}
    {θ : transferPullback F E ⟶ ((externalProduct X' Y').obj M').obj N'}
    (hθ : IsPairingPullback F φ (externalPairing X' Y' M' N') u v θ) (f : M' ⟶ M'') (g : N' ⟶ N'')
    (hu : ∀ U m, f.val.app (op (a.left ⁻¹ᵁ U)) (u U m) = u' U m)
    (hv : ∀ V n, g.val.app (op (b.left ⁻¹ᵁ V)) (v V n) = v' V n) :
    IsPairingPullback F φ (externalPairing X' Y' M'' N'') u' v'
      (θ ≫ ((externalProduct X' Y').map f).app N' ≫ ((externalProduct X' Y').obj M'').map g) := by
  intro W U V m n hW hW'
  refine (congrArg ((((externalProduct X' Y').map f).app N' ≫
    ((externalProduct X' Y').obj M'').map g).val.app (op W)) (hθ W U V m n hW hW')).trans ?_
  refine (PresheafOfModules.naturality_apply _ (homOfLE hW').op _).trans ?_
  exact congrArg (fun z => restrictDSection (((externalProduct X' Y').obj M'').obj N'') hW' z)
    ((externalProduct_map_externalPairing f g _ _ _ _).trans
      (congrArg₂ (fun s t => (externalPairing X' Y' M'' N'').app _ _ s t) (hu U m) (hv V n)))

end LanglandsSatake

end
