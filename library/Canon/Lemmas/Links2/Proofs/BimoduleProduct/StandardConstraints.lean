import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.StandardConstraints
import Canon.Lemmas.TensorCat.AssociatorBasic
import Canon.Published2.BimoduleProduct

/-!
# The standard constraints are the associators and the unitors

In a presented space the 2-morphisms between bimodule categories are the isomorphism classes of
centered bimodule functors. The standard constraints of the chosen composites are the classes of the
associators and of the unitors of the relative tensor product.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat PrTensor BraidedDualizability BraidedDualizability.Reading

namespace Published2.Links.BimoduleProduct

open Published2.BimoduleProduct

variable {k : Type u} [Field k]

/-- For centered bimodule functors the associators form one isomorphism class. -/
theorem nonempty_iso_iff_isAssociator {A B : BrTensCat k} {C D E F : CentralAlg A B}
    {M : CenteredBimod C D} {N : CenteredBimod D E} {K : CenteredBimod E F} {P : CenteredBimod C E}
    {Q : CenteredBimod D F} {X Y : CenteredBimod C F} {cP : CenteredBimod.Composite M N P}
    {cX : CenteredBimod.Composite P K X} {cQ : CenteredBimod.Composite N K Q}
    {cY : CenteredBimod.Composite M Q Y} {a : X ⟶ Y}
    (ha : IsAssociator cP.toComposite cX.toComposite cQ.toComposite cY.toComposite a.toHom)
    (b : X ⟶ Y) : Nonempty (a ≅ b) ↔
      IsAssociator cP.toComposite cX.toComposite cQ.toComposite cY.toComposite b.toHom := by
  refine ⟨fun ⟨i⟩ => TensorCat.IsAssociator.of_iso
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩ ha, fun hb => ?_⟩
  obtain ⟨-, hX, -, -, e, he⟩ := ha
  obtain ⟨-, -, -, -, e', he'⟩ := hb
  have := Y.toBimodCatB.isLocallyPresentable
  obtain ⟨η⟩ := TwoCells.nonempty_iso_of_isAssociatorIso
    cP.toComposite.isRelativeDeligneKellyProduct cX.toComposite.isRelativeDeligneKellyProduct hX
    P.toBimodCatB.leftAction_bilinear.1 P.toBimodCatB.rightAction_bilinear.1
    X.toBimodCatB.leftAction_bilinear.1 X.toBimodCatB.rightAction_bilinear.1
    Y.toBimodCatB.leftAction_bilinear.1 Y.toBimodCatB.rightAction_bilinear.1
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom a.toHom)
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom b.toHom) he he'
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

/-- The centered bimodule functors that two functors induce on composites form one isomorphism
class. -/
theorem nonempty_iso_iff_isInducedFunctor {A B : BrTensCat k} {C D E : CentralAlg A B}
    {M M' : CenteredBimod C D} {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}
    {c : CenteredBimod.Composite M N Q} {c' : CenteredBimod.Composite M' N' Q'} {F : M ⟶ M'}
    {G : N ⟶ N'} {H : Q ⟶ Q'} (hH : CenteredBimod.IsInducedFunctor c c' F G H) (H' : Q ⟶ Q') :
    Nonempty (H ≅ H') ↔ CenteredBimod.IsInducedFunctor c c' F G H' :=
  ⟨fun ⟨i⟩ => TensorCat.IsInducedFunctor.of_iso ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩ hH,
    fun h => PrTensorLemmas.nonempty_iso_of_isInducedFunctor c c' hH h⟩

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation S A) {X Y : S.Obj} {B : Type u'} [Bicategory.{w, w'} B]
  (C₀ : Comparison (isComplete_oneHom P X Y) B) (hS : S.IsBrFus)
  {i j l m : (twoLabels P X Y).Bicat C₀}

/-- The standard associator of three composable bimodule categories is the class of a functor `F`
exactly when `F` is an associator of the chosen composites. -/
theorem standardConstraints_associator_eq_iff (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m)
    (F : S.Three (twoOf P C₀ ((f ≫ g) ≫ h)) (twoOf P C₀ (f ≫ g ≫ h))) :
    ((standardConstraints P C₀ hS).associator f g h).hom = threeMor P C₀ F ↔
      IsAssociator (chosen P C₀ f g).toComposite (chosen P C₀ (f ≫ g) h).toComposite
        (chosen P C₀ g h).toComposite (chosen P C₀ f (g ≫ h)).toComposite F.1.toHom :=
  (TwoCells.threeMor_eq_iff _ _).trans
    (nonempty_iso_iff_isAssociator (isAssociator_associatorEquivalence P C₀ f g h) F.1)

/-- The standard left unitor of a bimodule category is the class of a functor `F` exactly when `F`
is a left unitor of the chosen composite with the unit. -/
theorem standardConstraints_leftUnitor_eq_iff (f : i ⟶ j)
    (F : S.Three (twoOf P C₀ (𝟙 i ≫ f)) (twoOf P C₀ f)) :
    ((standardConstraints P C₀ hS).leftUnitor f).hom = threeMor P C₀ F ↔
      IsLeftUnitor (chosen P C₀ (𝟙 i) f).toComposite F.1.toHom :=
  (TwoCells.threeMor_eq_iff _ _).trans
    (nonempty_iso_iff_isInducedFunctor (isInducedFunctor_leftUnitEquivalence P C₀ f).1 F.1)

/-- The standard right unitor of a bimodule category is the class of a functor `F` exactly when `F`
is a right unitor of the chosen composite with the unit. -/
theorem standardConstraints_rightUnitor_eq_iff (f : i ⟶ j)
    (F : S.Three (twoOf P C₀ (f ≫ 𝟙 j)) (twoOf P C₀ f)) :
    ((standardConstraints P C₀ hS).rightUnitor f).hom = threeMor P C₀ F ↔
      IsRightUnitor (chosen P C₀ f (𝟙 j)).toComposite F.1.toHom :=
  (TwoCells.threeMor_eq_iff _ _).trans
    (nonempty_iso_iff_isInducedFunctor (isInducedFunctor_rightUnitEquivalence P C₀ f).1 F.1)

end Published2.Links.BimoduleProduct
