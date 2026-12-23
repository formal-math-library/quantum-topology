import Canon.InfinityCat.StableTensorProduct
import Canon.Lemmas.CategoryTheory.Bicategory.AdjunctionExtension
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Tensor products carry adjunctions to adjunctions

Let `P : C × D ⟶ T` and `P' : C' × D ⟶ T'` be tensor products of presentable stable
infinity-categories and let `F ⊣ G` be an adjunction between `C` and `C'` in which both functors
preserve small colimits.  By the universal properties `F × id` and `G × id` give an adjunction
between `T` and `T'`, and the comparison of the restricted right adjoints is invertible.  So for
an object `c` of `C` the functor `c ⊠ -` has a cocontinuous right adjoint as soon as the right
adjoint of `S ↦ c` is cocontinuous, and its values are computed on exterior products.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.4.2.

## Main results

* `InfinityCat.IsStableTensorProduct.exists_extension`: functors extend.
* `InfinityCat.IsStableTensorProduct.bijective_whiskerLeft`: transformations extend uniquely.
* `InfinityCat.IsStableTensorProduct.exists_adjunction`: adjunctions extend.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Bicategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

/-- Precomposition in the first variable keeps the preservation of colimits in each variable. -/
theorem PreservesColimitsInEachVariable.whiskerRight_comp {X X' Y Z : SSet.{u}} {G : X' ⊗ Y ⟶ Z}
    (hG : PreservesColimitsInEachVariable.{w} G) {φ : X ⟶ X'}
    (hφ : SSet.PreservesSmallColimits.{w} φ) :
    PreservesColimitsInEachVariable.{w} ((φ ▷ Y) ≫ G) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · rw [show lift (𝟙 X) (SSet.const y) ≫ (φ ▷ Y) ≫ G = φ ≫ lift (𝟙 X') (SSet.const y) ≫ G by
      rw [lift_whiskerRight_assoc, ← Category.assoc φ, comp_lift, SSet.comp_const, Category.comp_id,
        Category.id_comp]]
    exact PresentableObj.preservesSmallColimits_comp hφ (hG.1 y)
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hG.2 _

open TwoCells (timesQCat timesMap)

namespace IsStableTensorProduct

/-- A functor that preserves colimits in each variable extends along the universal one. -/
theorem exists_extension {T E : SSet.QCat.{u}} {C D : SSet.{u}} {P : C ⊗ D ⟶ T.obj}
    (hP : IsStableTensorProduct.{w} P) (hEp : IsPresentable.{w} E.obj)
    (hEs : SSet.IsStableCategory E.obj) {H : C ⊗ D ⟶ E.obj}
    (hH : PreservesColimitsInEachVariable.{w} H) :
    ∃ φ : T ⟶ E, SSet.PreservesSmallColimits.{w} φ.hom ∧
      AreNaturallyEquivalent (P ≫ φ.hom) H := by
  have : Quasicategory E.obj := E.property
  have : Quasicategory (biCocontinuousFunctors.{w} C D E.obj : SSet.{u}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  obtain ⟨R, hR, -, -, S, -, hS⟩ := hP.2.2.2 E.obj inferInstance hEp hEs
  let v : (biCocontinuousFunctors.{w} C D E.obj : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv (C ⊗ D) E.obj H, (vertex_mem_fullSubcomplex_iff _).2
      (show PreservesColimitsInEachVariable.{w} _ by rwa [Equiv.symm_apply_apply])⟩
  refine ⟨ObjectProperty.homMk ((homVertexEquiv T.obj E.obj).symm (S.app _ v).1),
    (mem_cocontinuousFunctors_iff _).1 (S.app _ v).2, ?_⟩
  rw [areNaturallyEquivalent_iff_vertexIso]
  have h := nonempty_hoIso_map (biCocontinuousFunctors.{w} C D E.obj).ι
    (vertexIso_app_of_areNaturallyEquivalent hS v)
  have e : (biCocontinuousFunctors.{w} C D E.obj).ι.app _ (R.app _ (S.app _ v)) =
      homVertexEquiv (C ⊗ D) E.obj (P ≫ (homVertexEquiv T.obj E.obj).symm (S.app _ v).1) := by
    rw [← NatTrans.comp_app_apply, hR, NatTrans.comp_app_apply]
    exact congrArg (((MonoidalClosed.pre P).app E.obj).app _)
      ((homVertexEquiv T.obj E.obj).apply_symm_apply (S.app _ v).1).symm
  exact e ▸ h

/-- Transformations between colimit preserving functors out of a tensor product are those
between their restrictions. -/
theorem bijective_whiskerLeft {C D T E : SSet.QCat.{u}} {P : timesQCat C D ⟶ T}
    (hP : IsStableTensorProduct.{w} (C := C.obj) (D := D.obj) P.hom)
    (hEp : IsPresentable.{w} E.obj)
    (hEs : SSet.IsStableCategory E.obj) {f g : T ⟶ E}
    (hf : SSet.PreservesSmallColimits.{w} f.hom) (hg : SSet.PreservesSmallColimits.{w} g.hom) :
    Function.Bijective fun m : f ⟶ g => P ◁ m := by
  obtain ⟨R, hR, hRe⟩ := hP.2.2.2 E.obj E.property hEp hEs
  refine TwoCells.bijective_whiskerLeft_of_isEquivalence P R hR hRe ?_ ?_ <;>
  refine (vertex_mem_fullSubcomplex_iff _).1 ((mem_cocontinuousFunctors_iff _).2 ?_)
  · rwa [show TwoCells.vertex f = homVertexEquiv T.obj E.obj f.hom from rfl,
      Equiv.symm_apply_apply]
  · rwa [show TwoCells.vertex g = homVertexEquiv T.obj E.obj g.hom from rfl,
      Equiv.symm_apply_apply]

/-- **Tensoring an adjunction with an infinity-category gives an adjunction.**  The extensions of
`F × id` and `G × id` are adjoint, with the extended unit.  So the square of right adjoints is the
mate of the square of left adjoints, by `mateEquiv_extension`. -/
theorem exists_adjunction {C C' D T T' : SSet.QCat.{u}} {P : timesQCat C D ⟶ T}
    {P' : timesQCat C' D ⟶ T'}
    (hP : IsStableTensorProduct.{w} (C := C.obj) (D := D.obj) P.hom)
    (hP' : IsStableTensorProduct.{w} (C := C'.obj) (D := D.obj) P'.hom) {F : C ⟶ C'} {G : C' ⟶ C}
    (adj₀ : Bicategory.Adjunction (timesMap F D) (timesMap G D))
    (hF : SSet.PreservesSmallColimits.{w} F.hom) (hG : SSet.PreservesSmallColimits.{w} G.hom) :
    ∃ (f : T ⟶ T') (g : T' ⟶ T) (adj' : Bicategory.Adjunction f g)
      (α : P ≫ f ≅ timesMap F D ≫ P') (β : P' ≫ g ≅ timesMap G D ≫ P),
      SSet.PreservesSmallColimits.{w} f.hom ∧ SSet.PreservesSmallColimits.{w} g.hom ∧
        P ◁ adj'.unit = adj₀.extensionUnit α β := by
  obtain ⟨⟨_, hTp⟩, hTs, hPc, -⟩ := id hP
  obtain ⟨⟨_, hTp'⟩, hTs', hPc', -⟩ := id hP'
  obtain ⟨f, hf, ef⟩ := exists_extension hP hTp' hTs' (hPc'.whiskerRight_comp hF)
  obtain ⟨g, hg, eg⟩ := exists_extension hP' hTp hTs (hPc.whiskerRight_comp hG)
  obtain ⟨α⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent
    (f := P ≫ f) (g := timesMap F D ≫ P') ef
  obtain ⟨β⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent
    (f := P' ≫ g) (g := timesMap G D ≫ P) eg
  obtain ⟨adj', hη⟩ := adj₀.exists_extension α β
    (bijective_whiskerLeft hP hTp hTs (PresentableObj.preservesSmallColimits_id _)
      (PresentableObj.preservesSmallColimits_comp hf hg)).2
    (bijective_whiskerLeft hP' hTp' hTs' (PresentableObj.preservesSmallColimits_comp hg hf)
      (PresentableObj.preservesSmallColimits_id _)).2
    (bijective_whiskerLeft hP hTp' hTs' hf hf).1 (bijective_whiskerLeft hP' hTp hTs hg hg).1
  exact ⟨f, g, adj', α, β, hf, hg, hη⟩

end IsStableTensorProduct

end InfinityCat
