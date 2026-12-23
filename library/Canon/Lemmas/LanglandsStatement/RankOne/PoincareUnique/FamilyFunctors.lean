import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.DegreeAtlas
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.ProductFunctors

/-!
# Families of line bundles as maps to the Picard stack

A line bundle on `X × W` is a map from `W` to the Picard stack of `X`.  Isomorphic bundles give
isomorphic maps, inverse images give composites, and the tensor product of bundles gives the
composite of the pair of maps with a tensor product map.

## Main results

* `LanglandsSpectral.RK1.nonempty_familyAtlas_hom`: isomorphic bundles.
* `LanglandsSpectral.RK1.nonempty_comp_familyAtlas_hom`: inverse images.
* `LanglandsSpectral.RK1.nonempty_tensor_familyAtlas_hom`: tensor products.
-/

universe u w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry ClassicalLanglands
open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (F : C ⥤ D) (G : LocallyDiscrete D ⥤ᵖ Cat.{w, w + 1}) {d₁ d₀ : D} (t : d₁ ⟶ d₀)
  {c : G.obj ⟨d₁⟩} {c' : G.obj ⟨d₀⟩} (g : c' ⟶ (G.map t.toLoc).toFunctor.obj c)
  {P P' : C ⥤ Type w} (α : P ⟶ P') (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
  (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q)
  (ξ' : ∀ p : P'.Elements, d₁ ⟶ F.obj p.1)
  (hξ' : ∀ {p q : P'.Elements} (φ : p ⟶ q), ξ' p ≫ F.map φ.1 = ξ' q)
  (h : ∀ p, t ≫ ξ p = ξ' ((CategoryOfElements.map α).obj p))

/-- The functor classified by the image of an object, on points with morphisms out of its base, is
the one classified by the object. -/
def ofElementsCompHom : ofElements F G c' ξ hξ ⟶
    CategoryOfElements.map α ⋙ ofElements F G c ξ' hξ' where
  app p := (fibreInclusion (F.toPseudofunctor.comp G) p.1).map
    ((G.map (ξ p).toLoc).toFunctor.map g ≫ (G.mapComp' t.toLoc (ξ p).toLoc
      (ξ' ((CategoryOfElements.map α).obj p)).toLoc
        (congrArg Quiver.Hom.toLoc (h p))).inv.toNatTrans.app c)
  naturality {p q} φ := by
    refine (LanglandsSpectral.RK1.comp_fibreInclusion_map _ _).trans
      (Eq.trans ?_ (LanglandsSpectral.RK1.fibreInclusion_map_comp
        ((ofElements F G c ξ' hξ').map ((CategoryOfElements.map α).map φ)) _).symm)
    refine Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans ?_)
    have e₁ := (G.mapComp' (ξ p).toLoc (F.map φ.1).toLoc (ξ q).toLoc
        (by rw [← Quiver.Hom.comp_toLoc, hξ φ])).inv.toNatTrans.naturality g
    have e₂ := G.whiskerLeft_mapComp'_inv_comp_mapComp'₀₁₃_inv_app t.toLoc (ξ p).toLoc
      (F.map φ.1).toLoc (ξ' ((CategoryOfElements.map α).obj p)).toLoc (ξ q).toLoc
      (ξ' ((CategoryOfElements.map α).obj q)).toLoc (congrArg Quiver.Hom.toLoc (h p))
      (congrArg Quiver.Hom.toLoc (hξ φ)) (congrArg Quiver.Hom.toLoc (h q)) c
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))))
    exact ((G.map (F.map φ.1).toLoc).toFunctor.map_comp _ _).symm

end CategoryTheory.Pseudofunctor.Grothendieck

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {D : Type (u + 1)} [Category.{u} D] (H : CommAlgCat.{u} k ⥤ D)
  (G : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
  (hG : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G).obj R))

/-- A classified morphism on points with morphisms out of another base is classified by the image
of the object. -/
theorem nonempty_ofElementsMap_hom {d₁ d₀ : D} (t : d₁ ⟶ d₀) {c : G.obj ⟨d₁⟩} {c' : G.obj ⟨d₀⟩}
    (g : c' ⟶ (G.map t.toLoc).toFunctor.obj c) {P P' : CommAlgCat.{u} k ⥤ Type u} (α : P ⟶ P')
    (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q)
    (ξ' : ∀ p : P'.Elements, d₁ ⟶ H.obj p.1)
    (hξ' : ∀ {p q : P'.Elements} (φ : p ⟶ q), ξ' p ≫ H.map φ.1 = ξ' q)
    (h : ∀ p, t ≫ ξ p = ξ' ((CategoryOfElements.map α).obj p)) :
    Nonempty (ofElementsMap H G hG c' ξ hξ ⟶
      (ofFunctorMap α).comp (ofElementsMap H G hG c ξ' hξ')) :=
  ⟨{ toNatTrans := Pseudofunctor.Grothendieck.ofElementsCompHom H G t g α ξ hξ ξ' hξ' h
     isHomLift' := fun p => IsHomLift.map (Pseudofunctor.Grothendieck.forget _)
       ((Pseudofunctor.Grothendieck.ofElementsCompHom H G t g α ξ hξ ξ' hξ' h).app p) }⟩

/-- Isomorphic objects classify isomorphic morphisms. -/
theorem nonempty_ofElementsMap_hom_of_iso {d₀ : D} {c c' : G.obj ⟨d₀⟩} (g : c ≅ c')
    {P : CommAlgCat.{u} k ⥤ Type u} (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q) :
    Nonempty (ofElementsMap H G hG c ξ hξ ⟶ ofElementsMap H G hG c' ξ hξ) :=
  ⟨{ toNatTrans := (Pseudofunctor.Grothendieck.ofElementsIso H G ξ hξ g).hom
     isHomLift' := fun p => IsHomLift.map (Pseudofunctor.Grothendieck.forget _)
       ((Pseudofunctor.Grothendieck.ofElementsIso H G ξ hξ g).hom.app p) }⟩

end DerivedGeometry.ClassicalPrestack

namespace LanglandsSpectral.RK1

variable {k : CommRingCat.{u}} {X W W' : Over (Spec k)}

/-- **Isomorphic bundles** give isomorphic maps. -/
theorem nonempty_familyAtlas_hom {L M : (X ⊗ W).left.LineBundle} (e : L.1 ≅ M.1) :
    Nonempty (familyAtlas L ⟶ familyAtlas M) :=
  ClassicalPrestack.nonempty_ofElementsMap_hom_of_iso (algSpec k).rightOp (picardStack X)
    (isGroupoid_picardPoints X) (c := ⟨⟨L.1, L.2⟩⟩) (c' := ⟨⟨M.1, M.2⟩⟩)
    (Core.isoMk (ObjectProperty.isoMk _ e)) (P := (Scheme.schemePoints k).obj W)
    (fun p => Quiver.Hom.op p.2) fun φ => congrArg Quiver.Hom.op φ.2

/-- **Inverse images** give composites. -/
theorem nonempty_comp_familyAtlas_hom (f : W' ⟶ W) (L : (X ⊗ W).left.LineBundle) :
    Nonempty (familyAtlas ((Scheme.LineBundle.pullback (X ◁ f).left).obj L) ⟶
      (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints k).map f)).comp (familyAtlas L)) :=
  ClassicalPrestack.nonempty_ofElementsMap_hom (algSpec k).rightOp (picardStack X)
    (isGroupoid_picardPoints X) (Quiver.Hom.op f) (c := ⟨⟨L.1, L.2⟩⟩) (𝟙 _)
    ((Scheme.schemePoints k).map f) (fun p => Quiver.Hom.op p.2)
    (fun φ => congrArg Quiver.Hom.op φ.2) (fun p => Quiver.Hom.op p.2)
    (fun φ => congrArg Quiver.Hom.op φ.2) fun _ => rfl

open AlgebraicGeometry.LineBundleTensor FurtherTheory.PairProduct in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Tensor products** give the composite of the pair with a tensor product map. -/
theorem nonempty_tensor_familyAtlas_hom
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : IsTensorMap m) (L M : (X ⊗ W).left.LineBundle) :
    Nonempty (familyAtlas (⟨Scheme.Modules.tensorObj L.1 M.1, L.2.tensorObj M.2⟩ :
        (X ⊗ W).left.LineBundle) ⟶
      BasedFunctor.comp (ClassicalPrestack.prodLift (familyAtlas L) (familyAtlas M)) m) :=
  have h : IsNaturalProduct (picardPoints X) (picardPrestack X) (picardSquare X) m (@pairPoint k X)
    (@pairPointHom k X) (@tensorPoint k X) (@tensorPointHom k X) := hm
  nonempty_hom_stackTensor (F := tensorLeft X ⋙ Over.forget (Spec k)) (H := (algSpec k).rightOp)
    (hΦ := fun R => isGroupoid_picardPoints X R) h (d₀ := op W) ⟨⟨L.1, L.2⟩⟩ ⟨⟨M.1, M.2⟩⟩
    (P := (Scheme.schemePoints k).obj W) (fun p => Quiver.Hom.op p.2)
    fun φ => congrArg Quiver.Hom.op φ.2

end LanglandsSpectral.RK1

end
