/-
Slides along a left adjoint give slides along the right adjoint.
-/
import Canon.Lemmas.FoamCategories.Invariance.BoundedPostcomp
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Slides along adjoint 1-morphisms

An adjunction of 1-morphisms gives one between the functors of composition on homotopy
categories of bounded complexes (`FoamCat.mapFunctorAdjunction`), and a complex with an inverse
up to homotopy gives an equivalence (`FoamCat.postcompComplexEquivalence`).  So, as adjoints are
unique, if `e ⊣ f` and `e' ⊣ f'` and the left adjoints slide through invertible complexes, so do
the right ones (`FoamCat.nonempty_slide_of_adjunction`).

## Main results

* `FoamCat.nonempty_slide_of_adjunction`.
-/

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex

universe w v u v₁ v₂ u₁ u₂

noncomputable section

namespace FoamCat

section Adjunction

variable {S : Type u₁} [Category.{v₁} S] [Preadditive S] {T : Type u₂} [Category.{v₂} T]
  [Preadditive T] {F : S ⥤ T} {G : T ⥤ S} [F.Additive] [G.Additive] (adj : F ⊣ G)

/-- An adjunction of additive functors gives one between the homotopy categories of bounded
complexes. -/
def mapFunctorAdjunction :
    BoundedHomotopyCategory.mapFunctor F ⊣ BoundedHomotopyCategory.mapFunctor G :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun K => ObjectProperty.homMk ((HomotopyCategory.quotient S _).map
            ((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app K.obj.as))
          naturality := fun K K' f => by
            obtain ⟨φ, rfl⟩ := BoundedHomotopyCategory.exists_homMk_quotient_map f
            refine ObjectProperty.hom_ext _ ?_
            exact (((HomotopyCategory.quotient S _).map_comp _ _).symm.trans
              ((congrArg _ ((NatTrans.mapHomologicalComplex adj.unit
                (ComplexShape.up ℤ)).naturality φ)).trans
                ((HomotopyCategory.quotient S _).map_comp _ _))) }
      counit :=
        { app := fun K => ObjectProperty.homMk ((HomotopyCategory.quotient T _).map
            ((NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app K.obj.as))
          naturality := fun K K' f => by
            obtain ⟨φ, rfl⟩ := BoundedHomotopyCategory.exists_homMk_quotient_map f
            refine ObjectProperty.hom_ext _ ?_
            exact (((HomotopyCategory.quotient T _).map_comp _ _).symm.trans
              ((congrArg _ ((NatTrans.mapHomologicalComplex adj.counit
                (ComplexShape.up ℤ)).naturality φ)).trans
                ((HomotopyCategory.quotient T _).map_comp _ _))) }
      left_triangle := by
        ext K
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_hom_app, Category.id_comp]
        refine ((HomotopyCategory.quotient T _).map_comp _ _).symm.trans
          ((congrArg (HomotopyCategory.quotient T _).map ?_).trans
            ((HomotopyCategory.quotient T _).map_id _))
        ext p
        exact adj.left_triangle_components (K.obj.as.X p)
      right_triangle := by
        ext K
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Functor.associator_inv_app, Category.id_comp]
        refine ((HomotopyCategory.quotient S _).map_comp _ _).symm.trans
          ((congrArg (HomotopyCategory.quotient S _).map ?_).trans
            ((HomotopyCategory.quotient S _).map_id _))
        ext p
        exact adj.right_triangle_components (K.obj.as.X p) }

/-- Isomorphic additive functors give isomorphic functors of bounded complexes up to homotopy. -/
def mapFunctorIso {F' : S ⥤ T} [F'.Additive] (e : F ≅ F') :
    BoundedHomotopyCategory.mapFunctor F ≅ BoundedHomotopyCategory.mapFunctor F' :=
  Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
    (Functor.isoWhiskerLeft (ObjectProperty.ι _)
      ⟨NatTrans.mapHomotopyCategory e.hom _, NatTrans.mapHomotopyCategory e.inv _,
        by rw [← NatTrans.mapHomotopyCategory_comp, e.hom_inv_id, NatTrans.mapHomotopyCategory_id],
        by rw [← NatTrans.mapHomotopyCategory_comp, e.inv_hom_id,
          NatTrans.mapHomotopyCategory_id]⟩)

end Adjunction

variable {B : Type u} [Bicategory.{w, v} B]

/-- An adjunction of 1-morphisms gives one between the functors of composition with them. -/
def postcomposingAdjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g)
    (c : B) : (postcomposing c a b).obj f ⊣ (postcomposing c b a).obj g :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => adj.homEquiv₂
      homEquiv_naturality_left_symm := fun {r' r h} φ γ => by
        change (φ ≫ γ) ▷ f ≫ (α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom =
          φ ▷ f ≫ γ ▷ f ≫ (α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom
        rw [comp_whiskerRight, Category.assoc]
      homEquiv_naturality_right := fun {r h h'} β θ => by
        change (ρ_ r).inv ≫ r ◁ adj.unit ≫ (α_ _ _ _).inv ≫ (β ≫ θ) ▷ g =
          ((ρ_ r).inv ≫ r ◁ adj.unit ≫ (α_ _ _ _).inv ≫ β ▷ g) ≫ θ ▷ g
        simp only [comp_whiskerRight, Category.assoc]
        erw [Category.assoc]
        rfl }

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
  [LocallyPreadditive B]

attribute [local instance] postcomposing_obj_additive

variable {a b : B} (c : B)

/-- Composition with the identity complex is the identity functor. -/
def postcompComplexIdentityIso :
    postcompComplex c (identityComplex a) ≅ 𝟭 (BoundedHomotopyCategory (c ⟶ a)) :=
  postcompComplexSingleIso c (𝟙 a) ≪≫ mapFunctorIso (rightUnitorNatIso c a) ≪≫
    Functor.fullyFaithfulCancelRight (ObjectProperty.ι _)
      (NatIso.ofComponents (fun K => Iso.refl _) fun {K K'} f => by
        obtain ⟨φ, rfl⟩ := BoundedHomotopyCategory.exists_homMk_quotient_map f
        exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **A complex with an inverse up to homotopy gives an equivalence.** -/
def postcompComplexEquivalence {X : BoundedHomComplex a b} {X' : BoundedHomComplex b a}
    (e : HomotopyEquiv (hcompComplex X X').1 (identityComplex a).1)
    (e' : HomotopyEquiv (hcompComplex X' X).1 (identityComplex b).1) :
    BoundedHomotopyCategory (c ⟶ a) ≌ BoundedHomotopyCategory (c ⟶ b) :=
  CategoryTheory.Equivalence.mk (postcompComplex c X) (postcompComplex c X')
    (postcompComplexCompIso c X X' ≪≫ postcompComplexCongr c e ≪≫
      postcompComplexIdentityIso c).symm
    (postcompComplexCompIso c X' X ≪≫ postcompComplexCongr c e' ≪≫ postcompComplexIdentityIso c)

variable {c}

/-- Complexes with isomorphic functors of composition are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_postcompComplexIso {K L : BoundedHomComplex a b}
    (i : postcompComplex a K ≅ postcompComplex a L) : Nonempty (HomotopyEquiv K.1 L.1) :=
  ⟨((HomotopyEquiv.ofIso (hcompComplexLeftUnitor K).symm).trans
    (homotopyEquivOfBoundedIso (K := hcompComplex (identityComplex a) K)
      (K' := hcompComplex (identityComplex a) L)
      (i.app (toBoundedHomotopy (identityComplex a))))).trans
    (HomotopyEquiv.ofIso (hcompComplexLeftUnitor L))⟩

/-- **Right adjoints slide when left adjoints do.**  If `e ⊣ f`, `e' ⊣ f'`, the complexes `X`, `Y`
are invertible up to homotopy and `e` then `Y` is `X` then `e'`, then `f` then `X` is `Y` then
`f'`. -/
theorem nonempty_slide_of_adjunction {a a' b b' : B} {e : a ⟶ a'} {f : a' ⟶ a} {e' : b ⟶ b'}
    {f' : b' ⟶ b} (adj : Bicategory.Adjunction e f) (adj' : Bicategory.Adjunction e' f')
    {X : BoundedHomComplex a b} {X' : BoundedHomComplex b a} {Y : BoundedHomComplex a' b'}
    {Y' : BoundedHomComplex b' a'}
    (hX : Nonempty (HomotopyEquiv (hcompComplex X X').1 (identityComplex a).1))
    (hX' : Nonempty (HomotopyEquiv (hcompComplex X' X).1 (identityComplex b).1))
    (hY : Nonempty (HomotopyEquiv (hcompComplex Y Y').1 (identityComplex a').1))
    (hY' : Nonempty (HomotopyEquiv (hcompComplex Y' Y).1 (identityComplex b').1))
    (h : Nonempty (HomotopyEquiv (hcompComplex (singleComplex e) Y).1
      (hcompComplex X (singleComplex e')).1)) :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex f) X).1
      (hcompComplex Y (singleComplex f')).1) := by
  obtain ⟨hX⟩ := hX
  obtain ⟨hX'⟩ := hX'
  obtain ⟨hY⟩ := hY
  obtain ⟨hY'⟩ := hY'
  obtain ⟨h⟩ := h
  let EX := postcompComplexEquivalence a' hX hX'
  let EY := postcompComplexEquivalence a' hY hY'
  let adjE : postcompComplex a' (singleComplex e) ⊣ postcompComplex a' (singleComplex f) :=
    ((mapFunctorAdjunction (postcomposingAdjunction adj a')).ofNatIsoLeft
      (postcompComplexSingleIso a' e).symm).ofNatIsoRight (postcompComplexSingleIso a' f).symm
  let adjE' : postcompComplex a' (singleComplex e') ⊣ postcompComplex a' (singleComplex f') :=
    ((mapFunctorAdjunction (postcomposingAdjunction adj' a')).ofNatIsoLeft
      (postcompComplexSingleIso a' e').symm).ofNatIsoRight (postcompComplexSingleIso a' f').symm
  let i : postcompComplex a' (singleComplex e) ⋙ EY.functor ≅
      EX.functor ⋙ postcompComplex a' (singleComplex e') :=
    postcompComplexCompIso a' (singleComplex e) Y ≪≫ postcompComplexCongr a' h ≪≫
      (postcompComplexCompIso a' X (singleComplex e')).symm
  let j : EY.inverse ⋙ postcompComplex a' (singleComplex f) ≅
      postcompComplex a' (singleComplex f') ⋙ EX.inverse :=
    (adjE.comp EY.toAdjunction).rightAdjointUniq
      ((EX.toAdjunction.comp adjE').ofNatIsoLeft i.symm)
  refine nonempty_homotopyEquiv_of_postcompComplexIso
    ((postcompComplexCompIso a' (singleComplex f) X).symm ≪≫ ?_ ≪≫
      postcompComplexCompIso a' Y (singleComplex f'))
  exact Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight EY.unitIso _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft EY.functor j) EX.functor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft EY.functor (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (postcompComplex a' (singleComplex f')) EX.counitIso ≪≫
      Functor.rightUnitor _)

end FoamCat

end
