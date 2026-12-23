import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# Elements over reduced quotients and de Rham prestacks of functors

A functor of sets on algebras in the larger universe that comes from one in the smaller universe
has the same elements along `A ↦ (π₀ A)_red` as that one, so they form its de Rham prestack.

## Main definitions and results

* `LanglandsSpectral.elementsToDeRham δ`: the comparison map, with its naturality.
* `LanglandsSpectral.isIso_elementsToDeRham`: it is an isomorphism when `δ` is one.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry
open CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {G G' : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {F F' : CommAlgCat.{u} k ⥤ Type u}

/-- Functors to a category of elements are equal if they agree on objects and after
projection. -/
theorem elementsFunctor_ext {C D : Type*} [Category C] [Category D] {F : D ⥤ Type*}
    {H H' : C ⥤ F.Elements} (h : ∀ a, H.obj a = H'.obj a)
    (hπ : H ⋙ CategoryOfElements.π F = H' ⋙ CategoryOfElements.π F) : H = H' :=
  CategoryTheory.Functor.ext h fun a b f => (CategoryOfElements.π F).map_injective (by
    have := CategoryTheory.Functor.congr_hom hπ f
    simp only [Functor.comp_map] at this
    rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map])

/-- An element in the larger universe as one in the smaller. -/
def lowerElements (δ : G ⟶ F ⋙ uliftFunctor.{u + 1}) : G.Elements ⥤ F.Elements where
  obj a := ⟨a.1, (δ.app a.1 a.2).down⟩
  map {a b} f := ⟨f.1, (congrArg ULift.down (NatTrans.naturality_apply δ f.1 a.2).symm).trans
    (congrArg (fun x => (δ.app b.1 x).down) f.2)⟩

/-- An element in the smaller universe as one in the larger. -/
def raiseElements (ε : F ⋙ uliftFunctor.{u + 1} ⟶ G) : F.Elements ⥤ G.Elements where
  obj a := ⟨a.1, ε.app a.1 (ULift.up a.2 : ULift.{u + 1} (F.obj a.1))⟩
  map {a b} f := ⟨f.1, (NatTrans.naturality_apply ε f.1
    (ULift.up a.2 : ULift.{u + 1} (F.obj a.1))).symm.trans
    (congrArg (fun x : F.obj b.1 => ε.app b.1 (ULift.up x : ULift.{u + 1} (F.obj b.1))) f.2)⟩

/-- The elements of the larger functor along the reduced quotient map to those over the same
algebra of the smaller. -/
theorem lowerElements_condition (δ : G ⟶ F ⋙ uliftFunctor.{u + 1}) :
    (pullback.snd (animatedAlgebras.reducedPiZero k) (nerveMap (CategoryOfElements.π G)) ≫
        nerveMap (lowerElements δ)) ≫ (ClassicalPrestack.ofFunctor F).pointsProjection =
      pullback.fst (animatedAlgebras.reducedPiZero k) (nerveMap (CategoryOfElements.π G)) ≫
        animatedAlgebras.reducedPiZero k :=
  (Category.assoc _ _ _).trans pullback.condition.symm

/-- The elements along the reduced quotient in the de Rham prestack. -/
def elementsToDeRham (δ : G ⟶ F ⋙ uliftFunctor.{u + 1}) :
    nerveElements (animatedAlgebras.reducedPiZero k) G ⟶ ((functorDeRham k).obj F).obj :=
  Over.homMk ((isPullback_fibreProduct _ _).lift _ _ (lowerElements_condition δ))
    (IsPullback.lift_snd _ _ _ _)

/-- The comparison is natural. -/
theorem elementsToDeRham_naturality (δ : G ⟶ F ⋙ uliftFunctor.{u + 1})
    (δ' : G' ⟶ F' ⋙ uliftFunctor.{u + 1}) (α : G ⟶ G') (β : F ⟶ F')
    (h : α ≫ δ' = δ ≫ Functor.whiskerRight β uliftFunctor.{u + 1}) :
    elementsOverMap _ α ≫ elementsToDeRham δ' =
      elementsToDeRham δ ≫ ((functorDeRham k).map β).hom := by
  have e : NatTrans.mapElements α ⋙ lowerElements δ' =
      lowerElements δ ⋙ CategoryOfElements.map β :=
    elementsFunctor_ext (fun a => congrArg (Sigma.mk a.1)
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h a.1) a.2))) rfl
  let sq := isPullback_fibreProduct (ClassicalPrestack.ofFunctor F').pointsProjection
    (animatedAlgebras.reducedPiZero k)
  refine Over.OverMorphism.ext (sq.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (elementsOverMap_snd _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg nerveMap e)).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (CategoryOfElements.map β))
      (IsPullback.lift_fst (isPullback_fibreProduct _ _) _ _
        (lowerElements_condition δ)).symm).trans
        (Category.assoc _ _ _)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_snd _ _ _ _)).trans
      ((elementsOverMap_fst _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Over.w ((functorDeRham k).map β).hom)).trans (IsPullback.lift_snd _ _ _ _))).symm))

/-- **The comparison is an isomorphism** when the two functors agree. -/
theorem isIso_elementsToDeRham (δ : G ⟶ F ⋙ uliftFunctor.{u + 1}) [IsIso δ] :
    IsIso (elementsToDeRham δ).left := by
  let sq := isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  have h₁ : nerveMap (lowerElements δ) ≫ nerveMap (raiseElements (inv δ)) = 𝟙 _ := by
    change nerveMap (lowerElements δ ⋙ raiseElements (inv δ)) = _
    rw [show lowerElements δ ⋙ raiseElements (inv δ) = 𝟭 _ from elementsFunctor_ext
      (fun a => congrArg (Sigma.mk a.1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id δ) a.1) a.2)) rfl]
    rfl
  have h₂ : nerveMap (raiseElements (inv δ)) ≫ nerveMap (lowerElements δ) = 𝟙 _ := by
    change nerveMap (raiseElements (inv δ) ⋙ lowerElements δ) = _
    rw [show raiseElements (inv δ) ⋙ lowerElements δ = 𝟭 _ from elementsFunctor_ext
      (fun a => congrArg (Sigma.mk a.1) (congrArg ULift.down
        (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id δ) a.1)
          (ULift.up a.2 : ULift.{u + 1} (F.obj a.1)))))
      rfl]
    rfl
  have h₃ : (ClassicalPrestack.ofFunctor F).pointsProjection =
      nerveMap (raiseElements (inv δ)) ≫ nerveMap (CategoryOfElements.π G) := rfl
  let ψ : ((functorDeRham k).obj F).points ⟶
      (nerveElements (animatedAlgebras.reducedPiZero k) G).left :=
    pullback.lift
      ((DerivedGeometry.fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ snd _ _)
      (((DerivedGeometry.fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) ≫ nerveMap (raiseElements (inv δ)))
      (sq.w.symm.trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm))
  refine ⟨ψ, pullback.hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((IsPullback.lift_snd _ _ _ _).trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (IsPullback.lift_fst _ _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) (IsPullback.lift_snd _ _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))

end LanglandsSpectral

end
