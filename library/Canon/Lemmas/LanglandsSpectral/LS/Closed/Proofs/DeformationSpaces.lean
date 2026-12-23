import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.RelativeSpaces
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationMaps

/-!
# Spaces of deformations over the shapes of a square

Deformations over the shapes of a square of simplicial modules are the maps of animated algebras
out of the augmentations over those shapes that are the point at the ends, naturally in the shape
and in the prestack.

## Main definitions and results

* `LanglandsSpectral.augmentedShapes`, `LanglandsSpectral.shapeEnd`: the data of these spaces;
* `LanglandsSpectral.deformationsToRelative`, with `isIso_deformationsToRelative`;
* `LanglandsSpectral.deformationsToRelative_postcomp`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory DerivedGeometry
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (leftFibrations)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

variable (K) in
/-- The algebra, as a shape. -/
abbrev pointShape : Over (animatedAlgebras k : SSet.{u + 1}) :=
  Over.mk (SSet.const (constantPoint K) : Δ[0] ⟶ animatedAlgebras k)

variable {S : SSet.{u + 1}} (e : S ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))

/-- The augmentations over the shapes in a diagram of simplicial modules. -/
def augmentedShapes : Over S ⥤ Over (animatedAlgebras k : SSet.{u + 1}) where
  obj j := Over.mk (augmentationFamily (j.hom ≫ e))
  map {j j'} m := Over.homMk ((Δ[1] : SSet.{u + 1}) ◁ m.left)
    ((whiskerLeft_augmentationFamily _ m.left).trans
      (congrArg augmentationFamily (by rw [← Category.assoc, Over.w])))
  map_id j := Over.OverMorphism.ext (MonoidalCategory.whiskerLeft_id _ _)
  map_comp m m' := Over.OverMorphism.ext (MonoidalCategory.whiskerLeft_comp _ m.left m'.left)

variable (K S) in
/-- The ends of the augmentations over shapes. -/
def shapeEnds : Over S ⥤ Over (animatedAlgebras k : SSet.{u + 1}) where
  obj j := Over.mk (SSet.const (constantPoint K) : j.left ⟶ animatedAlgebras k)
  map m := Over.homMk m.left (SSet.comp_const _ _)
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

/-- The end of the augmentations. -/
def shapeEnd : shapeEnds K S ⟶ augmentedShapes e where
  app j := Over.homMk (intervalEnd 1 j.left) (intervalEnd_augmentationFamily _)
  naturality j j' m := Over.OverMorphism.ext (by ext n x; rfl)

variable (K S) in
/-- The ends go to the point. -/
def shapeEndToPoint : shapeEnds K S ⟶ (Functor.const _).obj (pointShape K) where
  app _ := Over.homMk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.comp_const _ _)
  naturality _ _ _ := Over.OverMorphism.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The ends of the augmentations are subobjects. -/
instance mono_shapeEnd (j : Over S) : Mono ((shapeEnd e).app j).left :=
  show Mono (intervalEnd 1 j.left) from
    mono_of_mono_fac (lift_snd (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 j.left))

variable {Y : Prestack k} {σ : Y.points _⦋0⦌} (hσ : Y.proj.app _ σ = pointVertex K)
  {m : pointShape K ⟶ Y.obj} (hm : m.left = SSet.const σ)

include hm in
/-- The constant family is the point. -/
theorem constantFamily_eq_overPoint (j : Over S) :
    constantFamily j.left hσ = overPoint ((shapeEndToPoint K S).app j ≫ m) := by
  change mapOver.curry (SSet.const (constantPoint K)) Y.proj (SSet.const σ) _ =
    mapOver.curry (SSet.const (constantPoint K) : j.left ⟶ animatedAlgebras k) Y.proj
      (fst j.left Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from j.left ≫ m.left) _
  refine mapOver.hom_ext _ _ ?_
  rw [mapOver.whiskerLeft_curry_ev]
  refine Eq.trans ?_ (mapOver.whiskerLeft_curry_ev _ _ _ _).symm
  rw [hm, SSet.comp_const, SSet.comp_const]

/-- Deformations over a shape, as maps out of the augmentations that are the point at the end. -/
def deformationsToRelative (j : (Over S)ᵒᵖ) :
    mapOver (j.unop.hom ≫ e) (deformationsOver K Y σ).hom ⟶
      ((relativeSpaces (shapeEnd e) (shapeEndToPoint K S)).obj (Under.mk m)).obj j :=
  toDeformationFamilies (j.unop.hom ≫ e) hσ ≫
    (pullback.congrHom (rfl : mapOver.precomp (intervalEnd 1 j.unop.left)
        (intervalEnd_augmentationFamily (j.unop.hom ≫ e)) Y.proj = _)
      (constantFamily_eq_overPoint hσ hm j.unop)).hom

variable (m) in
/-- The family of points of a point of the spaces. -/
abbrev relativeFamily (j : (Over S)ᵒᵖ) :
    ((relativeSpaces (shapeEnd e) (shapeEndToPoint K S)).obj (Under.mk m)).obj j ⟶
      mapOver (augmentationFamily (j.unop.hom ≫ e)) Y.proj :=
  relativeSpaces.fst (shapeEnd e) (shapeEndToPoint K S) (Under.mk m) j

/-- The families along maps of shapes. -/
theorem relativeFamily_map {i j : (Over S)ᵒᵖ} (f : i ⟶ j) :
    ((relativeSpaces (shapeEnd e) (shapeEndToPoint K S)).obj (Under.mk m)).map f ≫
        relativeFamily e m j =
      relativeFamily e m i ≫ mapOver.precomp ((Δ[1] : SSet.{u + 1}) ◁ f.unop.left)
        ((whiskerLeft_augmentationFamily _ f.unop.left).trans
          (congrArg augmentationFamily (by rw [← Category.assoc, Over.w]))) Y.proj :=
  relativeSpaces.map_fst (shapeEnd e) (shapeEndToPoint K S) (Under.mk m) f

/-- A map to the spaces is given by its family. -/
theorem relativeFamily_ext {j : (Over S)ᵒᵖ} {T : SSet.{u + 1}}
    {f g : T ⟶ ((relativeSpaces (shapeEnd e) (shapeEndToPoint K S)).obj (Under.mk m)).obj j}
    (h : f ≫ relativeFamily e m j = g ≫ relativeFamily e m j) : f = g :=
  relativeSpaces.hom_ext _ _ h

/-- Its map out of the augmentations. -/
@[reassoc]
theorem deformationsToRelative_fst (j : (Over S)ᵒᵖ) :
    deformationsToRelative e hσ hm j ≫ relativeFamily e m j =
      mapOver.curry _ _ (deformationFamilyEdges (j.unop.hom ≫ e) Y σ)
        (deformationFamilyEdges_proj (j.unop.hom ≫ e)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (toDeformationFamilies_fst _ hσ)

/-- **It is an isomorphism.** -/
theorem isIso_deformationsToRelative (j : (Over S)ᵒᵖ) :
    IsIso (deformationsToRelative e hσ hm j) :=
  IsIso.comp_isIso' (isIso_toDeformationFamilies _ hσ) (Iso.isIso_hom _)

/-- **It is natural in the shape.** -/
theorem deformationsToRelative_naturality {i j : (Over S)ᵒᵖ} (f : i ⟶ j) :
    mapOver.precomp f.unop.left (by rw [← Category.assoc, Over.w]) (deformationsOver K Y σ).hom ≫
        deformationsToRelative e hσ hm j =
      deformationsToRelative e hσ hm i ≫
        ((relativeSpaces (shapeEnd e) (shapeEndToPoint K S)).obj (Under.mk m)).map f := by
  refine relativeFamily_ext e ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (deformationsToRelative_fst e hσ hm j)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (deformationsToRelative e hσ hm i ≫ ·)
    (relativeFamily_map e f)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ mapOver.precomp ((Δ[1] : SSet.{u + 1}) ◁ f.unop.left)
    _ Y.proj) (deformationsToRelative_fst e hσ hm i)).symm
  refine mapOver.hom_ext _ _ ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    mapOver.whiskerLeft_curry_ev]
  rw [whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, deformationFamilyEdges,
    deformationFamilyEdges, associator_naturality_right_assoc,
    ← MonoidalClosed.uncurry_natural_left, ← Category.assoc (_ ◁ _),
    mapOver.whiskerLeft_precomp_ev, associator_naturality_middle_assoc,
    ← MonoidalClosed.uncurry_natural_left, Category.assoc]

variable {Y' : Prestack k} {σ' : Y'.points _⦋0⦌} (hσ' : Y'.proj.app _ σ' = pointVertex K)
  {m' : pointShape K ⟶ Y'.obj} (hm' : m'.left = SSet.const σ')

/-- **It is natural in the prestack.** -/
theorem deformationsToRelative_postcomp (f : Y.obj ⟶ Y'.obj) (hf : f.left.app _ σ = σ')
    (w : m ≫ f = m') (j : (Over S)ᵒᵖ) :
    mapOver.postcomp (j.unop.hom ≫ e) (deformationsMap (K := K) f hf).left (Over.w _) ≫
        deformationsToRelative e hσ' hm' j =
      deformationsToRelative e hσ hm j ≫
        ((relativeSpaces (shapeEnd e) (shapeEndToPoint K S)).map
          (Under.homMk f w : Under.mk m ⟶ Under.mk m')).app j := by
  refine relativeSpaces.hom_ext _ _ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (deformationsToRelative_fst e hσ' hm' j)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (relativeSpaces.map_app_fst (shapeEnd e)
    (shapeEndToPoint K S) (Under.homMk f w : Under.mk m ⟶ Under.mk m') j)).trans
      (deformationsToRelative_fst_assoc e hσ hm j _)).symm
  change _ = mapOver.curry _ _ _ _ ≫ mapOver.postcomp
    (augmentationFamily (j.unop.hom ≫ e)) f.left (Over.w f)
  refine mapOver.hom_ext _ _ ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
    mapOver.whiskerLeft_curry_ev]
  rw [← Category.assoc (_ ◁ mapOver.curry _ _ _ _), mapOver.whiskerLeft_curry_ev,
    deformationFamilyEdges, deformationFamilyEdges, associator_naturality_right_assoc,
    ← MonoidalClosed.uncurry_natural_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right]
  refine congrArg (fun g => (α_ _ _ _).hom ≫ MonoidalClosed.uncurry g) ?_
  rw [← Category.assoc (_ ◁ _), mapOver.whiskerLeft_postcomp_ev]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [reassoc_of% deformationsMap_ι]
  exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)

end LanglandsSpectral

end
