import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.InfinityCat.Adjunction

/-!
# Connected components are left adjoint to the discrete embedding

Connected components, as a functor from the infinity-category of spaces to the nerve of the
category of sets, are left adjoint to the discrete embedding: the unit is the homotopy to the
constant space of components and the counit is the identification of the components of a constant
space.

## Main results

* `InfinityCat.componentsAdjunction`: the adjunction.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet CoherentNerve DerivedGeometry

noncomputable section

namespace InfinityCat

/-- The quasicategory of spaces. -/
def spacesQCat : SSet.QCat.{u + 1} :=
  ⟨SSet.infinityCategoryOfSpaces.{u}, SSet.quasicategory_infinityCategoryOfSpaces⟩

/-- Connected components, as a functor of quasicategories. -/
def componentsQCat : spacesQCat.{u} ⟶ nerveQCat (Type u) :=
  ObjectProperty.homMk componentsMap

/-- The discrete embedding, as a functor of quasicategories. -/
def discreteQCat : nerveQCat (Type u) ⟶ spacesQCat.{u} :=
  ObjectProperty.homMk discreteMap

/-- The map to the constant space of components, as a natural transformation. -/
def componentsNatTrans : 𝟭 Kan.{u} ⟶ componentsFunctor ⋙ discreteKanComplex where
  app X := componentsUnit X
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    ext n σ
    change NerveComponents.comp Y.obj (f.hom.app n σ) =
      componentsFunctor.map f (NerveComponents.comp X.obj σ)
    have hv : ∀ (Z : SSet.{u}) (z : Z.obj n), NerveComponents.comp Z z =
        π₀.mk (Z.map (SimplexCategory.const ⦋0⦌ n.unop 0).op z) := fun Z z =>
      (NerveComponents.comp_map _ z).symm.trans (NerveComponents.comp_vertex _)
    rw [hv Y.obj, hv X.obj]
    exact congrArg π₀.mk (NatTrans.naturality_apply f.hom _ σ).symm

/-- On a chain of maps the values of the homotopy to components are those of the natural
transformation. -/
theorem endApp_componentsUnit {X Y : Kan.{u}} (f : X ⟶ Y) (a b : Fin 2) (hab : a ≤ b)
    (e : SimplexCategoryᵒᵖ) :
    (⟨_, _, endApp (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := discreteComponents.{u})
      componentsUnit a b hab (constSimplex f e)⟩ : Σ X Y : Kan.{u}, (sHom X Y).obj e) =
    ⟨_, _, constSimplex ((transformationFunctor componentsNatTrans).map
      (X := (a, X)) (Y := (b, Y)) (homOfLE hab, f)) e⟩ := by
  match a, b, hab with
  | 0, 0, _ =>
    refine congrArg (fun q => (⟨_, _, q⟩ : Σ X Y : Kan.{u}, (sHom X Y).obj e)) ?_
    exact congrArg (fun f => constSimplex f e) (Category.id_comp f).symm
  | 0, 1, _ =>
    refine congrArg (fun q => (⟨_, _, q⟩ : Σ X Y : Kan.{u}, (sHom X Y).obj e)) ?_
    refine (sHomComp_constSimplex _ _ e).trans (congrArg (fun f => constSimplex f e) ?_)
    exact componentsNatTrans.naturality f
  | 1, 0, h => exact absurd h (by decide)
  | 1, 1, _ =>
    refine congrArg (fun q => (⟨_, _, q⟩ : Σ X Y : Kan.{u}, (sHom X Y).obj e)) ?_
    change constSimplex (discreteKanComplex.map (vertexComponents (constSimplex f e))) e =
      constSimplex (𝟙 _ ≫ discreteKanComplex.map (componentsFunctor.map f)) e
    refine congrArg (fun g => constSimplex (C := Kan.{u}) g e) ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine congrArg discreteKanComplex.map ?_
    unfold vertexComponents
    rw [map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply]

/-- On chains of maps of Kan complexes the homotopy to components is that of the natural
transformation. -/
theorem ofNerve_componentsTransformation :
    (ofNerve Kan.{u} ▷ Δ[1]) ≫ componentsTransformation =
      nerveHomotopy componentsNatTrans.{u} ≫ ofNerve Kan.{u} := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨x, t⟩ := p
  let y : ComposableArrows Kan.{u} d.unop.len := x
  let τ := stdSimplex.asOrderHom t
  let z : ULift.{u} (Fin (d.unop.len + 1)) ⥤ Kan.{u} :=
    down.{u} _ ⋙ (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' y ⋙
      transformationFunctor componentsNatTrans
  change componentsTransformation.app d (ofOrderFunctor (down.{u} _ ⋙ y), t) = ofOrderFunctor z
  change (transformationDiagram (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u})
    (F₁ := discreteComponents.{u}) componentsUnit isNatural_componentsUnit
    (ofOrderFunctor (down.{u} _ ⋙ y)) τ).toFunctor = ofOrderFunctor z
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  have hle := Chains.le_of_chain (show (Chains i.as j.as).obj e from s)
  exact endApp_componentsUnit (y.map (homOfLE hle)) (τ i.as.down) (τ j.as.down)
    (τ.monotone hle) e

/-- The unit whiskered with components is the inverse of the counit, restricted. -/
theorem componentsTransformation_comp_componentsMap :
    componentsTransformation ≫ componentsMap.{u} =
      (componentsMap ▷ Δ[1]) ≫ nerveHomotopy componentsConstantIso.inv := by
  refine cylinder_hom_ext (Y := (nerve (Type u) : SSet.{u + 1})) ?_ ?_ fun x => ?_
  · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ componentsMap)
      ι₀_componentsTransformation).trans (Category.id_comp _))).trans (Eq.symm ?_)
    exact (ι₀_comp_assoc componentsMap _).trans
      ((congrArg (componentsMap ≫ ·) (ι₀_nerveHomotopy componentsConstantIso.inv)).trans
        (Category.comp_id _))
  · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ componentsMap)
      ι₁_componentsTransformation).trans (Category.assoc _ _ _))).trans (Eq.symm ?_)
    exact (ι₁_comp_assoc componentsMap _).trans
      ((congrArg (componentsMap ≫ ·) (ι₁_nerveHomotopy componentsConstantIso.inv)).trans
        (congrArg (componentsMap ≫ ·) discreteMap_comp_componentsMap.symm))
  · let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} := x
    have hid : SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) = stdSimplex.objMk₁ 1 := by
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    refine Eq.trans (congrArg (componentsMap.app (op ⦋1⦌)) ((congrArg
      (fun t => componentsTransformation.app (op ⦋1⦌)
        (((SimplicialNerve Kan.{u}).σ 0 x), t)) hid).trans
        (transformation_app_edge _ _ S))) ?_
    refine (toNerveApp_ofOrderFunctor isConstantOnEdges_componentsFunctor 1 _).trans ?_
    refine Eq.trans ?_ (Eq.trans ((component_nerveHomotopy componentsConstantIso.inv
      (componentsFunctor.obj (S.obj ⟨⟨0⟩⟩))).symm.trans (TwoCells.component_eq_app _ _)) ?_)
    · refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      ext c
      induction c using π₀.rec with
      | mk a => exact congrArg π₀.mk (NerveComponents.comp_vertex a)
    · refine congrArg (fun q => (nerveHomotopy componentsConstantIso.inv).app (op ⦋1⦌) q) ?_
      refine Prod.ext ?_ rfl
      refine Eq.trans ?_ (NatTrans.naturality_apply componentsMap (SimplexCategory.σ 0).op x).symm
      exact congrArg₂ (fun φ q => (nerve (Type u) : SSet.{u + 1}).map φ q)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
        (ComposableArrows.ext₀ rfl)

/-- Connected components are left adjoint to the discrete embedding of sets in spaces. -/
def componentsAdjunction : Adjunction componentsQCat.{u} discreteQCat.{u} where
  unit := componentsTransformation
  counit := nerveHomotopy componentsConstantIso.hom
  ι₀_unit := ι₀_componentsTransformation
  ι₁_unit := ι₁_componentsTransformation
  ι₀_counit := (ι₀_nerveHomotopy _).trans discreteMap_comp_componentsMap.symm
  ι₁_counit := (ι₁_nerveHomotopy _).trans rfl
  left_triangle := by
    refine ⟨componentsMap ▷ Δ[2] ≫
      nervePrism componentsConstantIso.inv componentsConstantIso.hom,
      ?_, ?_, ?_⟩
    · refine (whisker_exchange_assoc _ _ _).trans ?_
      exact (congrArg (componentsMap ▷ Δ[1] ≫ ·) (δ_two_nervePrism _ _)).trans
        componentsTransformation_comp_componentsMap.symm
    · refine (whisker_exchange_assoc _ _ _).trans ?_
      exact congrArg (componentsMap ▷ Δ[1] ≫ ·) (δ_zero_nervePrism _ _)
    · refine (whisker_exchange_assoc _ _ _).trans ?_
      refine (congrArg (componentsMap ▷ Δ[1] ≫ ·) ((δ_one_nervePrism _ _).trans
        ((congrArg nerveHomotopy componentsConstantIso.inv_hom_id).trans
          (nerveHomotopy_id _)))).trans ?_
      refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
      exact Category.comp_id _
  right_triangle := by
    have hr : Functor.whiskerLeft discreteKanComplex componentsNatTrans.{u} ≫
        Functor.whiskerRight componentsConstantIso.hom discreteKanComplex =
          𝟙 discreteKanComplex := by
      ext T n t
      rfl
    refine ⟨nervePrism (Functor.whiskerLeft discreteKanComplex componentsNatTrans)
      (Functor.whiskerRight componentsConstantIso.hom discreteKanComplex) ≫ ofNerve Kan.{u},
      ?_, ?_, ?_⟩
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ofNerve Kan) (δ_two_nervePrism _ _)).trans ?_)
      refine (congrArg (· ≫ ofNerve Kan)
        (whiskerRight_nerveMap_comp_nerveHomotopy discreteKanComplex componentsNatTrans).symm).trans
          ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (nerveMap discreteKanComplex ▷ Δ[1] ≫ ·)
        ofNerve_componentsTransformation.symm).trans ?_
      exact (comp_whiskerRight_assoc _ _ _ _).symm
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ofNerve Kan) (δ_zero_nervePrism _ _)).trans ?_)
      refine (congrArg (· ≫ ofNerve Kan)
        (nerveHomotopy_comp_nerveMap_eq_whiskerRight componentsConstantIso.hom
          discreteKanComplex).symm).trans ?_
      exact Category.assoc _ _ _
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ofNerve Kan) ((δ_one_nervePrism _ _).trans
          ((congrArg nerveHomotopy hr).trans (nerveHomotopy_id _)))).trans ?_)
      exact Category.assoc _ _ _

end InfinityCat

end
