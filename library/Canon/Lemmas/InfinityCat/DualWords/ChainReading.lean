import Canon.Lemmas.InfinityCat.DualWords.SimplexReading
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainSpaces

/-!
# The chains of a monoidal infinity-category, read in words

A reading in `A` of the simplices of a simplicial infinity-category gives a reading of its spaces of
chains over the objects of `Δᵒᵖ`.

## Main definitions

* `Supplements.pointsInverse`: the homotopy category of an infinity-category, from its chains.
* `Supplements.SimplexEvaluation.cellReading`: the reading of chains.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open HigherCat InfinityCat InfinityCat.HomotopyAction InfinityCat.DualWords
open AdditionalLemmas.SegalCompletion (classifyingFunctor)

noncomputable section

namespace Supplements

section Points

variable {C C' : SSet.{u}} [Quasicategory C] [Quasicategory C']
  (hC : IsSegalSpace (classifyingDiagram C)) (hC' : IsSegalSpace (classifyingDiagram C'))

omit [Quasicategory C] in
/-- The functor from the homotopy category to that of the classifying diagram. -/
def readPoints : ((truncation 2).obj C).HomotopyCategory ⥤ HoPoint hC :=
  pointsFunctor hC (constantPoints C)

instance : (readPoints hC).IsEquivalence :=
  isEquivalence_pointsFunctor_constantPoints hC

/-- The homotopy category of the classifying diagram is that of the infinity-category. -/
def pointsInverse : HoPoint hC ⥤ ((truncation 2).obj C).HomotopyCategory :=
  strictInverse (readPoints hC)
    (g := fun z => HomotopyCategory.mk (yonedaEquiv ((homVertexEquiv _ C).symm z.point.1)))
    fun z => congrArg HoPoint.mk (constantPoints_yonedaEquiv 0 z.point)

/-- The identification is natural. -/
theorem map_comp_pointsInverse (φ : C ⟶ C') :
    HoPoint.map (hZ := hC) (hZ' := hC') (classifyingDiagramMap φ) ⋙ pointsInverse hC' =
      pointsInverse hC ⋙ toBaseHo φ := by
  have h : toBaseHo φ ⋙ readPoints hC' = readPoints hC ⋙ HoPoint.map (classifyingDiagramMap φ) :=
    hoFunctor_map_comp_pointsFunctor φ (classifyingDiagramMap φ) (constantPoints_naturality φ)
  have h₁ : pointsInverse hC ⋙ readPoints hC = 𝟭 _ := strictInverse_comp _ _
  have h₂ : readPoints hC' ⋙ pointsInverse hC' = 𝟭 _ := comp_strictInverse _ _ fun c => by
    obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective c
    exact congrArg (HomotopyCategory.mk (V := (truncation 2).obj C'))
      (yonedaEquiv_constantPoints 0 c).symm
  calc
    _ = (pointsInverse hC ⋙ readPoints hC) ⋙
          HoPoint.map (hZ' := hC') (classifyingDiagramMap φ) ⋙ pointsInverse hC' := by
        rw [h₁]
        rfl
    _ = pointsInverse hC ⋙ (toBaseHo φ ⋙ readPoints hC') ⋙ pointsInverse hC' := by
        rw [h]
        rfl
    _ = pointsInverse hC ⋙ toBaseHo φ ⋙ (readPoints hC' ⋙ pointsInverse hC') := rfl
    _ = _ := by
        rw [h₂]
        rfl

end Points

/-- An arrow given by a functor of two variables lies over its value in the base. -/
theorem isHomLift_map_of_comp_eq {C 𝒜 𝒟 : Type*} [Category C] [Category 𝒜] [Category 𝒟]
    {F : C ⥤ 𝒜} {q : 𝒜 ⥤ 𝒟} {B : C ⥤ 𝒟} (h : F ⋙ q = B) {x y : C} (f : x ⟶ y) :
    q.IsHomLift (B.map f) (F.map f) :=
  isHomLift_of_arrowMk_eq (congrArg (fun G : C ⥤ 𝒟 => Arrow.mk (G.map f)) h)

/-- A strongly cocartesian arrow, followed by an identification. -/
theorem isStronglyCocartesian_comp_eqToHom {𝒜 𝒟 : Type*} [Category 𝒜] [Category 𝒟] {q : 𝒜 ⥤ 𝒟}
    {S T : 𝒟} {f : S ⟶ T} {a b c : 𝒜} (φ : a ⟶ b) (h : q.IsStronglyCocartesian f φ) (e : b = c) :
    q.IsStronglyCocartesian f (φ ≫ eqToHom e) := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

namespace SimplexEvaluation

variable {X : SimplicialObject SSet.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  (E : SimplexEvaluation X p) [hX : ∀ k, Quasicategory (X.obj k)]

omit E in
/-- The spaces of chains are Segal spaces. -/
theorem isSegalSpace_chains (k : SimplexCategoryᵒᵖ) : IsSegalSpace ((chains X).obj k) :=
  (isCompleteSegalSpace_chains_row (Φ := X) k).1

omit E in
/-- The homotopy category of the chains is that of the simplices. -/
def chainsInverse (k : SimplexCategoryᵒᵖ) : HoPoint (isSegalSpace_chains (X := X) k) ⥤
    ((truncation 2).obj (X.obj k)).HomotopyCategory :=
  pointsInverse (C := X.obj k) (isSegalSpace_chains (X := X) k)

omit E in
/-- The identification is natural. -/
theorem map_comp_chainsInverse {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    HoPoint.map ((chains X).map θ) ⋙ chainsInverse (X := X) l =
      chainsInverse (X := X) k ⋙ toBaseHo (X.map θ) :=
  map_comp_pointsInverse (C := X.obj k) (C' := X.obj l) _ _ (X.map θ)

omit hX in
/-- The arrows of the functor of two variables in the second variable are strongly cocartesian. -/
theorem isStronglyCocartesian_twoVariables [Quasicategory A] (k : SimplexCategoryᵒᵖ)
    (x : ((truncation 2).obj (X.obj k)).HomotopyCategory) {a b : Under (simplexPoints.{u}.obj k)}
    (ε : a ⟶ b) : (baseFunctor p).IsStronglyCocartesian ((Under.forget _).map ε)
      ((E.twoVariables k).map (Prod.mkHom (𝟙 x) ε)) := by
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective x
  let e : Edge ((E.map k).app (op ⦋0⦌) (v, nerveEquiv.symm a))
      ((E.map k).app (op ⦋0⦌) (v, nerveEquiv.symm b)) :=
    Edge.ofTruncated (((Edge.id v).toTruncated.tensor (nerve.edgeMk ε).toTruncated).map
      ((truncation 2).map (E.map k)))
  have he : p.app _ e.edge = ComposableArrows.mk₁ ((Under.forget _).map ε) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_proj k) (op ⦋1⦌)) _).trans
      (nerveMap_app_mk₁ (Under.forget _) ε)
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p)) (e := e) (E.isCoCartesianEdge k v _) _ he

/-- The functor of two variables that reads chains. -/
def chainVariables (k : SimplexCategoryᵒᵖ) :
    HoPoint (isSegalSpace_chains (X := X) k) × Under (simplexPoints.{u}.obj k) ⥤
      ((truncation 2).obj A).HomotopyCategory :=
  (chainsInverse (X := X) k).prod (𝟭 _) ⋙ E.twoVariables k

/-- It is compatible with the maps of simplices. -/
theorem chainVariables_comp {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (HoPoint.map ((chains X).map θ)).prod (𝟭 _) ⋙ E.chainVariables l =
      (𝟭 _).prod (Under.map (simplexPoints.map θ)) ⋙ E.chainVariables k :=
  prod_comp_eq' (map_comp_chainsInverse θ) (E.twoVariables_comp θ)

/-- It lies over the second variable. -/
theorem chainVariables_base (k : SimplexCategoryᵒᵖ) : E.chainVariables k ⋙ baseFunctor p =
    CategoryTheory.Prod.snd _ _ ⋙ Under.forget _ :=
  congrArg ((chainsInverse (X := X) k).prod (𝟭 _) ⋙ ·)
    (E.twoVariables_base k)

/-- The arrow of the second variable given by a map of simplices. -/
def simplexArrow {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    Under.mk (𝟙 (simplexPoints.{u}.obj k)) ⟶
      (Under.map (simplexPoints.map θ)).obj (Under.mk (𝟙 (simplexPoints.{u}.obj l))) :=
  Under.homMk (simplexPoints.map θ) ((Category.id_comp _).trans (Category.comp_id _).symm)

omit hX E in
/-- Identifications of objects under an object. -/
theorem eqToHom_right {D : Type*} [Category D] {d : D} {a b : Under d} (h : a = b) :
    (eqToHom h).right = eqToHom (congrArg (fun a : Under d => a.right) h) := by
  subst h
  rfl

/-- **The reading of chains.** -/
def cellReading [Quasicategory A] :
    CellReading (isSegalSpace_chains (X := X)) (baseFunctor p) where
  functor k := Prod.sectL _ (Under.mk (𝟙 (simplexPoints.{u}.obj (op ⦋k⦌)))) ⋙
    E.chainVariables (op ⦋k⦌)
  obj_functor k x := CategoryTheory.Functor.congr_obj (E.chainVariables_base (op ⦋k⦌))
    (x, Under.mk (𝟙 (simplexPoints.{u}.obj (op ⦋k⦌))))
  isHomLift_map {k x y} f := isHomLift_map_of_comp_eq (E.chainVariables_base (op ⦋k⦌))
    (Prod.mkHom f (𝟙 (Under.mk (𝟙 (simplexPoints.{u}.obj (op ⦋k⦌))))))
  cut g x := cutMap (E.chainVariables_comp g.op) (simplexArrow g.op) x
  cut_naturality g _ _ f := cutMap_naturality (E.chainVariables_comp g.op) (simplexArrow g.op) f
  isStronglyCocartesian_cut {m n} g x := by
    have e : (E.chainVariables (op ⦋m⦌)).map (Prod.mkHom (𝟙 x) (simplexArrow g.op)) =
        (E.twoVariables (op ⦋m⦌)).map (Prod.mkHom (𝟙 _) (simplexArrow g.op)) :=
      congrArg (fun f => (E.twoVariables (op ⦋m⦌)).map (Prod.mkHom f (simplexArrow g.op)))
        ((chainsInverse (X := X) (op ⦋m⦌)).map_id x)
    have h := E.isStronglyCocartesian_twoVariables (op ⦋m⦌) ((chainsInverse (X := X) _).obj x)
      (simplexArrow g.op)
    exact isStronglyCocartesian_comp_eqToHom _ (e ▸ h) _
  cut_id {m} x h := by
    refine cutMap_id (E.chainVariables_comp (𝟙 (⦋m⦌ : SimplexCategory)).op) ?_ ?_ _ ?_ ?_ h
    · rw [op_id, CategoryTheory.Functor.map_id, HoPoint.map_id]
    · rw [op_id, CategoryTheory.Functor.map_id, Under.mapId_eq]
    · rw [op_id, CategoryTheory.Functor.map_id, Under.mapId_eq]
      rfl
    · ext
      rw [eqToHom_right]
      rfl
  cut_comp {l m n} g k x h := by
    refine cutMap_comp (E.chainVariables_comp g.op) (E.chainVariables_comp k.op)
      (E.chainVariables_comp (k ≫ g).op) ?_ ?_ _ _ _ ?_ ?_ h
    · rw [op_comp, CategoryTheory.Functor.map_comp, HoPoint.map_comp]
    · rw [op_comp, CategoryTheory.Functor.map_comp, Under.mapComp_eq]
    · rw [op_comp, CategoryTheory.Functor.map_comp, Under.mapComp_eq]
      rfl
    · ext
      rw [Under.comp_right, Under.comp_right, eqToHom_right]
      rfl

end SimplexEvaluation

end Supplements

end
