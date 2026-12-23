import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.InfinityCat.NerveSections

/-!
# Maps out of nerves as functors to homotopy categories

A map out of the nerve of a category gives a functor from the category to the homotopy category,
compatibly with composition on both sides.  The nerve of a category times an interval is the
cylinder on the nerve, so homotopies between maps out of a nerve give functors on the product.

## Main definitions and results

* `InfinityCat.nerveHoFunctor φ`: the functor.
* `InfinityCat.nerveHoFunctor_comp`, `InfinityCat.comp_nerveHoFunctor`: compatibility.
* `InfinityCat.nerveCylinderIso`: the cylinder, with its ends and components.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace InfinityCat

variable {J : Type u} [Category.{v} J] {X Y : SSet.{max u v}}

/-- The functor to the homotopy category that is given by a map out of a nerve. -/
def nerveHoFunctor (φ : nerve J ⟶ X) : J ⥤ ((truncation 2).obj X).HomotopyCategory where
  obj j := HomotopyCategory.mk (φ.app _ (nerveEquiv.symm j))
  map f := HomotopyCategory.homMk ((nerve.edgeMk f).map φ).toTruncated
  map_id j := by
    refine Eq.trans ?_ (HomotopyCategory.homMk_id (V := (truncation 2).obj X) _)
    refine congrArg HomotopyCategory.homMk ?_
    exact congrArg Edge.toTruncated ((congrArg (Edge.map · φ) (nerve.edgeMk_id j)).trans
      (Edge.map_id _ φ))
  map_comp f g := (HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map φ).toTruncated).symm

/-- Classes of equal edges agree, their ends being identified. -/
theorem homMk_congr {X : SSet.{w}} {a b a' b' : X _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (ha : a = a') (hb : b' = b) (h : e.edge = e'.edge) :
    HomotopyCategory.homMk e.toTruncated =
      eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj X)) ha) ≫
        HomotopyCategory.homMk e'.toTruncated ≫
          eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj X)) hb) := by
  subst ha hb
  obtain rfl := Edge.ext h
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The image of the class of an arrow is the class under the composite. -/
theorem map_nerveHoFunctor_map (φ : nerve J ⟶ X) (g : X ⟶ Y) {i j : J} (f : i ⟶ j) :
    (mapHo g).map ((nerveHoFunctor φ).map f) = (nerveHoFunctor (φ ≫ g)).map f :=
  Truncated.mapHomotopyCategory_homMk _ _

/-- Following a map after it. -/
theorem nerveHoFunctor_comp (φ : nerve J ⟶ X) (g : X ⟶ Y) :
    nerveHoFunctor φ ⋙ mapHo g = nerveHoFunctor (φ ≫ g) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Truncated.mapHomotopyCategory_homMk _ _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Restricting along a functor before it. -/
theorem comp_nerveHoFunctor {K : Type w} [Category.{w} K] {J : Type w} [Category.{w} J]
    {X : SSet.{w}} (F : K ⥤ J) (φ : nerve J ⟶ X) :
    F ⋙ nerveHoFunctor φ = nerveHoFunctor (nerveMap F ≫ φ) := by
  have h₀ : ∀ i, (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm i) = nerveEquiv.symm (F.obj i) :=
    fun i => ComposableArrows.ext₀ rfl
  refine CategoryTheory.Functor.ext
    (fun i => congrArg (fun v : (nerve J) _⦋0⦌ =>
      HomotopyCategory.mk (V := (truncation 2).obj X) (φ.app (op ⦋0⦌) v)) (h₀ i).symm)
    fun i j f => ?_
  exact homMk_congr ((nerve.edgeMk (F.map f)).map φ) ((nerve.edgeMk f).map (nerveMap F ≫ φ))
    (congrArg (fun v : (nerve J) _⦋0⦌ => φ.app (op ⦋0⦌) v) (h₀ i).symm)
    (congrArg (fun v : (nerve J) _⦋0⦌ => φ.app (op ⦋0⦌) v) (h₀ j))
    (congrArg (fun v : (nerve J) _⦋1⦌ => φ.app (op ⦋1⦌) v) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- A map over the nerve of a category gives a functor over it. -/
theorem nerveHoFunctor_comp_indexFunctor {K : Type w} [Category.{w} K] {D : Type w}
    [Category.{w} D] {X : SSet.{w}} {φ : nerve K ⟶ X} {p : X ⟶ nerve D} {F : K ⥤ D}
    (h : φ ≫ p = nerveMap F) : nerveHoFunctor φ ⋙ indexFunctor p = F := by
  have h₀ : ∀ i, p.app (op ⦋0⦌) (φ.app (op ⦋0⦌) (nerveEquiv.symm i)) =
      nerveEquiv.symm (F.obj i) := fun i =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _).trans (ComposableArrows.ext₀ rfl)
  refine CategoryTheory.Functor.ext
    (fun i => (congrArg nerveEquiv (h₀ i)).trans (nerveEquiv.apply_symm_apply _)) fun i j f => ?_
  refine (indexFunctor_map p ((nerve.edgeMk f).map φ)).trans ?_
  exact ((Arrow.mk_eq_mk_iff _ _).1 (ComposableArrows.arrowEquiv.symm.injective
    ((mk₁_arrowBelow p ((nerve.edgeMk f).map φ)).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h _) _).trans
        (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (F.map f)) rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm))))).2.2

/-- An edge over an arrow gives an arrow over it, strongly cocartesian for a coCartesian edge. -/
theorem isStronglyCocartesian_nerveHoFunctor_map {K : Type w} [Category.{w} K] {D : Type w}
    [Category.{w} D] {X : SSet.{w}} [Quasicategory X] {φ : nerve K ⟶ X} {p : X ⟶ nerve D}
    {F : K ⥤ D} (h : φ ≫ p = nerveMap F) {i j : K} (f : i ⟶ j)
    (hf : IsCoCartesianEdge p (φ.app _ (ComposableArrows.mk₁ f))) :
    (indexFunctor p).IsStronglyCocartesian (F.map f) ((nerveHoFunctor φ).map f) :=
  IsCoCartesianEdge.isStronglyCocartesian_homMk hf _
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h _) _).trans
      (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (F.map f)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))

section Cylinder

variable (C : Type w) [Category.{w} C]

/-- The nerve of a category times an interval is the cylinder on the nerve. -/
def nerveCylinderIso : nerve (C × ULift.{w} (Fin 2)) ≅ nerve C ⊗ (Δ[1] : SSet.{w}) :=
  nerveProdIso C (ULift.{w} (Fin 2)) ≪≫
    MonoidalCategory.whiskerLeftIso (nerve C) (stdSimplex.isoNerve 1).symm

/-- The start of the cylinder. -/
theorem nerveMap_sectL_zero_nerveCylinderIso :
    nerveMap (CategoryTheory.Prod.sectL C (ULift.up.{w} (0 : Fin 2))) ≫ (nerveCylinderIso C).hom =
      (ι₀ : nerve C ⟶ nerve C ⊗ Δ[1]) :=
  CartesianMonoidalCategory.hom_ext _ _ rfl
    (by ext d x; exact SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- The end of the cylinder. -/
theorem nerveMap_sectL_one_nerveCylinderIso :
    nerveMap (CategoryTheory.Prod.sectL C (ULift.up.{w} (1 : Fin 2))) ≫ (nerveCylinderIso C).hom =
      (ι₁ : nerve C ⟶ nerve C ⊗ Δ[1]) :=
  CartesianMonoidalCategory.hom_ext _ _ rfl
    (by ext d x; exact SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- The arrow along the interval at an object. -/
abbrev cylinderArrow (x : C) :
    ((x, ULift.up 0) : C × ULift.{w} (Fin 2)) ⟶ (x, ULift.up 1) :=
  (𝟙 x, homOfLE (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))

/-- The ends of the interval are joined. -/
def cylinderTrans : CategoryTheory.Prod.sectL C (ULift.up.{w} (0 : Fin 2)) ⟶
    CategoryTheory.Prod.sectL C (ULift.up.{w} (1 : Fin 2)) where
  app x := cylinderArrow C x
  naturality _ _ f := Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm) rfl

variable {C}

/-- The arrows along the interval are the components. -/
theorem app_nerveCylinderIso_cylinderArrow {X : SSet.{w}} (G : nerve C ⊗ Δ[1] ⟶ X) (x : C) :
    ((nerveCylinderIso C).hom ≫ G).app (op ⦋1⦌) (ComposableArrows.mk₁ (cylinderArrow C x)) =
      SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ G) := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (G.app _) (Prod.ext ?_ ?_)
  · exact (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

end Cylinder

end InfinityCat
