import Canon.Bridge.Proofs.InfinityCat.Presheaves.StrictPointsTriangle
import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.SpaceElements.LastStage

/-!
# The elements of a diagram of spaces as arrows from the point

Let `σ` be a coherent diagram of spaces on a finite linear order whose elements are marked `0` or
`1`, monotonically.  An element of `σ` sends the last stage marked `0` of a path to a point of the
value of `σ` at the end of the path.  These points are the maps of a coherent diagram that has the
point in place of the values at the elements marked `0`.  So the elements of a diagram of spaces
carry a family of arrows from the point to the values of the diagram.

## Main definitions and results

* `InfinityCat.SpaceElements.functor`: the coherent diagram of an element.
* `InfinityCat.SpaceElements.pointFamily`: the family of arrows.
* `InfinityCat.SpaceElements.ι₀_pointFamily`, `InfinityCat.SpaceElements.ι₁_pointFamily`: its ends.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open InfinityCat.DiscretePoints (ptKan)

noncomputable section

namespace InfinityCat.SpaceElements

/-- The point at the value of a map of spaces is the composite of the point with the map. -/
theorem pointSimplex_act
    {X Y : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})}
    {d : SimplexCategoryᵒᵖ} (x : X.obj.obj d) (f : (sHom X Y).obj d) :
    (show (sHom ptKan Y).obj d from
      pointSimplex (Z := ptKan.obj) ((evalMap X.obj Y.obj).app d (x, f))) =
      sComp (X := ptKan) (show (sHom ptKan X).obj d from pointSimplex (Z := ptKan.obj) x) f := by
  refine Functor.functorHom_ext fun c θ => ?_
  ext z
  change Y.obj.map θ (f.app d (𝟙 d) x) = f.app c θ (X.obj.map θ x)
  refine (ConcreteCategory.congr_hom (f.naturality θ (𝟙 d)) x).symm.trans ?_
  change f.app c (𝟙 d ≫ θ) (X.obj.map θ x) = _
  rw [Category.id_comp]

variable {J K : Type u} [LinearOrder J] [LinearOrder K] [Finite J] [Finite K]
  {σ : EnrichedFunctor SSet.{u} (SimplicialThickening J)
    (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}))}
  (c : ElementCone kanForget σ) (t : J →o Fin 2)

/-- The points of an element at the last stages of a chain of paths. -/
def stagePoint {a b : J} (ha : t a = 0) {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) :
    (sHom ptKan (σ.obj ⟨b⟩)).obj d :=
  pointSimplex (Z := ptKan.obj) ((c.diagram ⟨b⟩).app d (lastStages t ha v))

/-- The coherent diagram that is the point where the mark is `0`, with the points of an element as
maps. -/
def diagram : Diagram fun a => BottomTransfer.bottomObj ptKan (t a) (σ.obj ⟨a⟩) where
  app a b d v := (BottomTransfer.self ptKan).bottomApp (t a) (t b)
    (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
    (fun ha _ _ => stagePoint c t ha v) fun _ _ => (σ.map ⟨a⟩ ⟨b⟩).app d v
  app_map a b d d' θ v := by
    refine (BottomTransfer.self ptKan).bottomApp_map (t a) (t b) _ θ _ _ _ _ (fun ha hb i => ?_)
      fun _ _ => NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ v
    refine Eq.trans ?_ (pointSimplex_map (Z := ptKan.obj) θ _).symm
    exact congrArg (pointSimplex (Z := ptKan.obj))
      (NatTrans.naturality_apply (c.diagram ⟨b⟩) θ (lastStages t ha v))
  app_id a d := (BottomTransfer.self ptKan).bottomApp_id _ _ _ fun _ _ => map_app_id _ _ _
  app_comp a e b d v w := by
    refine (BottomTransfer.self ptKan).bottomApp_comp _ _ _
      (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
      (t.monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)))
      _ _ _ _ _ _ (fun ha he hb i => ?_) (fun ha he hb i => ?_) fun _ _ _ => map_app_comp _ _ _
    · unfold stagePoint
      rw [lastStages_comp_left t ha he]
    · unfold stagePoint
      rw [lastStages_comp_right t ha he]
      refine Eq.trans (congrArg (pointSimplex (Z := ptKan.obj)) ?_) (pointSimplex_act _ _)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (c.diagram_act ⟨e⟩ ⟨b⟩) d)
        (show (nerve (Stage ⟨e⟩) ⊗ Chains e b : SSet.{u}).obj d from (lastStages t ha v, w))

/-- The simplicial functor that is the point where the mark is `0`, with the points of an element
as maps. -/
def functor : EnrichedFunctor SSet.{u} (SimplicialThickening J)
    (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) :=
  (diagram c t).toFunctor

/-- The value of the functor on a chain of paths, with its source and target. -/
theorem functor_sigma (a b : J) (h : t a ≤ t b) {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) :
    (⟨(functor c t).obj ⟨a⟩, (functor c t).obj ⟨b⟩, ((functor c t).map ⟨a⟩ ⟨b⟩).app d v⟩ :
        Σ X Y : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}),
          (sHom X Y).obj d) =
      ⟨_, _, (BottomTransfer.self ptKan).bottomApp (t a) (t b) h (fun ha _ _ => stagePoint c t ha v)
        fun _ _ => (σ.map ⟨a⟩ ⟨b⟩).app d v⟩ :=
  rfl

/-- The functor of a restricted element is the restricted functor. -/
theorem functor_comap (f : K →o J) :
    functor (c.map f) (t.comp f) = (SimplicialThickening.functor f).comp SSet (functor c t) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun X Y => ?_)
  refine (Category.comp_id _).trans ?_
  ext d v
  change (BottomTransfer.self ptKan).bottomApp (t (f X.as)) (t (f Y.as)) _ _ _ =
    (BottomTransfer.self ptKan).bottomApp (t (f X.as)) (t (f Y.as)) _ _ _
  congr 1
  funext ha hb i
  exact congrArg (fun s => pointSimplex (Z := ptKan.obj) ((c.diagram ⟨f Y.as⟩).app d s))
    (lastStages_push t f ha v).symm

variable {B : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj B ⟶ infinityCategoryOfSpaces.{u})

/-- The points of the elements of a diagram of spaces, as a family of arrows from the point to the
values. -/
def pointFamily :
    SSet.uliftFunctor.{u + 1, u}.obj (spaceElements p) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u} where
  app d := ↾fun x => functor x.1.down.2 (thr (snd (SSet.uliftFunctor.{u + 1, u}.obj
    (spaceElements p)) Δ[1]) x)
  naturality d d' θ := by
    ext x
    have key : ∀ {σ σ' : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d'.unop.len + 1))))
        (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}))}
        (c : ElementCone kanForget σ) (c' : ElementCone kanForget σ') {t t'}, σ = σ' → HEq c c' →
          t = t' → functor c t = functor c' t' := by
      rintro σ _ c c' t _ rfl hc rfl
      rw [eq_of_heq hc]
    exact (key _ _ (NatTrans.naturality_apply p θ ⟨x.1.down.1⟩) (eqRec_heq _ _)
      (thr_map _ θ x)).trans (functor_comap x.1.down.2 _ θ.unop.toOrderHom.uliftMap)

/-- The family is constant at the point over `0`. -/
theorem pointFamily_app_of_zero {d : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{u + 1, u}.obj (spaceElements p) ⊗ Δ[1] : SSet.{u + 1}).obj d)
    (hx : ∀ a, thr.{u, u + 1} (snd (SSet.uliftFunctor.{u + 1, u}.obj (spaceElements p)) Δ[1]) x a =
      0) :
    (pointFamily p).app d x = infinityCategoryOfSpaces.map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (CoherentNerve.vertexOf ptKan) := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine (functor_sigma x.1.down.2 _ i j ((thr _ x).monotone (SimplicialThickening.Path.le
    ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  refine ((BottomTransfer.self ptKan).sigma_bottomApp_zero (hx _) (hx _) _ _ _).trans ?_
  exact (vertexOf_sigma ptKan _ _
    (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).symm

/-- The family is the given diagram over `1`. -/
theorem pointFamily_app_of_one {d : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{u + 1, u}.obj (spaceElements p) ⊗ Δ[1] : SSet.{u + 1}).obj d)
    (hx : ∀ a, thr.{u, u + 1} (snd (SSet.uliftFunctor.{u + 1, u}.obj (spaceElements p)) Δ[1]) x a =
      1) :
    (pointFamily p).app d x = p.app d ⟨x.1.down.1⟩ := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine (functor_sigma x.1.down.2 _ i j ((thr _ x).monotone (SimplicialThickening.Path.le
    ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  exact (BottomTransfer.self ptKan).sigma_bottomApp_one (hx _) (hx _) _ _ _

/-- The family starts at the point. -/
theorem ι₀_pointFamily : ι₀ ≫ pointFamily p = SSet.const kanComplexNerve.point := by
  ext d x
  refine (pointFamily_app_of_zero p (ι₀.app d x) fun _ => rfl).trans ?_
  exact congrArg _ (CoherentNerve.eq_vertexOf_obj kanComplexNerve.point).symm

/-- The family ends at the given diagram. -/
theorem ι₁_pointFamily :
    ι₁ ≫ pointFamily p = SSet.uliftFunctor.{u + 1, u}.map (spaceElements.proj p) ≫ p := by
  ext d x
  exact pointFamily_app_of_one p (ι₁.app d x) fun _ => rfl

end InfinityCat.SpaceElements
