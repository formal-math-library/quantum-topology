import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# Universal morphisms to a simplicial functor

Let `G` be a simplicial functor.  A morphism `η : Y ⟶ G X` is universal when `g ↦ η ≫ G g` is
bijective on the simplices of all mapping objects out of `X`.  When every object has a universal
morphism, these make up a simplicial left adjoint of `G`, so on the coherent nerves of categories
with Kan mapping objects the edge of a universal morphism is a universal arrow.

## Main definitions and results

* `CoherentNerve.IsUniversalHom G η`: universality.
* `CoherentNerve.exists_isUniversalArrow_of_isUniversalHom`: the universal arrow.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet

noncomputable section

namespace CoherentNerve

variable {A B : Type u} [Category.{v} A] [SimplicialCategory A] [Category.{v} B]
  [SimplicialCategory B] (G : EnrichedFunctor SSet.{v} A B)

/-- Composition with `η` after `G` is bijective on all simplices of mapping objects. -/
def IsUniversalHom {Y : B} {X : A} (η : Y ⟶ G.obj X) : Prop :=
  ∀ (Z : A) (d : SimplexCategoryᵒᵖ),
    Function.Bijective fun g : (sHom X Z).obj d => sComp (constSimplex η d) ((G.map X Z).app d g)

section LeftAdjoint

variable (o : B → A) (η : ∀ Y : B, Y ⟶ G.obj (o Y)) (hη : ∀ Y, IsUniversalHom G (η Y))

/-- The transpose of a simplex. -/
def universalLift (Y : B) (Z : A) (d : SimplexCategoryᵒᵖ) (b : (sHom Y (G.obj Z)).obj d) :
    (sHom (o Y) Z).obj d :=
  Classical.choose ((hη Y Z d).2 b)

theorem universalLift_spec (Y : B) (Z : A) (d : SimplexCategoryᵒᵖ)
    (b : (sHom Y (G.obj Z)).obj d) :
    sComp (constSimplex (η Y) d) ((G.map (o Y) Z).app d (universalLift G o η hη Y Z d b)) = b :=
  Classical.choose_spec ((hη Y Z d).2 b)

/-- The simplicial left adjoint given by universal morphisms. -/
def universalFunctor : EnrichedFunctor SSet.{v} B A where
  obj := o
  map Y Y' :=
    { app := fun d => ↾fun b =>
        universalLift G o η hη Y (o Y') d (sComp b (constSimplex (η Y') d))
      naturality := fun d d' θ => by
        ext b
        refine (hη Y (o Y') d').1 ?_
        refine (universalLift_spec G o η hη Y (o Y') d' _).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => sComp (constSimplex (η Y) d') z)
          (NatTrans.naturality_apply (G.map (o Y) (o Y')) θ _)).symm
        refine Eq.trans ?_ ((sComp_map θ _ _).trans
          (congrArg (fun z => sComp z _) (map_constSimplex (η Y) θ)))
        exact ((congrArg ((sHom Y (G.obj (o Y'))).map θ)
          (universalLift_spec G o η hη Y (o Y') d _)).trans ((sComp_map θ _ _).trans
            (congrArg (sComp _) (map_constSimplex (η Y') θ)))).symm }
  map_id Y := by
    ext d ⟨⟩
    refine (hη Y (o Y) d).1 ((universalLift_spec G o η hη Y (o Y) d _).trans ?_)
    refine ((sId_comp _).trans (Eq.trans (sComp_id _).symm ?_))
    exact congrArg (sComp _) (congrArg (fun φ => φ.app d PUnit.unit) (G.map_id (o Y))).symm
  map_comp Y Y' Y'' := by
    ext d ⟨b, b'⟩
    refine (hη Y (o Y'') d).1 ((universalLift_spec G o η hη Y (o Y'') d _).trans ?_)
    change sComp (sComp b b') (constSimplex (η Y'') d) = sComp (constSimplex (η Y) d)
      ((G.map (o Y) (o Y'')).app d
        (sComp (universalLift G o η hη Y (o Y') d (sComp b (constSimplex (η Y') d)))
          (universalLift G o η hη Y' (o Y'') d (sComp b' (constSimplex (η Y'') d)))))
    rw [map_app_sComp, ← sComp_assoc, universalLift_spec, sComp_assoc b, sComp_assoc b,
      universalLift_spec]

theorem universalFunctor_spec (Y Y' : B) (d : SimplexCategoryᵒᵖ) (b : (sHom Y Y').obj d) :
    sComp (constSimplex (η Y) d)
        ((G.map (o Y) (o Y')).app d (((universalFunctor G o η hη).map Y Y').app d b)) =
      sComp b (constSimplex (η Y') d) :=
  universalLift_spec G o η hη Y (o Y') d _

/-- The transpose of the identity. -/
def universalCounit (X : A) : o (G.obj X) ⟶ X :=
  (homEquiv' _ _).symm (universalLift G o η hη (G.obj X) X (op ⦋0⦌) (sId (G.obj X) (op ⦋0⦌)))

theorem universalCounit_spec (X : A) (d : SimplexCategoryᵒᵖ) :
    sComp (constSimplex (η (G.obj X)) d)
        ((G.map (o (G.obj X)) X).app d (constSimplex (universalCounit G o η hη X) d)) =
      sId (G.obj X) d := by
  have h : (G.map (o (G.obj X)) X).app (op ⦋0⦌)
      (homEquiv' _ _ (universalCounit G o η hη X)) = (G.map (o (G.obj X)) X).app (op ⦋0⦌)
        (universalLift G o η hη (G.obj X) X (op ⦋0⦌) (sId (G.obj X) (op ⦋0⦌))) :=
    congrArg _ (Equiv.apply_symm_apply _ _)
  rw [← constSimplex_id, ← map_constSimplex (𝟙 (G.obj X)) (d := op ⦋0⦌)
      (d.unop.const ⦋0⦌ 0).op, ← map_constSimplex (η (G.obj X)) (d := op ⦋0⦌)
      (d.unop.const ⦋0⦌ 0).op, ← map_constSimplex (universalCounit G o η hη X) (d := op ⦋0⦌)
      (d.unop.const ⦋0⦌ 0).op, NatTrans.naturality_apply, ← sComp_map]
  refine congrArg ((sHom _ _).map _) ?_
  rw [constSimplex_zero (universalCounit G o η hη X), h, universalLift_spec, constSimplex_id]

end LeftAdjoint

variable [∀ X X' : A, KanComplex (sHom X X')] [∀ Y Y' : B, KanComplex (sHom Y Y')]

/-- **A universal morphism is a universal arrow of the coherent nerves**, when all objects have
universal morphisms. -/
theorem exists_isUniversalArrow_of_isUniversalHom
    (hall : ∀ Y : B, ∃ (X : A) (η : Y ⟶ G.obj X), IsUniversalHom G η)
    {Y : B} {X : A} (η₀ : Y ⟶ G.obj X) (h₀ : IsUniversalHom G η₀) :
    ∃ e : Edge (vertexOf Y) ((mapOfEnriched G).app _ (vertexOf X)),
      e.edge = (ofNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁ η₀) ∧
        InfinityCat.IsUniversalArrow (mapOfEnriched G) e := by
  classical
  have hch : ∀ Y' : B, ∃ (X' : A) (η : Y' ⟶ G.obj X'), IsUniversalHom G η ∧
      ∀ h : Y' = Y, X' = X ∧ HEq η η₀ := by
    intro Y'
    by_cases h : Y' = Y
    · subst h
      exact ⟨X, η₀, h₀, fun _ => ⟨rfl, HEq.rfl⟩⟩
    · obtain ⟨X', η, hη⟩ := hall Y'
      exact ⟨X', η, hη, fun h' => absurd h' h⟩
  choose o η hη hsel using hch
  let L := universalFunctor G o η hη
  let ε := universalCounit G o η hη
  have hunit : IsNatural (F₀ := EnrichedFunctor.id SSet.{v} B) (F₁ := L.comp SSet G) η :=
    fun Y Y' d b => universalFunctor_spec G o η hη Y Y' d b
  have hcounit : IsNatural (F₀ := G.comp SSet L) (F₁ := EnrichedFunctor.id SSet.{v} A) ε := by
    intro Z Z' d g
    refine (hη (G.obj Z) Z' d).1 ?_
    refine ((congrArg (sComp _) (map_app_sComp G (constSimplex (ε Z) d) g)).trans
      ((sComp_assoc _ _ _).symm.trans ((congrArg (fun z => sComp z _)
        (universalCounit_spec G o η hη Z d)).trans (sId_comp _)))).trans ?_
    exact (((congrArg (sComp _) (map_app_sComp G ((L.map _ _).app d ((G.map Z Z').app d g))
      (constSimplex (ε Z') d))).trans ((sComp_assoc _ _ _).symm.trans
        ((congrArg (fun z => sComp z _) (universalFunctor_spec G o η hη (G.obj Z) (G.obj Z') d
          ((G.map Z Z').app d g))).trans ((sComp_assoc _ _ _).trans ((congrArg (sComp _)
            (universalCounit_spec G o η hη Z' d)).trans (sComp_id _))))))).symm
  have hl : ∀ Y' : B, (underlying L).map (η Y') ≫ ε (L.obj Y') = 𝟙 _ := by
    intro Y'
    refine (homEquiv' _ _).injective
      ((constSimplex_zero _).symm.trans (Eq.trans ?_ (constSimplex_zero _)))
    refine (sComp_constSimplex _ _ _).symm.trans ((hη Y' (o Y') (op ⦋0⦌)).1 ?_)
    refine (congrArg (sComp _) (map_app_sComp G _ _)).trans ((sComp_assoc _ _ _).symm.trans ?_)
    refine (congrArg (fun z => sComp z _) ((congrArg (fun w => sComp _ ((G.map _ _).app _ w))
      (map_app_constSimplex L (η Y') _).symm).trans
        (universalFunctor_spec G o η hη Y' (G.obj (o Y')) _ _))).trans ((sComp_assoc _ _ _).trans
          ((congrArg (sComp _) (universalCounit_spec G o η hη (o Y') _)).trans
            ((sComp_id _).trans ?_)))
    refine (sComp_id _).symm.trans (congrArg (sComp _) ?_)
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) PUnit.unit) (G.map_id (o Y'))).symm.trans
      (congrArg ((G.map _ _).app _) (constSimplex_id (o Y') _).symm)
  have hr : ∀ Z : A, η (G.obj Z) ≫ (underlying G).map (ε Z) = 𝟙 _ := by
    intro Z
    refine (homEquiv' _ _).injective
      ((constSimplex_zero _).symm.trans (Eq.trans ?_ (constSimplex_zero _)))
    refine (sComp_constSimplex _ _ _).symm.trans
      ((congrArg (sComp _) (map_app_constSimplex G (ε Z) _).symm).trans ?_)
    exact (universalCounit_spec G o η hη Z (op ⦋0⦌)).trans (constSimplex_id _ _).symm
  obtain ⟨adj, hadj⟩ := exists_adjunction_unit L G η hunit ε hcounit hl hr
  obtain ⟨-, -, he⟩ := InfinityCat.Adjunction.isUnitTransformation adj
  obtain ⟨hX, hη₀⟩ := hsel Y rfl
  obtain ⟨e, hee, hu⟩ := he (vertexOf Y)
  have hedge : e.edge = (ofNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁ (η Y)) := by
    refine hee.trans ?_
    rw [hadj]
    refine Eq.trans ?_ (transformation_app_edge (F₀ := EnrichedFunctor.id SSet.{v} B)
      (F₁ := L.comp SSet G) η hunit (vertexOf Y))
    refine congrArg ((transformation (F₀ := EnrichedFunctor.id SSet.{v} B) (F₁ := L.comp SSet G) η
      hunit).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (SimplicialNerve B).map r.op (vertexOf Y))
        (Subsingleton.elim _ _)
    · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
  have key : ∀ (X' : A) (η' : Y ⟶ G.obj X') (v : (SimplicialNerve A) _⦋0⦌)
      (e : Edge (vertexOf Y) ((mapOfEnriched G).app _ v)), v = vertexOf X' →
      e.edge = (ofNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁ η') →
      InfinityCat.IsUniversalArrow (mapOfEnriched G) e → X' = X → HEq η' η₀ →
      ∃ e : Edge (vertexOf Y) ((mapOfEnriched G).app _ (vertexOf X)),
        e.edge = (ofNerve B).app (op ⦋1⦌) (ComposableArrows.mk₁ η₀) ∧
          InfinityCat.IsUniversalArrow (mapOfEnriched G) e := by
    rintro _ η' _ e rfl h₁ h₂ rfl h₃
    exact ⟨e, (eq_of_heq h₃) ▸ h₁, h₂⟩
  exact key (o Y) (η Y) _ e (eq_vertexOf_obj _) hedge hu hX hη₀

end CoherentNerve
