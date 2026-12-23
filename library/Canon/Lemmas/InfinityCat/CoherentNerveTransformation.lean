import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.CoherentSliceNerve

/-!
# Diagrams of coherent nerves along natural transformations

A natural transformation of functors into the category underlying a simplicial category gives a
homotopy of their diagrams in the coherent nerve.  When the components are invertible there the
diagrams are naturally equivalent.

## Main definitions and results

* `CoherentNerve.nerveCylinder`: the homotopy.
* `CoherentNerve.areNaturallyEquivalent_nerveFunctor`: the natural equivalence.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {A : Type (max u v)} [Category.{max u v} A] {F G : A ⥤ C} (η : F ⟶ G)

/-- The homotopy of a natural transformation. -/
def nerveCylinder : nerve A ⊗ Δ[1] ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ η))
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (ofNerve C) θ (show (nerve C).obj d from
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ η))

/-- The homotopy starts at the diagram of the source. -/
theorem ι₀_nerveCylinder : SSet.ι₀ ≫ nerveCylinder η = nerveFunctor F := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine congrArg ((ofNerve C).app d) (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (𝟙 F : F ⟶ F).app _ ≫ F.map _ = F.map _
  rw [NatTrans.id_app, Category.id_comp]
  rfl

/-- The homotopy ends at the diagram of the target. -/
theorem ι₁_nerveCylinder : SSet.ι₁ ≫ nerveCylinder η = nerveFunctor G := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine congrArg ((ofNerve C).app d) (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (𝟙 G : G ⟶ G).app _ ≫ G.map _ = G.map _
  rw [NatTrans.id_app, Category.id_comp]
  rfl

/-- The edge of the homotopy at an object is that of the component. -/
theorem yonedaEquiv_lift_nerveCylinder (a : A) :
    SSet.yonedaEquiv (lift (SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) (𝟙 Δ[1]) ≫
        nerveCylinder η) = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app a)) := by
  refine congrArg ((ofNerve C).app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change η.app _ ≫ G.map _ = η.app a
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Naturally equivalent diagrams.** -/
theorem areNaturallyEquivalent_nerveFunctor
    (h : ∀ a, ∃ (x y : (SimplicialNerve C) _⦋0⦌) (e : SSet.Edge x y),
      e.edge = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app a)) ∧ IsInvertibleEdge e) :
    AreNaturallyEquivalent (nerveFunctor F) (nerveFunctor G) := by
  refine ⟨nerveCylinder η, ι₀_nerveCylinder η, ι₁_nerveCylinder η, fun k => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, k = ComposableArrows.mk₀ a := ⟨_, ComposableArrows.ext₀ rfl⟩
  obtain ⟨x, y, e, he, hinv⟩ := h a
  exact isInvertibleEdge_of_edge_eq (f := e)
    (he.trans (yonedaEquiv_lift_nerveCylinder η a).symm) hinv

end CoherentNerve

end
