import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.RelativeNerveTransformation

/-!
# The components of the cylinder of a natural transformation

At an object the cylinder of a natural transformation of functors to the category underlying a
simplicial category is the edge of the component.

## Main results

* `CoherentNerve.vertex_transformationCylinder`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite

noncomputable section

namespace CoherentNerve

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  {I : Type (u + 1)} [SmallCategory I] {S T : I ⥤ C}

/-- On one object the functor on the product with the interval is the component. -/
theorem prod'_const_comp_uncurry (α : S ⟶ T) {A : Type*} [Category* A] (t : A ⥤ Fin 2) (i : I) :
    t.prod' ((Functor.const A).obj i) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α) =
      t ⋙ ComposableArrows.mk₁ (α.app i) := by
  have hobj : ∀ s : Fin 2, (Functor.uncurry.obj (ComposableArrows.mk₁ α)).obj (s, i) =
      (ComposableArrows.mk₁ (α.app i)).obj s := fun s => by fin_cases s <;> rfl
  have hmap : ∀ (s s' : Fin 2) (h : s ⟶ s'),
      (Functor.uncurry.obj (ComposableArrows.mk₁ α)).map (X := (s, i)) (Y := (s', i)) (h, 𝟙 i) ≍
        (ComposableArrows.mk₁ (α.app i)).map h := by
    intro s s' h
    fin_cases s <;> fin_cases s'
    · exact heq_of_eq ((Category.id_comp _).trans (S.map_id i))
    · exact heq_of_eq ((congrArg (α.app i ≫ ·) (T.map_id i)).trans (Category.comp_id _))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
    · exact heq_of_eq ((Category.id_comp _).trans (T.map_id i))
  exact CategoryTheory.Functor.hext (fun a => hobj _) fun a b f => hmap _ _ (t.map f)

/-- **At an object the cylinder of a transformation is the edge of its component.** -/
theorem vertex_transformationCylinder (α : S ⟶ T) (i : I) :
    (SSet.const (InfinityCat.Monadicity.objVertex i) : (Δ[0] : SSet.{u + 1}) ⟶ nerve I) ▷ Δ[1] ≫
        (β_ _ _).hom ≫ transformationCylinder α =
      snd _ _ ≫ SSet.yonedaEquiv.symm
        ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (α.app i))) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨z, t⟩ := x
  refine (transformationCylinder_app α t _).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (ofNerve C)
    (SSet.stdSimplex.objEquiv t).op (ComposableArrows.mk₁ (α.app i)))
  refine congrArg (fun F => ofOrderFunctor (down.{u} _ ⋙ F)) ?_
  exact prod'_const_comp_uncurry α _ i

end CoherentNerve

end
