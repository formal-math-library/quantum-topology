import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.DiscreteValuesComponents
import Canon.Lemmas.InfinityCat.MappingSpaces.FromPoint
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding
import Canon.Lemmas.InfinityCat.SpacesIsDiscrete
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Spaces with a set of points are discrete

The maps from the point to a space form a space equivalent to it.  If they form a set, possibly of
a larger universe, the space is the discrete one on its components.

## Main results

* `FurtherNotions.AccessibleNerve.isHomotopyEquivalence_componentsUnit_of_isWeakEquivalence`
* `FurtherNotions.AccessibleNerve.mem_imageClosure_discreteMap`
-/

universe w

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat

noncomputable section

namespace FurtherNotions.AccessibleNerve

/-- A Kan complex is homotopy discrete when it is weakly equivalent to a set of a larger
universe. -/
theorem isHomotopyEquivalence_componentsUnit_of_isWeakEquivalence {X : Kan.{w}} {E : Type (w + 1)}
    {g : SSet.uliftFunctor.{w + 1}.obj X.obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj E}
    (hg : HigherCat.IsWeakEquivalence g) : IsHomotopyEquivalence (componentsUnit X).hom := by
  have : KanComplex X.obj := X.property
  have hc : ∀ {a b : X.obj _⦋0⦌}, Edge a b → g.app _ ⟨a⟩ = g.app _ ⟨b⟩ := fun {a b} e ↦ by
    have h₀ := NatTrans.naturality_apply g (SimplexCategory.δ (1 : Fin 2)).op ⟨e.edge⟩
    have h₁ := NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 2)).op ⟨e.edge⟩
    exact ((congrArg (fun v ↦ g.app (op ⦋0⦌) ⟨v⟩) e.src_eq).symm.trans h₀).trans
      ((congrArg (fun v ↦ g.app (op ⦋0⦌) ⟨v⟩) e.tgt_eq).symm.trans h₁).symm
  let e : π₀ X.obj → E := π₀.lift (fun v ↦ g.app _ ⟨v⟩) fun _ _ ↦ hc
  let k : SSet.uliftFunctor.{w + 1}.obj ((Functor.const SimplexCategoryᵒᵖ).obj (π₀ X.obj)) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj E :=
    { app n := ↾fun t ↦ e t.down
      naturality _ _ _ := rfl }
  have hk : SSet.uliftFunctor.{w + 1}.map (componentsUnit X).hom ≫ k = g :=
    hom_ext_constant fun v ↦ congrArg e (componentsUnit_app_vertex X v.down)
  have he : Function.Bijective e := by
    refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
    · induction a using π₀.rec with | _ a
      induction b using π₀.rec with | _ b
      let v (x : X.obj _⦋0⦌) : (SSet.uliftFunctor.{w + 1}.obj X.obj) _⦋0⦌ := ⟨x⟩
      have h : π₀.mk (v a) = π₀.mk (v b) :=
        hg.bijective_mapπ₀.1 (by rw [mapπ₀_mk, mapπ₀_mk]; exact congrArg π₀.mk hab)
      exact congrArg (π₀.lift (X := SSet.uliftFunctor.{w + 1}.obj X.obj) (fun v ↦ π₀.mk v.down)
        fun _ _ e ↦ π₀.sound (Edge.mk e.edge.down (congrArg ULift.down e.src_eq)
          (congrArg ULift.down e.tgt_eq))) h
    · obtain ⟨z, hz⟩ := hg.bijective_mapπ₀.2 (π₀.mk c)
      induction z using π₀.rec with | _ v
      exact ⟨π₀.mk v.down, congrArg (π₀.lift (X := (Functor.const SimplexCategoryᵒᵖ).obj E) id
        fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq) ((mapπ₀_mk _ _).symm.trans hz)⟩
  have : IsIso k := by
    refine (NatTrans.isIso_iff_isIso_app k).2 fun n ↦ (isIso_iff_bijective _).2 ?_
    exact he.comp Equiv.ulift.bijective
  have : KanComplex (DerivedGeometry.discreteKanComplex.obj (componentsFunctor.obj X)).obj :=
    (DerivedGeometry.discreteKanComplex.obj (componentsFunctor.obj X)).property
  have hw := (HigherCat.isWeakEquivalence_of_isIso k).of_comp_right (hk ▸ hg)
  exact isHomotopyEquivalence_of_isWeakEquivalence ((Ulift.isWeakEquivalence_iff_higherCat _).1
    ((Ulift.isWeakEquivalence_map_iff _).1 ((Ulift.isWeakEquivalence_iff_higherCat _).2 hw)))

/-- A space is discrete when its space of points is weakly equivalent to a set. -/
theorem mem_imageClosure_discreteMap {x : infinityCategoryOfSpaces.{w} _⦋0⦌} {E : Type (w + 1)}
    {f : SSet.mapSpace infinityCategoryOfSpaces.{w} kanComplexNerve.point x ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj E}
    (hf : HigherCat.IsWeakEquivalence f) : x ∈ imageClosure discreteMap.{w} := by
  let X : Kan.{w} := x.obj ⟨⟨0⟩⟩
  obtain ⟨ν, hν⟩ := exists_isWeakEquivalence_mapSpace_point x
  have hX := isHomotopyEquivalence_componentsUnit_of_isWeakEquivalence (X := X) (hν.comp hf)
  exact ⟨componentsMap.app _ x, ⟨(nonempty_hoIso_of_edge (componentsEdge x)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (component_eq_app_σ _ _)
      (isInvertibleEdge_mk'_of_isInvertibleEdge
        (isInvertibleEdge_componentsTransformation x hX)))).some.symm⟩⟩

end FurtherNotions.AccessibleNerve

end
