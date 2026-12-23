/-
The vertices and the edges of the infinity-category of infinity-categories.
-/
import Canon.Lemmas.InfinityCat.CatTransfer.FunctorTriangles

/-!
# Vertices and edges of the infinity-category of infinity-categories

## Main results

* `InfinityCat.CatInfty.bijective_obj`: the vertices are the infinity-categories.
* `InfinityCat.CatInfty.bijective_functor`: the edges between two of them are the functors.
* `InfinityCat.CatInfty.nonempty_compStruct_iff`: the triangles are the natural equivalences.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

open CoherentNerve (ofNerve)

/-- A vertex of a coherent nerve is determined by the object that it is. -/
theorem Straightening.δ_ofNerve_mk₁_id {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    (x : (SimplicialNerve C) _⦋0⦌) :
    (SimplicialNerve C).δ 0 ((ofNerve C).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 (EnrichedFunctor.obj x ⟨⟨0⟩⟩ : C)))) = x := by
  rw [ofNerve_mk₁_of_arrowOfEdge (arrowOfEdge_σ x)]
  exact SSet.δ_comp_σ_self_apply 0 x

/-- **The vertices of `CatInfty` are exactly the infinity-categories.** -/
theorem CatInfty.bijective_obj : Function.Bijective CatInfty.obj.{u} := by
  refine ⟨fun x y h => ?_, fun C => ⟨CatInfty.{u}.δ 0 ((ofNerve CatObj.{u}).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (𝟙 (show CatObj.{u} from C)))), rfl⟩⟩
  rw [← Straightening.δ_ofNerve_mk₁_id (C := CatObj.{u}) x,
    ← Straightening.δ_ofNerve_mk₁_id (C := CatObj.{u}) y]
  exact congrArg (fun C : CatObj.{u} => CatInfty.{u}.δ 0 ((ofNerve CatObj.{u}).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (𝟙 C)))) h

/-- **The edges of `CatInfty` are exactly the functors.** -/
theorem CatInfty.bijective_functor (x y : CatInfty.{u} _⦋0⦌) :
    Function.Bijective (CatInfty.functor : Edge x y → (obj x ⟶ obj y)) := by
  refine ⟨fun e e' h => ?_, fun f => ?_⟩
  · refine Edge.ext ?_
    rw [← Straightening.ofNerve_mk₁_of_arrowOfEdge (CatTransfer.arrowOfEdge_edge e),
      ← Straightening.ofNerve_mk₁_of_arrowOfEdge (CatTransfer.arrowOfEdge_edge e'), h]
  · let g : (show CatObj.{u} from obj x) ⟶ obj y := f.hom
    let s : CatInfty.{u} _⦋1⦌ := (ofNerve CatObj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
    have hx : CatInfty.{u}.δ 1 s = x := bijective_obj.1 rfl
    have hy : CatInfty.{u}.δ 0 s = y := bijective_obj.1 rfl
    refine ⟨Edge.mk s hx hy, ObjectProperty.hom_ext _ (Arrow.mk_injective (T := CatObj.{u}) _ _ ?_)⟩
    exact (CatTransfer.arrowOfEdge_edge (Edge.mk s hx hy)).symm.trans
      (congrArg Arrow.mk (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _))

/-- **Three edges bound a triangle exactly when the functor of the long side is naturally
equivalent to the composite of those of the short sides.** -/
theorem CatInfty.nonempty_compStruct_iff {x y z : CatInfty.{u} _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} : Nonempty (Edge.CompStruct a b c) ↔
      AreNaturallyEquivalent (CatInfty.functor c).hom
        ((CatInfty.functor a).hom ≫ (CatInfty.functor b).hom) := by
  refine ⟨fun ⟨s⟩ => CatTransfer.areNaturallyEquivalent_functor_compStruct s, fun h => ?_⟩
  obtain ⟨S, h₂, h₁, h₀⟩ := exists_triangle_of_areNaturallyEquivalent a c h
  exact ⟨Edge.CompStruct.mk S h₂ ((Straightening.ofNerve_mk₁_of_arrowOfEdge h₀).symm.trans
    (Straightening.ofNerve_mk₁_of_arrowOfEdge (CatTransfer.arrowOfEdge_edge b))) h₁⟩

end InfinityCat
