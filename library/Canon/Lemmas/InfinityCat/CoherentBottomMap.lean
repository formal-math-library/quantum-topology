import Canon.Lemmas.InfinityCat.CoherentBottomAction
import Canon.Lemmas.InfinityCat.CoherentNerveMap

/-!
# Precomposed constant families under simplicial functors

A simplicial functor carries a constant family precomposed at the bottom with simplices of maps
to the constant family precomposed with the images of the simplices.

## Main results

* `CoherentNerve.BottomAction.nerveMap_comp_mapOfEnriched`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type u} [Category.{v} D] [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- A simplicial functor commutes with the composition of simplices. -/
theorem enriched_map_sComp {X Y Z : C} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) :
    (G.map X Z).app d (sComp x y) = sComp ((G.map X Y).app d x) ((G.map Y Z).app d y) :=
  congrArg (fun φ : (sHom X Y ⊗ sHom Y Z : SSet.{v}) ⟶ sHom (G.obj X) (G.obj Z) =>
    φ.app d (show (sHom X Y ⊗ sHom Y Z : SSet.{v}).obj d from (x, y))) (G.map_comp X Y Z)

/-- A simplicial functor preserves the identity simplices. -/
theorem enriched_map_sId (X : C) (d : SimplexCategoryᵒᵖ) :
    (G.map X X).app d (sId X d) = sId (G.obj X) d :=
  congrArg (fun φ : 𝟙_ SSet.{v} ⟶ sHom (G.obj X) (G.obj X) => φ.app d PUnit.unit) (G.map_id X)

/-- A simplicial functor carries vertices to vertices. -/
theorem mapOfEnriched_vertexOf (X : C) :
    (mapOfEnriched G).app (op ⦋0⦌) (vertexOf X) = vertexOf (G.obj X) :=
  enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d w => by
    refine Eq.trans ?_ (vertexOf_sigma (G.obj X) i j w).symm
    refine Eq.trans ?_ (congrArg (fun z => (⟨G.obj X, G.obj X, z⟩ : Σ A B : D, (sHom A B).obj d))
      (enriched_map_sId G X d))
    exact congrArg (fun t : Σ A B : C, (sHom A B).obj d => (⟨G.obj t.1, G.obj t.2.1,
      (G.map _ _).app d t.2.2⟩ : Σ A B : D, (sHom A B).obj d)) (vertexOf_sigma X i j w)

namespace BottomAction

variable {m' m : C} {L : SSet.{max u v}}
  (e : L ⟶ liftedHom m' m) {τ : L ⟶ Δ[1]}
  (H : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩
    (fun _ => (SSet.const (vertexOf m) : L ⟶ SimplicialNerve C)) τ)
  (H' : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => G.obj m) ⟨⟩
    (fun _ => (SSet.const (vertexOf (G.obj m)) : L ⟶ SimplicialNerve D)) τ)

/-- **A simplicial functor carries a precomposed constant family to one.** -/
theorem nerveMap_comp_mapOfEnriched :
    nerveMap e H ≫ mapOfEnriched G =
      nerveMap (e ≫ SSet.uliftFunctor.{u, v}.map (G.map m' m)) H' := by
  refine (nerveMap_eq _ H' _ (fun d x hx => ?_) (fun d x hx => ?_)
    fun d x a b ha hb d' w => ?_).symm
  · refine (congrArg ((mapOfEnriched G).app d) (nerveMap_app_of_zero e H x hx)).trans ?_
    exact (NatTrans.naturality_apply (mapOfEnriched G) _ (vertexOf m')).trans
      (congrArg ((SimplicialNerve D).map _) (mapOfEnriched_vertexOf G m'))
  · refine Eq.trans ?_ (congrArg ((mapOfEnriched G).app d) (nerveMap_app_of_one e H x hx)).symm
    exact (congrArg ((SimplicialNerve D).map _) (mapOfEnriched_vertexOf G m).symm).trans
      (NatTrans.naturality_apply (mapOfEnriched G) _ (vertexOf m)).symm
  · have hab : thr τ x a ≤ thr τ x b :=
      (thr τ x).monotone (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0))
    have hC := (functor_sigma (ofHom e x) (H.isBottomed x) a b hab w).trans
      ((BottomTransfer.self m').sigma_bottomApp_zero_one ha hb _ _ _)
    refine Eq.trans ?_ (congrArg (fun t : Σ A B : C, (sHom A B).obj d' => (⟨G.obj t.1,
      G.obj t.2.1, (G.map _ _).app d' t.2.2⟩ : Σ A B : D, (sHom A B).obj d')) hC).symm
    refine congrArg (fun z => (⟨G.obj m', G.obj m, z⟩ : Σ A B : D, (sHom A B).obj d')) ?_
    have hleg : (H.isBottomed x).leg ha hb w ⟨⟩ = sId m d' :=
      eq_of_heq ((Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (mk_sCast _ _ _ |>.trans
        (vertexOf_sigma m _ _
          (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)))).2)).2)
    have hleg' : (H'.isBottomed x).leg ha hb w ⟨⟩ = sId (G.obj m) d' :=
      eq_of_heq ((Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (mk_sCast _ _ _ |>.trans
        (vertexOf_sigma (G.obj m) _ _
          (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)))).2)).2)
    refine Eq.trans ?_ (enriched_map_sComp G _ _).symm
    refine congrArg₂ sComp rfl (hleg'.trans ?_)
    exact (enriched_map_sId G m d').symm.trans (congrArg ((G.map m m).app d') hleg.symm)

end BottomAction

end CoherentNerve
