import Canon.InfinityCat.CoherentNerve

/-!
# A simplicial functor after a chain of composable maps

The simplicial functor of a chain, followed by a simplicial functor `F`, is that of the image
chain under the functor underlying `F`; so the inclusion of nerves in coherent nerves is natural.
-/

universe v u u'

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type u'} [Category.{v} D] [SimplicialCategory D] {J : Type v} [LinearOrder J]

/-- Composing the simplicial functor of a chain with `F` gives that of the image chain. -/
theorem ofOrderFunctor_comp_enriched (F : EnrichedFunctor SSet.{v} C D) (x : J ⥤ C) :
    (ofOrderFunctor x).comp SSet F = ofOrderFunctor (x ⋙ underlying F) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d σ
  have h : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
  change (F.map _ _).app d ((constMap x i j).app d σ) = (constMap (x ⋙ underlying F) i j).app d σ
  rw [constMap_app x i j h, constMap_app (x ⋙ underlying F) i j h]
  refine (NatTrans.naturality_apply (F.map _ _) (d.unop.const ⦋0⦌ 0).op _).trans ?_
  refine congrArg ((sHom _ _).map _) ?_
  rw [Functor.comp_map, underlying_map]
  exact ((homEquiv' _ _).apply_symm_apply _).symm

end CoherentNerve
