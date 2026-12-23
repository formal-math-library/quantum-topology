import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.CoherentEquivalence

/-!
# Composition in the coherent nerve of a simplicial category

In the coherent nerve of a simplicial category with Kan complexes as mapping objects the edge of a
map `f : W ⟶ X` followed by the family of edges of simplices of maps from `X` to `Y` is the family
of edges of their composites with `f`.

## Main results

* `FurtherTheory.AnimatedEquivalence.constCls_comp_cls_bottomFamily`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet InfinityCat SimplicialCategory CoherentNerve

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {W X Y : C} {K : SSet.{max u v}}

/-- The arrow of a map followed by a family of maps is the family of the composites. -/
theorem constCls_comp_cls_bottomFamily [∀ X Y : C, KanComplex (sHom X Y)] (f : W ⟶ X)
    (e : K ⟶ liftedHom X Y) :
    constCls K (nerveEdge f) ≫ MapEdge.cls (bottomFamily e) (ι₀_bottomFamily e)
        (ι₁_bottomFamily e) =
      MapEdge.cls (bottomFamily (e ≫ SSet.uliftFunctor.{u, v}.map (sPrecomp f Y)))
        (ι₀_bottomFamily _) (ι₁_bottomFamily _) := by
  have : Quasicategory (SimplicialNerve C) := CoherentNerve.quasicategory_simplicialNerve
  let ξ (L : SSet.{max u v}) : L ⟶ liftedHom W X := SSet.const ⟨homEquiv' W X f⟩
  -- the base collapses the first edge, the mark is the first vertex
  let base : K ⊗ Δ[2] ⟶ SimplicialNerve C :=
    (K ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)) ≫ bottomFamily e
  let τ : K ⊗ Δ[2] ⟶ Δ[1] := snd K Δ[2] ≫ SSet.stdSimplex.map (SimplexCategory.σ 1)
  have hz (d : SimplexCategoryᵒᵖ) (z : (K ⊗ Δ[1]).obj d)
      (h : ∀ i, SSet.stdSimplex.asOrderHom z.2 i = 0) : (bottomFamily e).app d z =
        (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf X) :=
    BottomAction.nerveMap_app_of_zero _ _ z fun a => h a.down
  have hbase : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => X) ⟨⟩ (fun _ => base) τ :=
    ⟨fun _ d z h => hz d _ fun i =>
      (by decide : ∀ i : Fin 3, (SimplexCategory.σ (1 : Fin 2)).toOrderHom i = 0 →
        (SimplexCategory.σ (0 : Fin 2)).toOrderHom i = 0) _ (h ⟨i⟩), fun _ _ _ _ => rfl⟩
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨BottomAction.nerveMap (ξ _) hbase, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (bottomFamily_const f)
    rw [BottomAction.comp_nerveMap]
    refine BottomAction.nerveMap_congr _ _ _ rfl ?_ ?_
    · ext d z
      exact hz d _ fun i => (by decide : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) = 0) _
    · ext d z
      exact SSet.stdSimplex.ext _ _ fun i => (by decide : ∀ i : Fin 2,
        (SimplexCategory.σ (1 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) = i) _
  · ext d z
    refine (BottomAction.nerveMap_app_of_one (ξ _) hbase ((K ◁ SSet.stdSimplex.δ 0).app d z)
      fun a => (by decide : ∀ i : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) = 1) _).trans ?_
    exact congrArg ((bottomFamily e).app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i =>
      (by decide : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) = i) _))
  · have hb : (K ◁ SSet.stdSimplex.δ 1) ≫ base = bottomFamily e := by
      ext d z
      exact congrArg ((bottomFamily e).app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i =>
        (by decide : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) = i) _))
    have hτ : (K ◁ SSet.stdSimplex.δ 1) ≫ τ = snd K Δ[1] := by
      ext d z
      exact SSet.stdSimplex.ext _ _ fun i => (by decide : ∀ i : Fin 2,
        (SimplexCategory.σ (1 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) = i) _
    have hm : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => X) ⟨⟩
        (fun _ => bottomFamily e) (snd K Δ[1]) := by
      have := hbase.comp (K ◁ SSet.stdSimplex.δ 1)
      rwa [hb, hτ] at this
    rw [BottomAction.comp_nerveMap]
    refine (BottomAction.nerveMap_congr _ _ hm rfl hb hτ).trans ?_
    exact BottomAction.nerveMap_nerveMap _ _ _ _ (fun d z => rfl) hm

end FurtherTheory.AnimatedEquivalence
