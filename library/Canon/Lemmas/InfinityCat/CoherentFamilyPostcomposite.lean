/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CoherentFamilyComposite
import Canon.Lemmas.InfinityCat.CoherentStrictSquare

/-!
# Composition of families of maps in the coherent nerve

In the coherent nerve of a simplicial category with Kan complexes as mapping objects the edges of
two families of maps compose to the edges of the composites.  In particular a family of maps from
`X` to `Y`, followed by a fixed map `f : Y ⟶ Z`, is the family of its composites with `f`.

## Main results

* `FurtherTheory.AnimatedEquivalence.cls_bottomFamily_comp_cls_bottomFamily`
* `FurtherTheory.AnimatedEquivalence.cls_mappingUnit_comp_constCls`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet InfinityCat SimplicialCategory CoherentNerve

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)]
  {W X Y Z : C} {K : SSet.{max u v}}

/-- Two families of maps compose to the family of the composites. -/
theorem cls_bottomFamily_comp_cls_bottomFamily (a : K ⟶ liftedHom W X) (e : K ⟶ liftedHom X Y)
    (c : K ⟶ liftedHom W Y)
    (hc : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d),
      (c.app d x).down = sComp (a.app d x).down (e.app d x).down) :
    MapEdge.cls (bottomFamily a) (ι₀_bottomFamily a) (ι₁_bottomFamily a) ≫
        MapEdge.cls (bottomFamily e) (ι₀_bottomFamily e) (ι₁_bottomFamily e) =
      MapEdge.cls (bottomFamily c) (ι₀_bottomFamily c) (ι₁_bottomFamily c) := by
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
    ⟨BottomAction.nerveMap (fst K Δ[2] ≫ a) hbase, ?_, ?_, ?_⟩
  · rw [BottomAction.comp_nerveMap]
    refine BottomAction.nerveMap_congr _ _ _ (whiskerLeft_fst_assoc _ _ _) ?_ ?_
    · ext d z
      exact hz d _ fun i => (by decide : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) = 0) _
    · ext d z
      exact SSet.stdSimplex.ext _ _ fun i => (by decide : ∀ i : Fin 2,
        (SimplexCategory.σ (1 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) = i) _
  · ext d z
    refine (BottomAction.nerveMap_app_of_one (fst K Δ[2] ≫ a) hbase
      ((K ◁ SSet.stdSimplex.δ 0).app d z)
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
    refine (BottomAction.nerveMap_congr _ _ hm (whiskerLeft_fst_assoc _ _ _) hb hτ).trans ?_
    exact BottomAction.nerveMap_nerveMap _ _ _ _ (fun d (z : (K ⊗ Δ[1]).obj d) => hc d z.1) hm

/-- The class of a family of maps in the mapping space. -/
theorem cls_mappingUnit (e : K ⟶ liftedHom X Y) :
    MapSpace.cls (e ≫ mappingUnit X Y) =
      MapEdge.cls (bottomFamily e) (ι₀_bottomFamily e) (ι₁_bottomFamily e) :=
  MapEdge.cls_congr (family_mappingUnit e)

/-- **A family of maps followed by a fixed map** is the family of the composites. -/
theorem cls_mappingUnit_comp_constCls (e : K ⟶ liftedHom X Y) (f : Y ⟶ Z) :
    MapSpace.cls (e ≫ mappingUnit X Y) ≫ constCls K (nerveEdge f) =
      MapSpace.cls ((e ≫ SSet.uliftFunctor.{u, v}.map (eHomWhiskerLeft SSet X f)) ≫
        mappingUnit X Z) := by
  rw [cls_mappingUnit, cls_mappingUnit]
  refine (congrArg (_ ≫ ·) (MapEdge.cls_congr (bottomFamily_const f).symm)).trans
    (cls_bottomFamily_comp_cls_bottomFamily e (SSet.const ⟨homEquiv' Y Z f⟩) _ fun d x => ?_)
  exact eHomWhiskerLeft_app X f d (e.app d x).down

end FurtherTheory.AnimatedEquivalence
