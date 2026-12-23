import Canon.Lemmas.InfinityCat.MappingSimplexArrows
import Canon.Lemmas.InfinityCat.MappingSimplexExtension

/-!
# The mapping simplex of one arrow

For a diagram on one arrow the mapping simplex is the mapping cylinder of its map.

## Main results

* `InfinityCat.diagramMappingSimplex.isPushout_arrowCell`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

namespace InfinityCat.diagramMappingSimplex

/-- The category of two objects and an arrow between them. -/
abbrev OneArrow : Type 1 :=
  InducedCategory (Fin 2) (ULift.down : ULift.{1} (Fin 2) → Fin 2)

namespace OneArrow

/-- The source of the arrow. -/
abbrev source : OneArrow := ULift.up 0

/-- The target of the arrow. -/
abbrev target : OneArrow := ULift.up 1

/-- The arrow. -/
abbrev arrow : source ⟶ target := InducedCategory.homMk (homOfLE (Fin.zero_le 1))

/-- Chains are determined by their objects. -/
theorem chain_ext {n : ℕ} {σ τ : ComposableArrows OneArrowᵒᵖ n}
    (h : ∀ i, (σ.obj i).unop.down = (τ.obj i).unop.down) : σ = τ :=
  CategoryTheory.Functor.ext (fun i => unop_injective (ULift.down_injective (h i)))
    fun _ _ _ => Quiver.Hom.unop_inj (InducedCategory.hom_ext (Subsingleton.elim _ _))

/-- The objects of the chain of the arrow. -/
theorem down_obj_mk₁ (j : Fin 2) :
    ((ComposableArrows.mk₁ arrow.op).obj j).unop.down = Fin.rev j := by
  fin_cases j <;> rfl

end OneArrow

open OneArrow

/-- The mapping simplex of a diagram on one arrow is the mapping cylinder of its map. -/
theorem isPushout_arrowCell (G : OneArrow ⥤ SSet.{1}) :
    IsPushout (G.map arrow) ι₀ (inclusion G target) (arrowCell G arrow) := by
  refine IsPushout.of_forall_isPushout_app fun d => ?_
  have : Mono ((inclusion G target).app d) :=
    (mono_iff_injective _).2 fun x y h => eq_of_heq (Sigma.ext_iff.1 h).2
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun x y h => congrArg Prod.fst h.2, ?_⟩) ?_ ?_
  · rintro x ⟨y, a⟩ h
    obtain rfl : a = SSet.stdSimplex.const 1 0 d := SSet.stdSimplex.ext _ _ fun i =>
      Fin.rev_injective ((down_obj_mk₁ _).symm.trans
        (congrArg (fun σ : ComposableArrows OneArrowᵒᵖ d.unop.len => (σ.obj i).unop.down)
          (Sigma.ext_iff.1 h).1).symm)
    exact ⟨y, (eq_of_heq (Sigma.ext_iff.1 h).2).symm, rfl⟩
  · refine Set.eq_univ_of_forall fun ⟨σ, z⟩ => ?_
    by_cases hσ : (σ.obj (Fin.last _)).unop.down = 1
    · left
      obtain rfl : σ = (Functor.const _).obj (op target) := chain_ext fun i =>
        le_antisymm (Fin.le_last _) (hσ.symm.le.trans
          (leOfHom (σ.map (homOfLE (Fin.le_last i))).unop.hom))
      exact ⟨z, rfl⟩
    · right
      let a : (Δ[1] : SSet.{1}).obj d := SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun i => Fin.rev (σ.obj i).unop.down, fun i j h =>
          Fin.rev_le_rev.2 (leOfHom (σ.map (homOfLE h)).unop.hom)⟩)
      have ha : (SSet.stdSimplex.objEquiv a).toOrderHom (Fin.last _) = Fin.last 1 := by
        change Fin.rev (σ.obj (Fin.last _)).unop.down = Fin.last 1
        generalize (σ.obj (Fin.last _)).unop.down = i at hσ
        fin_cases i
        · rfl
        · exact absurd rfl hσ
      have e : σ = (nerve OneArrowᵒᵖ).map (SSet.stdSimplex.objEquiv a).op
          (ComposableArrows.mk₁ arrow.op) := chain_ext fun i =>
        (Fin.rev_rev _).symm.trans (down_obj_mk₁ _).symm
      clear_value a
      subst e
      obtain ⟨y, hy⟩ := (bijective_map_last (G := G) (ComposableArrows.mk₁ arrow.op) _
        (Fin.le_last _) ha).2 z
      exact ⟨(y, a), Sigma.ext rfl (heq_of_eq hy)⟩
  · rintro ⟨y, a⟩ ⟨y', a'⟩ hy - h
    obtain rfl : a = a' := SSet.stdSimplex.ext _ _ fun i =>
      Fin.rev_injective ((down_obj_mk₁ _).symm.trans
        ((congrArg (fun σ : ComposableArrows OneArrowᵒᵖ d.unop.len => (σ.obj i).unop.down)
          (Sigma.ext_iff.1 h).1).trans (down_obj_mk₁ _)))
    have ha : (SSet.stdSimplex.objEquiv a).toOrderHom (Fin.last _) = Fin.last 1 := by
      by_contra ha
      refine hy ⟨y, Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)⟩
      have h₁ : (SSet.stdSimplex.objEquiv a).toOrderHom (Fin.last _) = 0 := by
        generalize (SSet.stdSimplex.objEquiv a).toOrderHom (Fin.last _) = j at ha
        fin_cases j
        · rfl
        · exact absurd rfl ha
      exact (le_antisymm (((SSet.stdSimplex.objEquiv a).toOrderHom.monotone (Fin.le_last i)).trans
        h₁.le) (Fin.zero_le _)).symm
    exact Prod.ext ((bijective_map_last (G := G) (ComposableArrows.mk₁ arrow.op) _
      (Fin.le_last _) ha).1 (eq_of_heq (Sigma.ext_iff.1 h).2)) rfl

end InfinityCat.diagramMappingSimplex
