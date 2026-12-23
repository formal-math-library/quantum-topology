import Canon.InfinityFoundations.MappingSpace

/-!
# Objects of overcategories and of right mapping spaces with a given cone

An edge into `y` is the cone of an object over `y`, and an edge from `x` to `y` is the cone of a
vertex of the right mapping space of `x` and `y`.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite InfinityFoundations
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inr inr_comp_tensorHom)

namespace Published2.InfinityCat

variable {C : SSet.{u}} {x y : C _⦋0⦌}

/-- The map from an object of the augmented simplex category to `[0]`. -/
private def toPoint (b : AugmentedSimplexCategory) : b ⟶ WithInitial.of ⦋0⦌ :=
  match b with
  | WithInitial.of m => (SimplexCategory.const m ⦋0⦌ 0 : m ⟶ ⦋0⦌)
  | WithInitial.star => WithInitial.starInitial.to _

/-- There is one map to `[0]`. -/
private theorem toPoint_eq {b : AugmentedSimplexCategory} (f : b ⟶ WithInitial.of ⦋0⦌) :
    f = toPoint b := by
  cases b with
  | of m => exact SimplexCategory.isTerminalZero.hom_ext (f : m ⟶ ⦋0⦌) _
  | star => exact WithInitial.starInitial.hom_ext _ _

/-- Every edge into `y` is the cone of an object over `y`. -/
theorem exists_coneOver_eq (e : SSet.Edge x y) :
    ∃ s : (SSet.sliceOverVertex y) _⦋0⦌, (coneOver s : C _⦋1⦌) = e.edge := by
  let C' := equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj C)
  let σ : C'.obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋0⦌)) := e.edge
  refine ⟨⟨{ app b := ↾fun _ ↦ C'.map (WithInitial.of ⦋0⦌ ◁ toPoint b.unop).op σ
             naturality b b' g := ConcreteCategory.hom_ext _ _ fun _ ↦ ?_ }, ?_⟩, ?_⟩
  · change C'.map (_ ◁ toPoint b'.unop).op σ =
      C'.map (_ ◁ g.unop).op (C'.map (_ ◁ toPoint b.unop).op σ)
    refine Eq.trans ?_ (Functor.map_comp_apply C' _ _ _)
    rw [← op_comp, ← MonoidalCategory.whiskerLeft_comp, toPoint_eq (g.unop ≫ _)]
  · rintro ⟨b⟩ τ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of k =>
      have key : inr (WithInitial.of ⦋0⦌) (WithInitial.of k) ≫
          WithInitial.of ⦋0⦌ ◁ toPoint (WithInitial.of k) =
            toPoint (WithInitial.of k) ≫ inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
        rw [← MonoidalCategory.id_tensorHom, inr_comp_tensorHom]
      refine (Functor.map_comp_apply C' _ _ _).symm.trans
        ((congrArg (fun f ↦ C'.map (Quiver.Hom.op f) σ) key).trans ?_)
      refine (Functor.map_comp_apply C' (inr _ _).op (toPoint (WithInitial.of k)).op σ).trans
        (congrArg (C.map (SimplexCategory.const k ⦋0⦌ 0).op) (Eq.trans ?_ e.tgt_eq))
      exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ C.map f.op e.edge)
        (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  · change C'.map (WithInitial.of ⦋0⦌ ◁ toPoint (WithInitial.of ⦋0⦌)).op σ = σ
    rw [← toPoint_eq (𝟙 _), MonoidalCategory.whiskerLeft_id, op_id]
    exact Functor.map_id_apply C' _ σ

/-- Every edge from `x` to `y` is the cone of a vertex of the right mapping space. -/
theorem exists_rightMappingSpace_eq (e : SSet.Edge x y) :
    ∃ v : (rightMappingSpace x y) _⦋0⦌, (coneOver ((pullback.fst (Export.sliceOverVertexForget y)
      (SSet.const x : Δ[0] ⟶ C)).app (op ⦋0⦌) v) : C _⦋1⦌) = e.edge := by
  obtain ⟨s, hs⟩ := exists_coneOver_eq e
  have h : (Export.sliceOverVertexForget y).app (op ⦋0⦌) s = x := by
    refine (coneOver_base s).trans (Eq.trans ?_ e.src_eq)
    exact (congrArg (C.map _) hs).trans (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ C.map f.op e.edge)
      (SimplexCategory.Hom.ext_zero_left _ _ rfl))
  have k : SSet.yonedaEquiv.symm s ≫ Export.sliceOverVertexForget y = 𝟙 _ ≫ SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h]
    exact (const_app_conePoint x).symm
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ k), (congrArg coneOver ?_).trans hs⟩
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg _ (pullback.lift_fst _ _ k)).trans ?_)
  exact Equiv.apply_symm_apply _ _

end Published2.InfinityCat
