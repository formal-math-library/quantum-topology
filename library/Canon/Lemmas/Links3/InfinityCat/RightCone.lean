import Canon.InfinityFoundations.MappingSpace

/-!
# The simplices of the right mapping space

An `n`-simplex of the right mapping space from `x` to `y` is an `(n + 1)`-simplex, its cone, with
last vertex `y` whose opposite face is constant at `x`.

## Main definitions

* `rightCone`: the cone of a simplex of the right mapping space.

## Main results

* `rightCone_injective`, `exists_rightCone_eq`: the simplices of the right mapping space are the
  simplices with last vertex `y` whose opposite face is constant at `x`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits InfinityFoundations
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl' inr' inr tensorObjOf
  tensorHomOf inr_comp_tensorHom)

namespace Published3.Links

variable {S : SSet.{u}} {x y : S _⦋0⦌} {n : SimplexCategory}

/-- The `(n + 1)`-simplex of an `n`-simplex of the right mapping space. -/
noncomputable def rightCone (s : (rightMappingSpace x y).obj (op n)) :
    S.obj (op (tensorObjOf n ⦋0⦌)) :=
  coneOver ((pullback.fst (Export.sliceOverVertexForget y) (SSet.const x)).app (op n) s)

/-- The last vertex of a cone is `y`. -/
theorem rightCone_last (s : (rightMappingSpace x y).obj (op n)) :
    S.map (inr' n ⦋0⦌).op (rightCone s) = y :=
  coneOver_vertex _

/-- The face of a cone opposite to its last vertex is constant at `x`. -/
theorem rightCone_face (s : (rightMappingSpace x y).obj (op n)) :
    S.map (inl' n ⦋0⦌).op (rightCone s) = S.map (SimplexCategory.const n ⦋0⦌ 0).op x :=
  (coneOver_base _).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := Export.sliceOverVertexForget y) (g := SSet.const x)) (op n)) s)

/-- The cone of a face of a simplex. -/
theorem rightCone_map {m : SimplexCategory} (θ : m ⟶ n) (s : (rightMappingSpace x y).obj (op n)) :
    rightCone ((rightMappingSpace x y).map θ.op s) =
      S.map (tensorHomOf θ (𝟙 ⦋0⦌)).op (rightCone s) := by
  refine (congrArg coneOver (NatTrans.naturality_apply
    (pullback.fst (Export.sliceOverVertexForget y) (SSet.const x)) θ.op s)).trans ?_
  rfl

/-- The augmented simplicial set of a simplicial set. -/
private noncomputable abbrev aug (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation _).obj X)

/-- The map to the terminal object of the augmented simplex category. -/
private noncomputable def toPoint (b : AugmentedSimplexCategory) : b ⟶ WithInitial.of ⦋0⦌ :=
  WithInitial.recOn b (fun k => SimplexCategory.const k ⦋0⦌ 0) PUnit.unit

private theorem hom_point_ext {b : AugmentedSimplexCategory} (f g : b ⟶ WithInitial.of ⦋0⦌) :
    f = g := by
  cases b with
  | of k => exact Subsingleton.elim (α := k ⟶ ⦋0⦌) f g
  | star => rfl

private theorem eq_map_conePoint (b : AugmentedSimplexCategoryᵒᵖ)
    (t : (aug (Δ[0] : SSet.{u})).obj b) : t = (aug Δ[0]).map (toPoint b.unop).op conePoint := by
  induction b using Opposite.rec with | op b =>
  cases b with
  | of k => exact SSet.stdSimplex.objEquiv.subsingleton.elim _ _
  | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)

/-- A simplex of the right mapping space is determined by its cone. -/
theorem rightCone_injective :
    Function.Injective (rightCone : (rightMappingSpace x y).obj (op n) → _) := by
  let c : Δ[0] ⟶ S := SSet.const x
  have : Mono c := SSet.stdSimplex.isTerminalObj₀.mono_from _
  refine Function.Injective.comp (g := coneOver) (fun s t h => ?_)
    ((mono_iff_injective ((pullback.fst (Export.sliceOverVertexForget y) c).app (op n))).1
      inferInstance)
  refine Subtype.ext (NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun p => ?_))
  rw [eq_map_conePoint b p]
  exact (NatTrans.naturality_apply s.1 _ _).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply t.1 _ _).symm)

/-- Every simplex with last vertex `y` is the cone of a simplex of the slice over `y`. -/
private theorem exists_coneOver_eq (σ : S.obj (op (tensorObjOf n ⦋0⦌)))
    (h : S.map (inr' n ⦋0⦌).op σ = y) :
    ∃ s : (SSet.sliceOverVertex y).obj (op n), coneOver s = σ := by
  refine ⟨⟨{ app := fun b => ↾fun _ => (aug S).map (WithInitial.of n ◁ toPoint b.unop).op σ
             naturality := fun b b' g => ?_ }, ?_⟩, ?_⟩
  · ext
    refine Eq.trans ?_ (Functor.map_comp_apply (aug S) (WithInitial.of n ◁ toPoint b.unop).op
      (WithInitial.of n ◁ g.unop).op σ)
    rw [← op_comp, ← whiskerLeft_comp, hom_point_ext (g.unop ≫ toPoint b.unop) (toPoint b'.unop)]
    rfl
  · intro b p
    induction b using Opposite.rec with | op b =>
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of k =>
      refine ((Functor.map_comp_apply (aug S) (WithInitial.of n ◁ toPoint (.of k)).op
        (inr (WithInitial.of n) (WithInitial.of k)).op σ).symm.trans ?_)
      have e : inr (WithInitial.of n) (WithInitial.of k) ≫ WithInitial.of n ◁ toPoint (.of k) =
          toPoint (.of k) ≫ inr (WithInitial.of n) (WithInitial.of ⦋0⦌) := by
        rw [← id_tensorHom, inr_comp_tensorHom]
      rw [← op_comp, e, op_comp]
      exact (Functor.map_comp_apply (aug S) (inr (WithInitial.of n) (WithInitial.of ⦋0⦌)).op
        (toPoint (.of k)).op σ).trans (congrArg (S.map (SimplexCategory.const k ⦋0⦌ 0).op) h)
  · refine Eq.trans ?_ (Functor.map_id_apply (aug S) (op (WithInitial.of n ⊗ WithInitial.of ⦋0⦌)) σ)
    rw [← op_id, ← whiskerLeft_id, hom_point_ext (𝟙 (WithInitial.of ⦋0⦌)) (toPoint _)]
    rfl

/-- Every simplex with last vertex `y` whose opposite face is constant at `x` is a cone. -/
theorem exists_rightCone_eq (σ : S.obj (op (tensorObjOf n ⦋0⦌)))
    (h₁ : S.map (inr' n ⦋0⦌).op σ = y)
    (h₂ : S.map (inl' n ⦋0⦌).op σ = S.map (SimplexCategory.const n ⦋0⦌ 0).op x) :
    ∃ s : (rightMappingSpace x y).obj (op n), rightCone s = σ := by
  obtain ⟨s, rfl⟩ := exists_coneOver_eq σ h₁
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm s)
    (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.yonedaEquiv.injective ?_)), ?_⟩
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (coneOver_base s).trans h₂
  · refine congrArg coneOver ((SSet.yonedaEquiv_comp _ _).symm.trans ?_)
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

end Published3.Links
