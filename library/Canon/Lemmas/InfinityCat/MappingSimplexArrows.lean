import Canon.Lemmas.InfinityCat.MappingSimplexPairs

/-!
# The cell of an arrow in a mapping simplex

An arrow `f : a ⟶ b` gives in the mapping simplex of a contravariant diagram `G` a homotopy from the
simplices of `G a` pushed forward to `G b` to those simplices themselves.

## Main definitions and results

* `InfinityCat.diagramMappingSimplex.arrowCell G f`: the homotopy.
* `InfinityCat.diagramMappingSimplex.ι₀_arrowCell`, `ι₁_arrowCell`: its two ends.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.diagramMappingSimplex

variable {C : Type u} [Category.{v} C] (G : C ⥤ SSet.{max u v}) {a b : C} (f : a ⟶ b)

/-- The chain of an arrow along a constant simplex of the interval is constant. -/
theorem map_mk₁_eq_const {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{max u v}).obj d) (n : Fin 2)
    (ht : ∀ i, (SSet.stdSimplex.objEquiv t).toOrderHom i = n) :
    (nerve Cᵒᵖ).map (SSet.stdSimplex.objEquiv t).op (ComposableArrows.mk₁ f.op) =
      (Functor.const _).obj ((ComposableArrows.mk₁ f.op).obj n) := by
  refine CategoryTheory.Functor.ext (fun i => congrArg (ComposableArrows.mk₁ f.op).obj (ht i))
    fun i j φ => ?_
  have key : ∀ (p q : Fin 2) (hp : p = n) (hq : q = n) (g : p ⟶ q),
      (ComposableArrows.mk₁ f.op).map g = eqToHom (congrArg _ hp) ≫ 𝟙 _ ≫
        eqToHom (congrArg _ hq.symm) := by
    rintro p q rfl rfl g
    rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  exact key _ _ (ht i) (ht j) ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone.functor.map φ)

/-- The cell of an arrow `f : a ⟶ b`: a homotopy between the simplices of `G a` and their images
in `G b`. -/
noncomputable def arrowCell : G.obj a ⊗ (Δ[1] : SSet.{max u v}) ⟶ diagramMappingSimplex G :=
  chainCell G (ComposableArrows.mk₁ f.op)

/-- The cell of an arrow starts with the simplices pushed forward along it. -/
theorem ι₀_arrowCell : SSet.ι₀ ≫ arrowCell G f = G.map f ≫ inclusion G b := by
  ext d s
  exact Sigma.ext (map_mk₁_eq_const f _ 0 fun i => rfl) (heq_of_eq rfl)

/-- The cell of an arrow ends with the simplices themselves. -/
theorem ι₁_arrowCell : SSet.ι₁ ≫ arrowCell G f = inclusion G a := by
  ext d s
  refine Sigma.ext (map_mk₁_eq_const f _ 1 fun i => rfl) (heq_of_eq ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id a) d) s

end InfinityCat.diagramMappingSimplex
