import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.FamilyColimitFinal
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.RightComplete.CoverSystem
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Reindexing towers

Diagrams on a preorder are reindexed along monotone maps, and comparable monotone maps give a
transformation of the reindexed diagrams, whose value at an index is the edge of the inequality
there.

## Main definitions

* `InfinityCat.reindexTransformation`: the transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} {I J : Type u} [Preorder I] [Preorder J]

/-- The maps of a reindexed diagram are those of the diagram. -/
theorem orderEdge_comp_reindex (f : I ⥤ J) {a b : I} (h : a ≤ b)
    (x : ((ihom (nerve J)).obj C) _⦋0⦌) :
    orderEdge h ≫ homOfVertex (((MonoidalClosed.pre (nerveMap f)).app C).app _ x) =
      orderEdge (leOfHom (f.map (homOfLE h))) ≫ homOfVertex x := by
  rw [homOfVertex_pre_app_vertex, ← Category.assoc, orderEdge_comp, orderEdge]
  exact congrArg (· ≫ homOfVertex x) (congrArg _ (ComposableArrows.ext₁ rfl rfl
    (Subsingleton.elim _ _)))

variable {f g : I ⥤ J} (α : f ⟶ g)

variable (C) in
/-- The transformation between the reindexings along comparable monotone maps. -/
def reindexTransformation : (ihom (nerve J)).obj C ⊗ Δ[1] ⟶ (ihom (nerve I)).obj C :=
  precompTransformation C (HigherCat.nerveHomotopyMap α)

theorem ι₀_reindexTransformation :
    ι₀ ≫ reindexTransformation C α = (MonoidalClosed.pre (nerveMap f)).app C :=
  (lift_const_precompTransformation _ _).trans
    (congrArg (fun f => (MonoidalClosed.pre f).app C) (HigherCat.nerveHomotopyMap_ι₀ _))

/-- The values of a reindexed diagram are those of the diagram. -/
theorem evalAt_app_ι₀_reindexTransformation (k : I) (x : ((ihom (nerve J)).obj C) _⦋0⦌) :
    (SSet.evalAt C (nerveEquiv.symm k)).app _ ((ι₀ ≫ reindexTransformation C α).app _ x) =
      (SSet.evalAt C (nerveEquiv.symm (f.obj k))).app _ x := by
  rw [ι₀_reindexTransformation]
  exact (congrArg (fun φ : (ihom (nerve J)).obj C ⟶ C => φ.app (op ⦋0⦌) x)
    (SSet.pre_app_comp_evalAt (nerveMap f) C (nerveEquiv.symm k))).trans
      (congrArg (fun v => (SSet.evalAt C v).app (op ⦋0⦌) x) (nerveEquiv.injective rfl))

theorem ι₁_reindexTransformation :
    ι₁ ≫ reindexTransformation C α = (MonoidalClosed.pre (nerveMap g)).app C :=
  (lift_const_precompTransformation _ _).trans
    (congrArg (fun f => (MonoidalClosed.pre f).app C) (HigherCat.nerveHomotopyMap_ι₁ _))

/-- A map below the identity gives a transformation to the identity. -/
theorem ι₁_reindexTransformation_id {f : I ⥤ I} (α : f ⟶ 𝟭 I) :
    ι₁ ≫ reindexTransformation C α = 𝟙 _ :=
  (ι₁_reindexTransformation α).trans
    (congrArg (fun f => NatTrans.app f C) (MonoidalClosed.pre_id _))

/-- The value of the transformation at a diagram and an index is the edge of the inequality. -/
theorem reindexTransformation_component (x : ((ihom (nerve J)).obj C) _⦋0⦌) (k : I) :
    (lift (SSet.const x) (𝟙 Δ[1]) ≫ reindexTransformation C α) ≫
        SSet.evalAt C (nerveEquiv.symm k) = orderEdge (leOfHom (α.app k)) ≫ homOfVertex x := by
  have e := lift_const_whiskerRight_precompTransformation (E := C)
    (HigherCat.nerveHomotopyMap α) (𝟙 _) x
  rw [id_whiskerRight, Category.id_comp,
    InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex] at e
  refine (congrArg (· ≫ SSet.evalAt C _) e).trans ((SSet.curry_comp_evalAt _ _).trans ?_)
  rw [← Category.assoc]
  refine congrArg (· ≫ homOfVertex x) (SSet.yonedaEquiv.injective ?_)
  rw [orderEdge, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

end InfinityCat
