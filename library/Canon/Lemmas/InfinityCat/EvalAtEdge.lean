import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Evaluation at an edge of the source

An edge of `K` joins the evaluations at its ends of the maps from `K` to `C`; the component of
this homotopy at a map is the image of the edge.

## Main definitions

* `InfinityCat.evalAtEdge C e`: the homotopy between the evaluations at the ends of an edge `e`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K : SSet.{u}} (C : SSet.{u})

/-- The homotopy between the evaluations at the ends of an edge of the source. -/
def evalAtEdge {v w : K _⦋0⦌} (e : SSet.Edge v w) : (ihom K).obj C ⊗ Δ[1] ⟶ C :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) ≫ (ihom.ev K).app C

/-- It starts at evaluation at the source of the edge. -/
theorem ι₀_evalAtEdge {v w : K _⦋0⦌} (e : SSet.Edge v w) :
    ι₀ ≫ evalAtEdge C e = SSet.evalAt C v := by
  rw [evalAtEdge, SSet.evalAt, ← Category.assoc, comp_lift, ι₀_fst, ι₀_snd_assoc, const_comp]
  refine congrArg (fun k => lift (SSet.const k) _ ≫ _) (Eq.trans ?_ e.src_eq)
  refine congrArg (K.map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_))))
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  rfl

/-- It ends at evaluation at the target of the edge. -/
theorem ι₁_evalAtEdge {v w : K _⦋0⦌} (e : SSet.Edge v w) :
    ι₁ ≫ evalAtEdge C e = SSet.evalAt C w := by
  rw [evalAtEdge, SSet.evalAt, ← Category.assoc, comp_lift, ι₁_fst, ι₁_snd_assoc, const_comp]
  refine congrArg (fun k => lift (SSet.const k) _ ≫ _) (Eq.trans ?_ e.tgt_eq)
  refine congrArg (K.map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_))))
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  rfl

/-- The component of the evaluations at an edge is the image of that edge. -/
theorem component_evalAtEdge {v w : K _⦋0⦌} (e : SSet.Edge v w) (t : ((ihom K).obj C) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ evalAtEdge C e) =
      (homOfVertex t).app _ e.edge := by
  have h : lift (SSet.const t) (𝟙 Δ[1]) ≫ evalAtEdge C e =
      SSet.yonedaEquiv.symm e.edge ≫ homOfVertex t := by
    rw [homOfVertex, MonoidalClosed.uncurry_eq, evalAtEdge, comp_lift_assoc, lift_snd_assoc,
      lift_fst, Category.id_comp]
    simp only [← Category.assoc]
    congr 1
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

end InfinityCat
