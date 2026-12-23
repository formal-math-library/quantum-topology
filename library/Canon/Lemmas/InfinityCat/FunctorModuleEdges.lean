import Canon.Lemmas.InfinityCat.FunctorModuleVertices
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule

/-!
# Edges of the module of a monoidal functor

For a symmetric monoidal functor `f : V ⟶ B`, a coCartesian edge of `B`, as a module over `V`, has
coCartesian marked entries, and an object over `{1, …, m}` comes with a coCartesian edge from its
family of `m + 1` objects of `B` to the images of the `m` objects of `V` that act.

## Main results

* `InfinityCat.functorModule.isCoCartesianEdge_marked`
* `InfinityCat.functorModule.exists_edge_toAlgebra`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherNotions

namespace InfinityCat.functorModule

variable {V B : SSet.{u}} {qV : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {f : V ⟶ B}

/-- The marked entries of a coCartesian edge form a coCartesian edge. -/
theorem isCoCartesianEdge_marked (hV : IsSymmetricMonoidal qV) (hB : IsSymmetricMonoidal qB)
    (hf : IsSymMonFunctor qV qB f) {e : (functorModule qB f) _⦋1⦌}
    (he : IsCoCartesianEdge (toBase qB f) e) : IsCoCartesianEdge qB ((marked qB f).app _ e) :=
  (selfModule.isCoCartesianEdge_toBase_iff hB.isCoCartesianFibration _).1
    (isCoCartesianEdge_restrictAlong (isCommutativeModule_selfModule hB) hV hf he).1

/-- The coCartesian edge from the marked entry to the family that acts. -/
theorem exists_edge_toAlgebra {m : ℕ} {w : (functorModule qB f) _⦋0⦌}
    (hw : (toBase qB f).app _ w = NMarked.pt m) :
    ∃ a : B _⦋1⦌, IsCoCartesianEdge qB a ∧
      qB.app _ a = (nerve.edgeMk (MarkedFin.forgetMarked.{u}.app (MarkedFin.of m))).edge ∧
      B.δ 1 a = (marked qB f).app _ w ∧ B.δ 0 a = f.app _ ((toAlgebra qB f).app _ w) := by
  let x : (fibre (selfModule.toBase qB) (NMarked.pt m) : SSet.{u}) _⦋0⦌ :=
    ⟨(pullback.fst (selfModule.toAlgebra qB) f).app _ w, (vertex_mem_fibre_iff _ _ _).2 hw⟩
  obtain ⟨h₁, h₂⟩ := isCoCartesianTransformation_fibreHomotopy (p := qB)
    (α := MarkedFin.forgetMarked.{u}) (MarkedFin.of m)
  refine ⟨_, h₂ x, ?_, ?_, ?_⟩
  · refine (yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg yonedaEquiv ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁))).trans ?_
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · refine (δ_one_component _ x).trans ?_
    refine congrArg (fun φ => φ.app (op ⦋0⦌) x) ((ι₀_comp_assoc _ _).trans
      (congrArg (_ ≫ ·) (TransformationArrows.ι₀_homotopy qB MarkedFin.forgetMarked)))
  · refine (δ_zero_component _ x).trans ?_
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) x) ((ι₁_comp_assoc _ _).trans
      (congrArg (_ ≫ ·) (TransformationArrows.ι₁_homotopy qB MarkedFin.forgetMarked)))).trans ?_
    exact congrArg (fun φ : functorModule qB f ⟶ B => φ.app (op ⦋0⦌) w) pullback.condition

end InfinityCat.functorModule
