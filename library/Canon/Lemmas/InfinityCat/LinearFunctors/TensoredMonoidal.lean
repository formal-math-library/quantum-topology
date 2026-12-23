import Canon.Lemmas.InfinityCat.LinearFunctors.Segal
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredArrows

/-!
# The monoidal infinity-category of a left-tensored infinity-category over the operad

Let `q : M^⊗ ⟶ LM^⊗` be a left-tensored infinity-category.  Its part `C^⊛ ⟶ N(Δᵒᵖ)` over the cuts
is a monoidal infinity-category: the cut functor takes the elementary intervals of `[n]` to the
points of the object `(a, …, a)`.

## Main results

* `InfinityCat.isDeltaMonoidal_operadicMonoidal`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open FurtherTheory.AssociativeCut (simplexIso toSimplexOp cutMap_eq_some_iff)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat

namespace LinearFunctors

/-- The cut of an elementary interval selects one point. -/
theorem cutFunctor_mkOfSucc_fibre {n : SimplexCategory} (i : Fin n.len) (j : Fin 1) :
    (SimplexCategory.cutFunctor.map (SimplexCategory.mkOfSucc i).op).fibre j = [i] := by
  have h (k : Fin n.len) : SimplexCategory.cutMap (SimplexCategory.mkOfSucc i).toOrderHom k =
      some j ↔ k = i := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine (cutMap_eq_some_iff _ k (0 : Fin 1)).trans ?_
    change i.castSucc ≤ k.castSucc ∧ k.succ ≤ i.succ ↔ _
    rw [Fin.castSucc_le_castSucc_iff, Fin.succ_le_succ_iff, and_comm, ← le_antisymm_iff]
  change (List.finRange n.len).filter _ = _
  simp only [Quiver.Hom.unop_op, h]
  rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange i)]
  rfl

/-- The functor from the opposite of `Δ¹` to the algebras of `LM^⊗`. -/
abbrev cutAlgebra : (DeltaN.{u} 1)ᵒᵖ ⥤ ULift.{u} LM :=
  toSimplexOp ⋙ SimplexCategory.cutFunctor ⋙ Ass.toLM ⋙ ULift.upFunctor

end LinearFunctors

open LinearFunctors

variable {M : SSet.{u}} {q : M ⟶ lmNerve.{u}}

/-- The part over the cuts of a left-tensored infinity-category over `LM^⊗` is a monoidal
infinity-category. -/
theorem isDeltaMonoidal_operadicMonoidal (hq : SSet.IsLeftTensored q) :
    IsDeltaMonoidal 1 (operadicMonoidal q) := by
  have sq : IsPullback (pullback.fst (lmAlgebraProj q) cutNerve ≫ pullback.fst q assToLM)
      (operadicMonoidal q) (q ≫ lmNerveIso.hom) (nerveMap cutAlgebra) :=
    (isPullback_operadicMonoidal q).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) lmNerveIso
      (by simp) (by simp) (by simp) rfl
  have hp := ComplementaryLemmas.TensorFunctor.isCoCartesianFibration
    (LeftModuleApproximation.isOMonoidal hq)
  refine ⟨hp.of_isPullback sq, fun I => ?_⟩
  choose F hF using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk (cutAlgebra.map (DeltaN.cellHom I c).op))
  exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (NDelta.cellEdge I)
    (fun c => nerve.edgeMk (cutAlgebra.map (DeltaN.cellHom I c).op))
    (fun c => nerveMap_app_mk₁ cutAlgebra (DeltaN.cellHom I c).op)
    (nerveMap_app_mk₀ cutAlgebra (op (DeltaN.of I)))
    (fun _ => nerveMap_app_mk₀ cutAlgebra (op (DeltaN.corolla 1))) F hF
    (LeftModuleApproximation.isEquivalence_pi_lift hq (y := cutAlgebra.obj (op (DeltaN.of I)))
      (Equiv.piUnique fun k => Fin (I k).len) (fun c => cutAlgebra.map (DeltaN.cellHom I c).op)
      (fun _ => rfl) (fun c j => cutFunctor_mkOfSucc_fibre (c 0) j) hF)

end InfinityCat
