import Canon.Lemmas.InfinityCat.LeftModuleFamily.CoCartesianCriterion
import Canon.Lemmas.InfinityCat.TensorPairingExistence.LimitSquares
import Canon.Lemmas.FurtherNotions.SelfModule.Basic

/-!
# The pairing of left modules with objects preserves coCartesian edges

A pairing `(N, m) ↦ N ⊗ m` sends a pair of a coCartesian edge of left modules and a coCartesian
edge of the module to a coCartesian edge: the families `(c, A, …, A, N, m)` are coCartesian, and
so are the ends of coCartesian edges out of them.

## Main results

* `InfinityCat.pairingPairs.IsTensor.isCoCartesianEdge_map`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  MorphismProperty
open MonoidalClosed (curry uncurry)

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- Left modules in `q` and a module with the same image in pointed finite sets: the hypotheses
of the criterion for coCartesian pairs. -/
theorem pairingPairs.isCoCartesianEdge_set_iff (h : IsCommutativeModule q s r)
    (e : (pairingPairs q s r A) _⦋1⦌) :
    IsCoCartesianEdge (pairingPairs.set q s r A) e ↔
      IsCoCartesianEdge
          (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
          ((pairingPairs.module q s r A).app _ e) ∧
        IsCoCartesianEdge s ((pairingPairs.object q s r A).app _ e) :=
  have hV := FurtherNotions.isCommutativeModule_selfModule h.isSymmetricMonoidal
  bilinearDomain.isCoCartesianEdge_toBase_iff
    (leftModuleFamily.toAlgebra_comp q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (leftModuleFamily.isCoCartesianFibration_toBase A hV)
    (leftModuleFamily.isCoCartesianEdge_toAlgebra A hV) h e

namespace pairingPairs.IsTensor

variable {P : modulePairs
    (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A) s r ⟶
  leftModuleFamily q s r A}

/-- **A pairing sends coCartesian edges of pairs to coCartesian edges.** -/
theorem isCoCartesianEdge_map (h : IsCommutativeModule q s r) (hP : pairingPairs.IsTensor h P)
    (e : (pairingPairs q s r A) _⦋1⦌) (he : IsCoCartesianEdge (pairingPairs.set q s r A) e) :
    IsCoCartesianEdge (leftModuleFamily.toBase q s r A) (P.app _ e) := by
  obtain ⟨⟨-, hPa, -⟩, F, hF, hFP⟩ := hP
  have hV := FurtherNotions.isCommutativeModule_selfModule h.isSymmetricMonoidal
  obtain ⟨hN, hm⟩ := (pairingPairs.isCoCartesianEdge_set_iff h e).1 he
  have hc : IsCoCartesianEdge q ((leftModuleFamily.toAlgebra q s r A).app _ (P.app _ e)) :=
    (congrArg (fun φ : pairingPairs q s r A ⟶ V => IsCoCartesianEdge q (φ.app _ e)) hPa).mpr
      (leftModuleFamily.isCoCartesianEdge_toAlgebra A hV _ hN)
  refine leftModuleFamily.isCoCartesianEdge_of_components A h _ (fun k => ?_) hc
  let x : Δ[1] ⟶ NDelta.{u} 1 ⊗ pairingPairs q s r A :=
    lift (SSet.const k) (SSet.yonedaEquiv.symm e)
  have hy : ∀ {Z : SSet.{u}} (y : Δ[1] ⟶ Z),
      SSet.yonedaEquiv (lift (SSet.const k) y : Δ[1] ⟶ NDelta.{u} 1 ⊗ Z) =
        ((NDelta.{u} 1).σ 0 k, SSet.yonedaEquiv y) := fun y => by
    refine Prod.ext ?_ rfl
    exact congrArg (fun ρ : ⦋1⦌ ⟶ ⦋0⦌ => (NDelta.{u} 1).map ρ.op k) (Subsingleton.elim _ _)
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  -- the family is coCartesian along the edge, and so are its images
  have hfam : IsCoCartesianEdge s (SSet.yonedaEquiv (x ≫ F)) := by
    refine hF.isCoCartesianEdge h x ?_ ?_
    · rw [lift_whiskerLeft_assoc, SSet.yonedaEquiv_comp, hy, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact leftModuleFamily.isCoCartesianEdge_value A hV _ hN k
    · rw [lift_snd_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hm
  obtain ⟨H, hHc, rfl, hH₁, -, -⟩ := hasCoCartesianEdges_iff.1 hFP
  have hend := isCoCartesianEdge_app_end h.isCoCartesianFibration.1 H (SSet.yonedaEquiv x)
    (by rwa [← SSet.yonedaEquiv_comp]) hHc
  rw [hH₁, ← SSet.yonedaEquiv_comp, lift_whiskerLeft_assoc, SSet.yonedaEquiv_comp, hy,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hend
  exact hend

end pairingPairs.IsTensor

end InfinityCat
