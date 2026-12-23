/-
The homology class of the singular simplex of a loop, in every universe.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The singular simplex of a loop

The singular 1-simplex of a loop is a cycle, and its homology class is the value of the additive
map `Hurewicz.loopClass` on the class of the loop in the fundamental group.

## Main results

* `Published2.Homology.isCycle_ofSimplex_loop`: the singular simplex of a loop is a cycle.
* `Published2.Homology.cycleClass_ofSimplex_loop`: its class.
* `Published2.Homology.cycleClass_ofSimplex_eq_of_homotopic`: homotopic loops have one class.
* `Published2.Homology.cycleClass_ofSimplex_trans`: the class of a concatenation.
-/

universe u

open AlgebraicTopology

namespace Published2.Homology

variable {X : Type u} [TopologicalSpace X]

/-- The chain of the singular 1-simplex of a loop is a cycle. -/
theorem isCycle_ofSimplex_loop {x : X} (γ : Path x x) :
    IsCycle ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
      (γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))) := by
  rw [isCycle_succ_iff, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two]
  have h (σ : C(stdSimplex ℝ (Fin 2), X))
      (hσ : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0)) :
      σ.comp (stdFace 0) = σ.comp (stdFace 1) := by
    ext t
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stdFace_zero_apply,
      stdFace_zero_apply]
    exact hσ
  rw [h _ (γ.target.trans γ.source.symm)]
  simp

/-- The homology class of the singular 1-simplex of a loop is the homology class of the loop. -/
theorem cycleClass_ofSimplex_loop {x : X} (γ : Path x x) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
        (γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))) =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  have hc := isCycle_ofSimplex_loop γ
  apply (ModuleCat.mono_iff_injective
    ((Hurewicz.chains X (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyι 1)).1 inferInstance
  rw [Hurewicz.homologyι_loopClass_mk, cycleClass_of_isCycle ℤ 1 _ hc]
  have h := congrArg (fun f => f.hom
    (((singularChainComplexB ℤ X).sc 1).moduleCatCyclesIso.inv.hom ⟨_, hc⟩))
    ((Hurewicz.chains X (ModuleCat.of ℤ (ULift.{u} ℤ))).homology_π_ι 1)
  exact h.trans (congrArg ((Hurewicz.chains X (ModuleCat.of ℤ (ULift.{u} ℤ))).pOpcycles 1).hom
    (iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc))

/-- The singular 1-simplices of homotopic loops have the same homology class. -/
theorem cycleClass_ofSimplex_eq_of_homotopic {x : X} {γ γ' : Path x x} (h : γ.Homotopic γ') :
    cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
        (γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
        (γ'.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))) := by
  rw [cycleClass_ofSimplex_loop, cycleClass_ofSimplex_loop]
  exact congrArg (fun q => Hurewicz.loopClass _ x (Additive.ofMul (FundamentalGroup.fromPath q)))
    (Quotient.sound h)

/-- The homology class of a concatenation of loops is the sum of their classes. -/
theorem cycleClass_ofSimplex_trans {x : X} (γ γ' : Path x x) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
        ((γ.trans γ').toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
        (γ'.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))) +
      cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
        (γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _)))) := by
  rw [cycleClass_ofSimplex_loop, cycleClass_ofSimplex_loop, cycleClass_ofSimplex_loop]
  exact map_add (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x)
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')))
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

end Published2.Homology
