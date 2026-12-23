/-
The Poincaré dual of a link in a closed oriented 3-manifold, modulo two.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Bordism.PoincareDual
import Canon.Lemmas.SingularCohomology.LoopClassKronecker
import Canon.FurtherTheorems.Hurewicz

/-!
# The Poincaré dual of a link modulo two

The cup product of a cocycle of degree one modulo two with the integral Poincaré dual of a link
takes on the fundamental class the value of the cocycle on the link.

## Main definitions

* `InstantonFloer.Admissible.componentLoop L k`: the component `k` of a link, as a loop.

## Main results

* `InstantonFloer.Admissible.linearCombination_cochainCup_eq_sum`: the value on the link.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

/-- The component `k` of a link as a loop: `t ↦ L k (2πt)` for `t` in the unit interval. -/
def componentLoop {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {n : ℕ} (L : Knot.Link (𝓡 3) Y n) (k : Fin n) : Path (L k 0) (L k 0) where
  toFun t := L k (2 * Real.pi * t)
  continuous_toFun := (L.contMDiff k).continuous.comp (by fun_prop)
  source' := by simp
  target' := by simpa using L.periodic k 0

/-- The value of a cocycle of degree one on the homology class of a loop, for any coefficients. -/
private theorem kronecker_loopHomologyClass {X : Type} [TopologicalSpace X] {A : Type}
    [AddCommGroup A] {x : X} (γ : Path x x) (φ : singularCocyclesB ℤ X A 1) :
    singularCohomologyB.kronecker ℤ X A 1 (Submodule.Quotient.mk φ)
        (FurtherTheorems.loopHomologyClass (.mk γ)) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) := by
  have h : FurtherTheorems.loopSimplex γ = SingularSimplex.ofPath γ := by
    rw [FurtherTheorems.loopSimplex_eq]
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.toMap_ofPath]
    rfl
  refine (kronecker_mk_cycleClass_symm φ (Finsupp.single (FurtherTheorems.loopSimplex γ) 1)
    ?_).trans ?_
  · rw [FurtherTheorems.loopSimplex_eq]
    exact (Hurewicz.cycleClass_single_pathSimplex γ).1
  · rw [Finsupp.linearCombination_single, one_smul, h]

/-- **The dual class modulo two.**  Let `α` be a cocycle of the integral Poincaré dual of a link.
The cup product of a cocycle `φ` of degree one modulo two with the reduction of `α` takes on the
fundamental class the value of `φ` on the link. -/
theorem linearCombination_cochainCup_eq_sum {Y : BordismB.ClosedOrientedManifold 3} {n : ℕ}
    {L : Knot.Link (𝓡 3) Y.carrier n} {α : singularCocyclesB ℤ Y.carrier ℤ 2}
    (h : BordismB.ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 2) Y
      (Submodule.Quotient.mk α) (∑ k, FurtherTheorems.loopHomologyClass (.mk (componentLoop L k))))
    {μ : singularChain Y.carrier 3} (hμ : Manifold.IsFundamentalCycle Y.orientation μ)
    {φ : singularCochain Y.carrier (ZMod 2) 1}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) Y.carrier (ZMod 2) 1) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 φ
      fun σ => ((α : singularCochain Y.carrier ℤ 2) σ : ZMod 2)) μ =
        ∑ k, φ (SingularSimplex.ofPath (componentLoop L k)) := by
  have hφ' : φ ∈ singularCocyclesB ℤ Y.carrier (ZMod 2) 1 := hφ
  have h1 := (h.kronecker_eq ⟨φ, hφ'⟩).trans (Y.kronecker_mk_fundamentalClass _ hμ)
  have h2 : (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 φ
      fun σ => ((α : singularCochain Y.carrier ℤ 2) σ : ZMod 2)) =
      cochainCup (LinearMap.lsmul ℤ (ZMod 2)).flip 1 2 φ (α : singularCochain Y.carrier ℤ 2) :=
    funext fun σ => (mul_comm _ _).trans (zsmul_eq_mul _ _).symm
  rw [h2]
  refine h1.symm.trans ((map_sum (singularCohomologyB.kronecker ℤ Y.carrier (ZMod 2) 1
    (Submodule.Quotient.mk ⟨φ, hφ'⟩)) _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
  exact kronecker_loopHomologyClass _ ⟨φ, hφ'⟩

end InstantonFloer.Admissible
