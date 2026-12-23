/-
A circle map that induces a homomorphism turns equally often along loops of value one.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Topology.CircleClass
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Turns of a circle map along meridians

Let a map `p` to the circle induce a surjection `φ` of a fundamental group onto the integers up to
one of the two identifications of the group of the circle with `ℤ`.  Then there is one number
`d = ±1` such that along every closed curve of value `1` the map has a continuous angle that
grows by `d` turns (`Circle.exists_common_turn`).
-/

open FundamentalGroup Real

noncomputable section

namespace Circle

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]

/-- **A common number of turns.**  If `e ∘ p⁎ = φ` for an isomorphism `e` of the group of the
circle with `ℤ`, then along all closed curves `c i` of value `1` the angle of `p` grows by the
same number `d = ±1` of turns. -/
theorem exists_common_turn {ι : Type*} (p : C(X, Circle)) (x : X)
    (φ : FundamentalGroup X x →* Multiplicative ℤ)
    (e : FundamentalGroup Circle (p x) ≃* Multiplicative ℤ)
    (he : ∀ g, e (FundamentalGroup.map p x g) = φ g)
    (c : ι → ℝ → X) (hc : ∀ i, Continuous (c i))
    (hper : ∀ i, Function.Periodic (c i) (2 * π))
    (hφ : ∀ i (y : X) (γ : Path y y), (∀ s : unitInterval, γ s = c i (2 * π * s)) →
      ∀ δ : Path y x,
        φ (fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd 1) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ i, ∃ θ : ℝ → ℝ, Continuous θ ∧
      θ (2 * π) = θ 0 + (d : ℝ) * (2 * π) ∧ ∀ s, Circle.exp (θ s) = p (c i s) := by
  let a : Multiplicative ℤ ≃* Multiplicative ℤ := e.symm.trans (fundamentalGroupEquiv (p x))
  have hunit : IsUnit (Multiplicative.toAdd (a (Multiplicative.ofAdd 1))) := by
    refine IsUnit.of_mul_eq_one (Multiplicative.toAdd (a.symm (Multiplicative.ofAdd 1))) ?_
    have h : Multiplicative.ofAdd (1 : ℤ) = a (Multiplicative.ofAdd 1) ^
        Multiplicative.toAdd (a.symm (Multiplicative.ofAdd 1)) := by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, a.apply_symm_apply]
    have h' := congrArg Multiplicative.toAdd h
    rwa [toAdd_ofAdd, toAdd_zpow, smul_eq_mul, eq_comm, mul_comm] at h'
  refine ⟨_, Int.isUnit_iff.1 hunit, fun i => ?_⟩
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ((p.comp ⟨c i, hc i⟩ : C(ℝ, Circle))) 0 (Complex.arg (p (c i 0))) (Circle.exp_arg _)
  have hθ' : ∀ s, Circle.exp (θ s) = p (c i s) := fun s => congrFun hθ s
  refine ⟨θ, θ.continuous, ?_, hθ'⟩
  let γ : Path (c i 0) (c i 0) :=
    { toFun := fun s => c i (2 * π * s)
      continuous_toFun := (hc i).comp (by fun_prop)
      source' := by simp
      target' := by simpa using hper i 0 }
  have δ : Path (c i 0) x := PathConnectedSpace.somePath _ _
  have h1 := hφ i _ γ (fun _ => rfl) δ
  set g := fundamentalGroupMulEquivOfPath δ
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) with hg
  have h2 : fundamentalGroupEquiv (p x) (FundamentalGroup.map p x g) =
      a (Multiplicative.ofAdd 1) := by
    rw [← h1, ← he]
    simp [a]
  rw [hg, map_fundamentalGroupMulEquivOfPath, fundamentalGroupEquiv_mulEquivOfPath] at h2
  have h3 := (fundamentalGroupEquiv_apply_eq_iff (γ.map p.continuous)
    ⟨fun s => θ (2 * π * s), θ.continuous.comp (by fun_prop)⟩ (fun s => hθ' _)
    (Multiplicative.toAdd (a (Multiplicative.ofAdd 1)))).1 (by rw [ofAdd_toAdd]; exact h2)
  simpa using h3

end Circle
