/-
Surgeries on two points of four-manifolds over a space are undone.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Undo.Exchange
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Undo.Maps

/-!
# Surgeries on two points are undone over a space

A surgery on two points of a connected four-manifold over a space `K` is undone by one on a circle
over `K`, as far as closed curves see it, if the map to `K` is onto on paths.

## Main results

* `FurtherTheorems.StableTheory.IsPointStep.isLoopStep`: the surgery on a circle.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {K : Type*} [TopologicalSpace K] {A B : FourOver K}

/-- **Surgeries on two points are undone** by surgeries on circles. -/
theorem IsPointStep.isLoopStep [ConnectedSpace A.space.carrier] (hs : IsPointStep A B)
    (hA : SurjectiveOnPaths A.map) : IsLoopStep B A := by
  obtain ⟨T, F, h, e, hm⟩ := hs
  let a : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨φ, ψ, k, σ, h₀, h₁, hφ, hψ, hF, hσ⟩ := exists_maps_const e hm hA a
  obtain ⟨T', F', h', i, r, e', hi, hii, hr, hcore, hh, hnull⟩ := exists_undo e a σ
  obtain ⟨ρ, F'', e''⟩ := e'.exists_isExchange
  refine ⟨_, _, h', e'', sameOnLoops_of_undo e hm e'' ?_
    (.of_continuous_injective_isOpenMap hi.contMDiff.continuous hii hi.isOpenMap) hr hcore
    (circleCore_circleTube T' ρ ▸ hh)⟩
  obtain ⟨y, hy⟩ := (hnull φ ψ k h₀ h₁ hψ hF hσ ⟨fun θ => T' (θ, 0),
    e'.isLocalDiffeomorph_source.contMDiff.continuous.comp (by fun_prop)⟩ fun _ => rfl).comp_left
      (⟨unitPoint, unitPoint.continuous⟩ : C(Circle, _))
  refine ⟨y, (hφ.comp (.refl _)).trans ?_⟩
  convert hy using 1
  ext θ
  show φ (T' (unitPoint θ, ρ 0)) = φ (T' (unitPoint θ, 0))
  rw [map_zero]

end FurtherTheorems.StableTheory

end
