/-
Hopf maps over oriented manifolds whose two functions are exchanged.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Exchange

/-!
# Exchanged functions of Hopf maps over oriented manifolds

The orbifold of a Hopf map over an oriented manifold has the same orientation when the two functions
are exchanged.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfOver.swap`
-/

open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {ψ : M → ℂ × ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The functions of a Hopf map may be exchanged.** -/
theorem QuaternionBundle.IsHopfOver.swap {o : Manifold.Orientation I M}
    (h : F.IsHopfOver o ψ U) :
    F.IsHopfOver o (fun x => (ψ x).swap) fun x => exchangeTurn.trans (U x) where
  toIsHopfBy := h.toIsHopfBy.swap
  isHopfMap := h.isHopfMap.swap
  isHopfSpace := h.isHopfSpace.swap
  isOver := h.isOver

end FurtherProofs.Orbifold
