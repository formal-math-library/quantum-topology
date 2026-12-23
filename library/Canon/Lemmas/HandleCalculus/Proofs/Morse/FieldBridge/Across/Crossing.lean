/-
A single transverse connection in normalised boxes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Orbits

/-!
# A normalised crossing

A single transverse connection from a centre `l` to a centre `k` is normalised when it leaves `l`
in the direction `1` and meets the first circle of `k` at `1`; the function rises at unit speed
over a band of values just below that of `k` which the boxes avoid; and the transition `G` from
the side of the box of `k` to that of `l` has a standard linear part: it sends the circle and the
first normal direction to `κ` and `κ i` in the normal plane of the end of the orbit, and a
direction `(σ, ν i)` to the axis.

## Main definitions

* `HandleCalculus.Cerf.IsCrossing g a b W ψ c u₀ l k v v' G`.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {m : ℕ}

/-- A family with a single transverse connection at `u₀`, normalised. -/
structure IsCrossing (g : M → ℝ) (a b : ℝ) (W : ℝ → M → EuclideanSpace ℝ (Fin 4))
    (ψ : ℝ → ℝ → M → M) (c : Fin m → ℂ × ℂ → M) (u₀ : ℝ) (l k : Fin m) (v v' : ℝ)
    (G : ℝ × ℂ → ℝ × ℂ) : Prop where
  /-- The family. -/
  family : IsOrderedFamily g a b W ψ c
  /-- The connection. -/
  connection : IsConnection (ψ u₀) (c l) (c k) 1
  /-- It is the only one. -/
  only : ∀ l' k' e, IsConnection (ψ u₀) (c l') (c k') e → l' = l ∧ k' = k ∧ e = 1
  /-- The band lies above the lower level. -/
  lt : a < v
  /-- The band. -/
  lt' : v < v'
  /-- The band lies below the end. -/
  lt_centre : v' < g (c k 0)
  /-- The band lies above the start. -/
  below : g (c l 0) < v
  /-- There is no critical value from the band to the end. -/
  regular : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∉ Ico v (g (c k 0))
  /-- The band is crossed at unit speed. -/
  unit : ∀ x, g x ∈ Icc v v' → differential (𝓡 4) 𝓘(ℝ, ℝ) g x (W u₀ x) = 1
  /-- The boxes avoid the band. -/
  boxes : ∀ i, ∀ p ∈ boxDomain, g (c i p) ∉ Icc v v'
  /-- The connection meets the first circle at `1` and is transverse, the direction of the angle
  going to the imaginary axis. -/
  coord : ∃ (t : ℝ) (γ : ℝ × ℝ → ℂ × ℂ) (D : ℝ × ℝ →L[ℝ] ℂ),
    ContDiffAt ℝ ∞ γ (u₀, 0) ∧ γ (u₀, 0) = (1, 0) ∧
    (∀ᶠ q in 𝓝 (u₀, 0), c k (γ q) = ψ q.1 t (c l (0, (Circle.exp q.2 : ℂ)))) ∧
    HasFDerivAt (fun q => (γ q).2) D (u₀, 0) ∧
    (D (1, 0)).re ≠ 0 ∧ (D (0, 1)).re = 0 ∧ D (0, 1) ≠ 0
  /-- The transition is smooth near the crossing. -/
  smooth : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ G q
  /-- It sends the crossing to the crossing. -/
  map_zero : G 0 = 0
  /-- It follows the orbits. -/
  orbit : ∀ᶠ q in 𝓝 0, ∃ t,
    ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2)) = c l ((G q).2, (Circle.exp (G q).1 : ℂ))
  /-- Its linear part. -/
  frame : ∃ (D : ℝ × ℂ →L[ℝ] ℝ × ℂ) (σ ν κ : ℝ), HasFDerivAt G D 0 ∧ 0 < ν ∧ 0 < κ ∧
    (D (1, 0)).2 = κ ∧ (D (0, 1)).2 = κ * Complex.I ∧ D (σ, ν * Complex.I) = (1, 0)

end HandleCalculus.Cerf

end
