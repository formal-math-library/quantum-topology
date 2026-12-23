/-
Isotopies and crossings of tubes in a level with given circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node

/-!
# Crossings of tubes through circles in a level

In a level `S` let the circles `A` be the cores of a system of tubes `K`.  Tubes off `A` are
carried into one another by isotopies off `A` and by crossings: in a straight piece of one tube of
`K` an arc on the line `y = -3` is pushed through the core to the graph of `slideGraph`.  These
are the moves in the level which are carried down by a field to isotopies and slides.

## Main definitions

* `HandleCalculus.Cerf.AreIsotopicTubes S T T'`: isotopic systems of tubes in `S`;
* `HandleCalculus.Cerf.crossingDomain`, `crossingMap`: the square over an interval of the axis;
* `HandleCalculus.Cerf.IsCrossingTubes S K T T'`: one crossing through a core of `K`;
* `HandleCalculus.Cerf.IsLevelMove S K`: an isotopy off the cores or a crossing.
-/

noncomputable section

open Set Filter Metric Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {m n : ℕ}

/-- The systems of tubes are isotopic among systems of tubes in the set. -/
def AreIsotopicTubes (S : Set M) (T T' : Fin m → ℝ × ℂ → M) : Prop :=
  ∃ H : ℝ → Fin m → ℝ × ℂ → M,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
    (∀ u, IsTubeSystem S (H u)) ∧ H 0 = T ∧ H 1 = T'

/-- The cores of tubes. -/
def tubeCores (K : Fin n → ℝ × ℂ → M) : Set M := ⋃ j, range fun t : ℝ => K j (t, 0)

/-- The square over the interval in which a crossing takes place. -/
def crossingDomain : Set (ℂ × ℝ) := {p | |p.1.re| < 8 ∧ |p.1.im| < 8 ∧ |p.2| < 1}

/-- A straight piece of a tube about the axis: at the time `t₀`, of the length `2 |μ|`, the
normal plane scaled and turned by `c` after `σ`. -/
def crossingMap (K : ℝ × ℂ → M) (t₀ μ : ℝ) (c : ℂ) (σ : ℂ → ℂ) (p : ℂ × ℝ) : M :=
  K (t₀ + μ * p.2, c * σ p.1)

/-- The tube `i` crosses the core of a tube of `K`: in a straight piece about this core it runs
over `y = -3`, with `x = 16 s`, and afterwards over the graph of `slideGraph`. -/
def IsCrossingTubes (S : Set M) (K : Fin n → ℝ × ℂ → M) (T T' : Fin m → ℝ × ℂ → M) : Prop :=
  IsTubeSystem (S \ tubeCores K) T ∧ IsTubeSystem (S \ tubeCores K) T' ∧
    ∃ (i : Fin m) (j : Fin n) (t₀ μ : ℝ) (c : ℂ) (σ : ℂ → ℂ),
      μ ≠ 0 ∧ |μ| ≤ 1 ∧ c ≠ 0 ∧ (σ = id ∨ σ = starRingEnd ℂ) ∧
      (∀ k, k ≠ i → T' k = T k) ∧
      (∀ k, k ≠ i → Disjoint (crossingMap (K j) t₀ μ c σ '' crossingDomain)
        (T k '' (univ ×ˢ closedBall (0 : ℂ) 1))) ∧
      (∀ s w, ‖w‖ ≤ 1 → T i (s, w) ∈ crossingMap (K j) t₀ μ c σ '' crossingDomain →
        ∃ (x : ℝ) (k : ℤ), |x| < 8 ∧ s = x / 16 + k * (2 * Real.pi)) ∧
      (∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 →
        T i (x / 16, w) = crossingMap (K j) t₀ μ c σ (⟨x, -3 + w.re / 8⟩, w.im / 8) ∧
        T' i (x / 16, w) =
          crossingMap (K j) t₀ μ c σ (⟨x, slideGraph x + w.re / 8⟩, w.im / 8)) ∧
      ∀ s w, ‖w‖ ≤ 1 → (∀ k : ℤ, 4 / 16 ≤ |s - k * (2 * Real.pi)|) → T' i (s, w) = T i (s, w)

/-- One move of tubes off the cores of `K` in the level. -/
def IsLevelMove (S : Set M) (K : Fin n → ℝ × ℂ → M) (T T' : Fin m → ℝ × ℂ → M) : Prop :=
  AreIsotopicTubes (S \ tubeCores K) T T' ∨ IsCrossingTubes S K T T'

end HandleCalculus.Cerf

end
