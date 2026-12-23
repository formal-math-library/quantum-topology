/-
Convergence of sections over an orbifold with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize

/-!
# Smooth limits over an orbifold

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.TendstoSmoothlyAt`: convergence with all derivatives near a
  point.
-/

open scoped ENNReal Topology
open Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {ι : Type*} {l : Filter ι}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : ι → X → V} {v : X → V} {x : X}

/-- The sections `u i` tend to `v` with all derivatives near `x`. -/
def TendstoSmoothlyAt (F : MetricBundle T V) (l : Filter ι) (u : ι → X → V) (v : X → V) (x : X) :
    Prop :=
  ∀ (m : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ O ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ O,
    F.orderSize m (fun z => u i z - v z) y ≤ ε

/-- Near a point of convergence the differences are small with their derivatives. -/
theorem TendstoSmoothlyAt.exists_orderSize_le (h : F.TendstoSmoothlyAt l u v x) (m : ℕ) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ O ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ O, F.orderSize m (fun z => u i z - v z) y ≤ ε :=
  h m ε hε

/-- The values converge. -/
theorem TendstoSmoothlyAt.tendsto_apply (h : F.TendstoSmoothlyAt l u v x) :
    Tendsto (fun i => u i x) l (𝓝 (v x)) := by
  refine tendsto_iff_edist_tendsto_0.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨O, hO, h1⟩ := h 0 ε hε
  filter_upwards [h1] with i hi
  rw [edist_eq_enorm_sub]
  exact hi x (mem_of_mem_nhds hO)

end FurtherProofs.Orbifold.MetricBundle
