/-
Interior bounds over orbifolds for sections which satisfy inequalities of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.GradientBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.InteriorBound
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol

/-!
# Interior bounds over orbifolds

Over an orbifold of dimension four let `v` be a section of a metric bundle on an open set, and let
an operator of Dirac type map it to a section which is bounded by `v`.  Then `v` is bounded on
compact subsets by its norm in `L^q`.  If the bound is quadratic in `v`, up to a small multiple of
the gradient, this holds for sections which are small in `L⁴`.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.exists_enorm_le_eLpNorm`: linear inequalities.
* `FurtherProofs.Orbifold.IsParallelSymbol.exists_norm_le_of_gradient`,
  `FurtherProofs.Orbifold.IsParallelSymbol.exists_norm_le_of_eLpNorm_le`: quadratic inequalities.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold.IsParallelSymbol

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin 4 → V →L[ℝ] W} {K O : Set X} {B : ℝ}

/-- Sections on an open set, on the manifold over the orbifold. -/
private theorem exists_cover (F : MetricBundle T V) (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ (L O' : Set (Cover I X)) (C : ℝ≥0), IsCompact L ∧ IsOpen O' ∧ L ⊆ O' ∧
      1 ≤ C ∧ K ⊆ proj '' L ∧ ∀ v : X → V, (∀ x ∈ O, F.IsSmoothAt v x) →
        (∀ y ∈ O', F.cover.IsSmoothAt (v ∘ proj) y ∧ proj y ∈ O ∧
          ∀ i, F.cover.deriv i (v ∘ proj) y = F.deriv i v (proj y)) ∧
        ∀ q, 1 ≤ q → eLpNorm (v ∘ proj) q (T.cover.volume.restrict O') ≤
          C * eLpNorm v q (T.volume.restrict O) := by
  obtain ⟨L, L', hL, -, hLL, hLO, hKL, -, C, hC1, hC⟩ :=
    T.exists_compact_pair hK (hO.interior_eq.symm ▸ hKO)
  refine ⟨L, interior L', C, hL, isOpen_interior, hLL, hC1, hKL, fun v hv => ⟨fun y hy => ?_,
    fun q hq => ?_⟩⟩
  · have h1 := hLO (interior_subset hy)
    exact ⟨MetricBundle.isSmoothAt_proj.1 (hv _ h1), h1, fun i => (hv _ h1).isDiffAt.deriv_proj i⟩
  · have h0 : ContinuousOn (fun x => ‖v x‖) O := fun x hx =>
      (hv x hx).continuousAt_norm.continuousWithinAt
    have h1 := MetricFrame.eLpNorm_comp_proj_le hC1 hC hq
      (h0.aestronglyMeasurable hO.measurableSet)
    rw [eLpNorm_norm v] at h1
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono interior_subset le_rfl)).trans
      (h1.trans_eq' (eLpNorm_norm (v ∘ proj)))

/-- **The interior bound for linear inequalities.** -/
theorem exists_enorm_le_eLpNorm (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hB : 0 ≤ B) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq : q ≠ ⊤) : ∃ C : ℝ≥0, ∀ v : X → V, (∀ x ∈ O, F.IsSmoothAt v x) → ∀ f : ℝ≥0,
      (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤ B * ‖v x‖ + f) →
        ∀ x ∈ K, ‖v x‖ₑ ≤ C * (f + eLpNorm v q (T.volume.restrict O)) := by
  obtain ⟨L, O', D, hL, hO', hLO, hD, hKL, hv⟩ := exists_cover F hK hO hKO
  obtain ⟨C, hC⟩ := InstantonKnot.IsParallelSymbol.exists_enorm_le_eLpNorm h hγ hL hO' hLO hB hq1 hq
  refine ⟨C * D, fun v hs f hf x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hKL hx
  obtain ⟨h1, h2⟩ := hv v hs
  refine (hC _ (fun z hz => (h1 z hz).1) f (fun z hz => ?_) y hy).trans ?_
  · simp only [(h1 z hz).2.2]
    exact hf _ (h1 z hz).2.1
  · rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left' (by exact_mod_cast hD)) (h2 q hq1)

/-- **The interior bound for quadratic inequalities** which hold up to a small multiple of the
gradient. -/
theorem exists_norm_le_of_gradient (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) : ∃ ν : ℝ, 0 < ν ∧ ∀ B δ : ℝ, 0 ≤ B → 0 < δ →
      ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : X → V, (∀ x ∈ O, F.IsSmoothAt v x) →
        (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤
          B * (1 + ‖v x‖ + ‖v x‖ ^ 2) + ν * ∑ i, ‖F.deriv i v x‖) →
          eLpNorm v 4 (T.volume.restrict O) ≤ ε → ∀ x ∈ K, ‖v x‖ ≤ δ := by
  obtain ⟨L, O', D, hL, hO', hLO, hD, hKL, hv⟩ := exists_cover F hK hO hKO
  obtain ⟨ν, hν, hC⟩ := InstantonKnot.IsParallelSymbol.exists_norm_le_of_gradient h hγ hL hO' hLO
  have hD0 : D ≠ 0 := (one_pos.trans_le hD).ne'
  refine ⟨ν, hν, fun B δ hB hδ => ?_⟩
  obtain ⟨ε, hε, hC⟩ := hC B δ hB hδ
  refine ⟨D⁻¹ * ε, by positivity, fun v hs hf hvε x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hKL hx
  obtain ⟨h1, h2⟩ := hv v hs
  refine hC _ (fun z hz => (h1 z hz).1) (fun z hz => ?_) ?_ y hy
  · simp only [(h1 z hz).2.2]
    exact hf _ (h1 z hz).2.1
  · refine (h2 4 (by norm_num)).trans ((mul_le_mul' le_rfl hvε).trans_eq ?_)
    rw [← ENNReal.coe_mul, mul_inv_cancel_left₀ hD0]

/-- **The interior bound for quadratic inequalities.** -/
theorem exists_norm_le_of_eLpNorm_le (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : X → V, (∀ x ∈ O, F.IsSmoothAt v x) →
      (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤ B * (1 + ‖v x‖ + ‖v x‖ ^ 2)) →
        eLpNorm v 4 (T.volume.restrict O) ≤ ε → ∀ x ∈ K, ‖v x‖ ≤ δ := by
  obtain ⟨ν, hν, h1⟩ := h.exists_norm_le_of_gradient hγ hK hO hKO
  obtain ⟨ε, hε, h2⟩ := h1 B δ hB hδ
  exact ⟨ε, hε, fun v hs hf => h2 v hs fun x hx => (hf x hx).trans (le_add_of_nonneg_right
    (mul_nonneg hν.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)))⟩

end FurtherProofs.Orbifold.IsParallelSymbol
