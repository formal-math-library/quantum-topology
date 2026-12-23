/-
Sections over orbifolds whose derivatives are bounded in a high Lebesgue space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Morrey
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# The inequality of Morrey over orbifolds

Along an ultrafilter sections whose covariant derivatives are bounded in `Lᵖ`, where `p` is greater
than the dimension, converge uniformly on compact sets, since they do so on the manifold over the
orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_forall_enorm_sub_le`: convergence.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sections whose covariant derivatives are bounded in `Lᵖ`** converge uniformly on compact sets
along ultrafilters. -/
theorem exists_forall_enorm_sub_le (F : MetricBundle T V) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : n < p)
    (hp' : p ≠ ⊤) {κ : Type*} {l : Ultrafilter κ} {g : κ → X → V} {L : Set X} (hL : IsCompact L)
    (hg : ∀ x ∈ L, ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ i in l,
      (∀ y ∈ U, F.IsSmoothAt (g i) y ∧ ‖g i y‖ₑ ≤ K) ∧
        eLpNorm (F.gradient (g i)) p (T.volume.restrict U) ≤ K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ L, ‖g i x - g j x‖ₑ ≤ ε := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := Cover I X)
  obtain ⟨K₁, hK₁, -, hLK⟩ := exists_isCompact_cover (I := I) hL isOpen_univ (subset_univ L)
  suffices h : ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, ∀ y ∈ K₁ ∩ proj ⁻¹' L,
      ‖(g i ∘ proj) y - (g j ∘ proj) y‖ₑ ≤ ε by
    obtain ⟨s, hs, h⟩ := h
    refine ⟨s, hs, fun i hi j hj x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hLK hx
    exact h i hi j hj y ⟨interior_subset hy, hx⟩
  refine F.cover.exists_forall_enorm_sub_le hp1 hp hp'
    (hK₁.inter_right (hL.isClosed.preimage continuous_proj)) (fun y hy => ?_) hε
  obtain ⟨U, hU, K, hK, hgK⟩ := hg (proj y) hy.2
  obtain ⟨N, hN, hNU, hNc⟩ := local_compact_nhds (continuous_proj.continuousAt (x := y) hU)
  obtain ⟨C, hC, hCN⟩ := T.exists_map_restrict_le hNc
  refine ⟨N, hN, C * K, ENNReal.mul_ne_top ENNReal.coe_ne_top hK, hgK.mono fun i hi => ?_⟩
  have hN' : proj '' N ⊆ U := image_subset_iff.2 hNU
  refine ⟨fun z hz => ⟨isSmoothAt_proj.1 (hi.1 _ (hNU hz)).1, (hi.1 _ (hNU hz)).2.trans
    (le_mul_of_one_le_left zero_le (by exact_mod_cast hC))⟩, ?_⟩
  have h1 : AEStronglyMeasurable (fun x => ‖F.gradient (g i) x‖) (T.volume.restrict (proj '' N)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx => ((hi.1 x
      (hN' hx)).1.gradient.continuousAt_norm).continuousWithinAt)
      (hNc.image continuous_proj).measurableSet
  calc eLpNorm (F.cover.gradient (g i ∘ proj)) p (T.cover.volume.restrict N)
      = eLpNorm ((fun x => ‖F.gradient (g i) x‖) ∘ proj) p (T.cover.volume.restrict N) := by
        rw [← eLpNorm_norm]
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem hNc.measurableSet] with z hz
        refine congrArg norm (PiLp.ext fun j => ?_)
        exact (hi.1 _ (hNU hz)).1.isDiffAt.deriv_proj j
    _ ≤ C * eLpNorm (fun x => ‖F.gradient (g i) x‖) p (T.volume.restrict (proj '' N)) :=
        MetricFrame.eLpNorm_comp_proj_le hC hCN hp1.le h1
    _ ≤ C * K := by
        rw [eLpNorm_norm]
        gcongr
        exact (eLpNorm_mono_measure _ (Measure.restrict_mono hN' le_rfl)).trans hi.2

end FurtherProofs.Orbifold.MetricBundle
