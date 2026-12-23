/-
Limits of sequences of sections over an orbifold with summable differences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.CauchyLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothLimits

/-!
# Limits of Cauchy sequences over an orbifold

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_tendstoSmoothlyAt`.
-/

open scoped ENNReal NNReal Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {u : ℕ → X → V}

/-- **Sequences with summable differences** converge with all derivatives. -/
theorem exists_tendstoSmoothlyAt (hu : ∀ i, F.IsSmooth (u i)) {C : ℕ → ℕ → ℝ≥0}
    (hC : ∀ m, ∑' i, (C m i : ℝ≥0∞) ≠ ⊤)
    (h : ∀ m, ∀ x, ∃ O ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ y ∈ O,
      F.orderSize m (fun z => u (i + 1) z - u i z) y ≤ C m i) :
    ∃ v, F.IsSmooth v ∧ ∀ x, F.TendstoSmoothlyAt atTop u v x := by
  obtain ⟨v, hv, hlim⟩ := InstantonKnot.MetricBundle.exists_tendstoSmoothlyAt hu hC fun m y => by
    obtain ⟨O, hO, h1⟩ := h m (proj y)
    refine ⟨proj ⁻¹' O, continuous_proj.continuousAt hO, h1.mono fun i hi z hz => ?_⟩
    have h2 := hi _ hz
    rwa [((hu _).sub (hu i)).orderSize_proj] at h2
  have h2 : (v ∘ lift) ∘ proj = v := funext fun y => by
    have h1 := (hlim (lift (proj y))).tendsto_apply
    simp only [Function.comp_apply, proj_lift] at h1
    exact tendsto_nhds_unique h1 (hlim y).tendsto_apply
  have h3 : F.IsSmooth (v ∘ lift) := by rwa [IsSmooth, h2]
  refine ⟨v ∘ lift, h3, fun x m ε hε => ?_⟩
  obtain ⟨O, hO, h1⟩ := (hlim (lift x)).exists_orderSize_le m hε
  refine ⟨proj '' O, ?_, h1.mono fun i hi => ?_⟩
  · have h4 := isOpenMap_proj.image_mem_nhds hO
    rwa [proj_lift] at h4
  · rintro _ ⟨y, hy, rfl⟩
    rw [((hu i).sub h3).orderSize_proj]
    refine le_trans (le_of_eq ?_) (hi y hy)
    exact congrArg (F.cover.orderSize m · y) (funext fun z => congrArg (_ - ·) (congrFun h2 z))

end FurtherProofs.Orbifold.MetricBundle
