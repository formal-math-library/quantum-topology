/-
Conditions for other parameters, and the part of the manifold on which conditions depend.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition

/-!
# Conditions and their parameters

## Main results

* `FurtherProofs.InstantonKnot.Theory.IsCondition.precomp`: conditions for parameters which depend
  on others.
* `FurtherProofs.InstantonKnot.Theory.IsCondition.exists_forall_eq_of_lt`: conditions only depend
  on the field before some time.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Theory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {𝒯 : Theory T V D} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {Λ Λ' Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Λ → (M → V) → Φ}

/-- **Conditions for parameters which depend on others.** -/
theorem IsCondition.precomp (hC : 𝒯.IsCondition C) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) :
    𝒯.IsCondition fun l => C (f l) where
  eq_of_isGaugeEquivalent l := hC.eq_of_isGaugeEquivalent (f l)
  exists_contDiff hA := by
    obtain ⟨c, hc, h⟩ := hC.exists_contDiff hA
    exact ⟨fun y => c (f y.1, y.2), hc.comp (((hf.of_le ENat.LEInfty.out).comp contDiff_fst).prodMk
      contDiff_snd), fun l => h (f l)⟩
  exists_isCompact := by
    obtain ⟨K, hK, h⟩ := hC.exists_isCompact
    refine ⟨K, hK, fun l A hA ε hε => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h (f l) A hA ε hε
    obtain ⟨η, hη, hf⟩ := Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := l)) δ hδ
    refine ⟨min η δ, lt_min hη hδ, fun l' A' hA' hl hA => h (f l') A' hA' ?_ fun x hx =>
      (hA x hx).trans_le (min_le_right _ _)⟩
    rw [← dist_eq_norm]
    exact hf ((dist_eq_norm _ _).trans_lt (hl.trans_le (min_le_left _ _)))

/-- **Conditions** only depend on the field before some time. -/
theorem IsCondition.exists_forall_eq_of_lt (hC : 𝒯.IsCondition C) {s : M → ℝ} (hs : Continuous s) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ l A B, 𝒯.IsField A → 𝒯.IsField B → (∀ y, s y < r₀ → A y = B y) →
      C l A = C l B := by
  obtain ⟨K, hK, h⟩ := hC.exists_isCompact
  obtain ⟨b, hb⟩ := (hK.image hs).bddAbove
  refine ⟨max 0 b + 1, by positivity, fun l A B hA hB hAB => ?_⟩
  refine (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))).symm
  obtain ⟨δ, hδ, h⟩ := h l A hA ε hε
  refine (h l B hB (by simpa using hδ) fun x hx => ?_).trans_eq (zero_add ε).symm
  rw [hAB x ((hb (mem_image_of_mem _ hx)).trans_lt
    ((le_max_right 0 b).trans_lt (lt_add_one _))), sub_self, norm_zero]
  exact hδ

end FurtherProofs.InstantonKnot.Theory
