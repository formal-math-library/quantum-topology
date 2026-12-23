/-
Conditions on the solutions of an equation of gauge theory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic

/-!
# Conditions

Beside the equation a solution may have to satisfy finitely many further conditions: functions of
the parameter and of the field which are invariant under gauge transformations, depend only on a
compact part of the manifold and are of class `C²` on the space of the variations of class `L²_1`.

## Main definition

* `FurtherProofs.InstantonKnot.Theory.IsCondition C`: the function `C` is such a condition.

## Main results

* `FurtherProofs.InstantonKnot.Theory.IsCondition.comp`: smooth functions of conditions and of the
  parameter.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Theory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (𝒯) in
/-- The function `C` of a parameter and a field is a condition. -/
structure IsCondition (C : Λ → (M → V) → Φ) : Prop where
  eq_of_isGaugeEquivalent {A B : M → V} (l : Λ) : 𝒯.IsField A → 𝒯.IsGaugeEquivalent A B →
    C l A = C l B
  exists_contDiff {A : M → V} : 𝒯.IsField A → ∃ c : Λ × 𝒯.bundle.jets → Φ, ContDiff ℝ 2 c ∧
    ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      C l (A + fun x => 𝒯.inclusion (w x)) = c (l, J)
  exists_isCompact : ∃ K : Set M, IsCompact K ∧ ∀ (l : Λ) (A : M → V), 𝒯.IsField A → ∀ ε > 0,
    ∃ δ > 0, ∀ (l' : Λ) (A' : M → V), 𝒯.IsField A' → ‖l' - l‖ < δ →
      (∀ x ∈ K, ‖A' x - A x‖ < δ) → ‖C l' A' - C l A‖ < ε

/-- **Smooth functions of conditions** and of the parameter. -/
theorem IsCondition.comp {C : Λ → (M → V) → Φ} (hC : 𝒯.IsCondition C) {f : Λ × Φ → Ψ}
    (hf : ContDiff ℝ ∞ f) : 𝒯.IsCondition fun l A => f (l, C l A) where
  eq_of_isGaugeEquivalent l hA h := by rw [hC.eq_of_isGaugeEquivalent l hA h]
  exists_contDiff hA := by
    obtain ⟨c, hc, h⟩ := hC.exists_contDiff hA
    exact ⟨fun y => f (y.1, c y), (hf.of_le ENat.LEInfty.out).comp (contDiff_fst.prodMk hc),
      fun l J w hJ => by rw [h l J w hJ]⟩
  exists_isCompact := by
    obtain ⟨K, hK, h⟩ := hC.exists_isCompact
    refine ⟨K, hK, fun l A hA ε hε => ?_⟩
    obtain ⟨η, hη, hf'⟩ :=
      Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := (l, C l A))) ε hε
    obtain ⟨δ, hδ, h'⟩ := h l A hA η hη
    refine ⟨min δ η, lt_min hδ hη, fun l' A' hA' hl hK' => ?_⟩
    rw [← dist_eq_norm]
    refine hf' (max_lt ?_ ?_)
    · exact (dist_eq_norm l' l).trans_lt (hl.trans_le (min_le_right _ _))
    · exact (dist_eq_norm _ _).trans_lt (h' l' A' hA' (hl.trans_le (min_le_left _ _)) fun x hx =>
        (hK' x hx).trans_le (min_le_left _ _))

/-- Two conditions at once. -/
theorem IsCondition.prodMk {C : Λ → (M → V) → Φ} (hC : 𝒯.IsCondition C) {C' : Λ → (M → V) → Ψ}
    (hC' : 𝒯.IsCondition C') : 𝒯.IsCondition fun l A => (C l A, C' l A) where
  eq_of_isGaugeEquivalent l hA h := by
    rw [hC.eq_of_isGaugeEquivalent l hA h, hC'.eq_of_isGaugeEquivalent l hA h]
  exists_contDiff hA := by
    obtain ⟨c, hc, h⟩ := hC.exists_contDiff hA
    obtain ⟨c', hc', h'⟩ := hC'.exists_contDiff hA
    exact ⟨fun y => (c y, c' y), hc.prodMk hc', fun l J w hJ => by rw [h l J w hJ, h' l J w hJ]⟩
  exists_isCompact := by
    obtain ⟨K, hK, h⟩ := hC.exists_isCompact
    obtain ⟨K', hK', h'⟩ := hC'.exists_isCompact
    refine ⟨K ∪ K', hK.union hK', fun l A hA ε hε => ?_⟩
    obtain ⟨δ, hδ, h1⟩ := h l A hA ε hε
    obtain ⟨δ', hδ', h2⟩ := h' l A hA ε hε
    refine ⟨min δ δ', lt_min hδ hδ', fun l' A' hA' hl hx => max_lt ?_ ?_⟩
    · exact h1 l' A' hA' (hl.trans_le (min_le_left _ _)) fun x hx' =>
        (hx x (.inl hx')).trans_le (min_le_left _ _)
    · exact h2 l' A' hA' (hl.trans_le (min_le_right _ _)) fun x hx' =>
        (hx x (.inr hx')).trans_le (min_le_right _ _)

variable (𝒯) in
/-- A condition on the parameter alone. -/
theorem isCondition_of_contDiff {f : Λ → Φ} (hf : ContDiff ℝ ∞ f) :
    𝒯.IsCondition fun l _ => f l where
  eq_of_isGaugeEquivalent _ _ _ := rfl
  exists_contDiff _ := ⟨fun y => f y.1, (hf.of_le ENat.LEInfty.out).comp contDiff_fst, fun _ _ _ _ => rfl⟩
  exists_isCompact := ⟨∅, isCompact_empty, fun l _ _ ε hε => by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := l)) ε hε
    exact ⟨δ, hδ, fun l' _ _ hl _ => (dist_eq_norm (f l') (f l)).symm.trans_lt
      (h ((dist_eq_norm l' l).trans_lt hl))⟩⟩

end FurtherProofs.InstantonKnot.Theory
