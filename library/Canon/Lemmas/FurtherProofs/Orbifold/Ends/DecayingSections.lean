/-
Sections over four-orbifolds with cylindrical ends which decay exponentially.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Exponential
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series

/-!
# Sections which decay exponentially

A section over a four-orbifold with finitely many cylindrical ends which decays exponentially on
each end with its first derivatives is of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.exists_orderSize_le_exp`,
  `FurtherProofs.Orbifold.exists_orderSize_le_exp_iff`: it suffices to look at each end.
* `FurtherProofs.Orbifold.exists_isJet_of_exp`: sections of class `L²_1`.
* `FurtherProofs.Orbifold.exists_norm_le_of_exp`: bounded one-forms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} [Finite κ]

omit [T2Space M] [J.Boundaryless] in
/-- Sections which decay exponentially at each end decay with the time. -/
theorem exists_orderSize_le_exp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : MetricBundle T V} {z : M → V} (hz : G.IsSmooth z) {m : ℕ} {δ₀ : ℝ}
    {δ : κ → ℝ} (hδ₀ : 0 < δ₀) (hδ₀' : ∀ k, δ₀ ≤ δ k)
    (h : ∀ k, ∃ (C : ℝ≥0) (R : ℝ), ∀ p : ℝ × (N k).Slice, R ≤ ε k * p.1 →
      G.orderSize m z ((W.endAt k).map p) ≤ C * ENNReal.ofReal (Real.exp (-δ k * (ε k * p.1)))) :
    ∃ C : ℝ≥0, ∀ x, G.orderSize m z x ≤ C * ENNReal.ofReal (Real.exp (-δ₀ * W.time x)) := by
  choose C R hC using h
  obtain ⟨R₀, hR₀⟩ := (finite_range R).bddAbove
  obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
  obtain ⟨D, hD⟩ := hz.exists_orderSize_le_of_isCompact (W.isEndSystem.isCompact_le (max R₀ 0)) m
  refine ⟨max C₀ (D * (Real.exp (δ₀ * max R₀ 0)).toNNReal), fun x => ?_⟩
  rcases le_or_gt (W.time x) (max R₀ 0) with hx | hx
  · refine (hD x hx).trans (le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _))
      le_rfl))
    rw [ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    refine le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    nlinarith
  · obtain ⟨hx1, hx0⟩ := max_lt_iff.1 hx
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx0
    have h1 := W.isEndSystem.apply_map k p hp
    rw [h1] at hx1 hx0 ⊢
    refine (hC k p ((hR₀ ⟨k, rfl⟩).trans hx1.le)).trans (mul_le_mul' (ENNReal.coe_le_coe.2
      ((hC₀ ⟨k, rfl⟩).trans (le_max_left _ _))) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    have h2 : 0 < ε k * p.1 := hx0
    have h3 := hδ₀' k
    show -δ k * (ε k * p.1) ≤ -δ₀ * (ε k * p.1)
    nlinarith

omit [T2Space M] [J.Boundaryless] in
/-- **Sections which decay exponentially** are those which do so on each end. -/
theorem exists_orderSize_le_exp_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : MetricBundle T V} {z : M → V} (hz : G.IsSmooth z) :
    (∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x,
        G.orderSize m z x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x))) ↔
      ∀ k, ∃ δ > 0, ∀ m, ∃ (C : ℝ≥0) (R : ℝ), ∀ p : ℝ × (N k).Slice, R ≤ ε k * p.1 →
        G.orderSize m z ((W.endAt k).map p) ≤
          C * ENNReal.ofReal (Real.exp (-δ * (ε k * p.1))) := by
  refine ⟨fun ⟨δ, hδ, h⟩ k => ⟨δ, hδ, fun m => ?_⟩, fun h => ?_⟩
  · obtain ⟨C, hC⟩ := h m
    refine ⟨C, 1, fun p hp => (hC _).trans_eq ?_⟩
    have h1 := W.isEndSystem.apply_map k p
      (((W.endAt k).mem_source_map p).2 (one_pos.trans_le hp))
    exact congrArg (fun t => C * ENNReal.ofReal (Real.exp (-δ * t))) h1
  · choose δ hδ h using h
    obtain ⟨δ₀, hδ₀', hδ₀⟩ : ∃ δ₀, (∀ k, δ₀ ≤ δ k) ∧ 0 < δ₀ :=
      ((Filter.eventually_all.2 fun k => Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iic_mem_nhds (hδ k))).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    exact ⟨δ₀, hδ₀, fun m => exists_orderSize_le_exp hz hδ₀ hδ₀' fun k => h k m⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Smooth sections which decay exponentially with their first derivatives are of class `L²_1`. -/
theorem exists_isJet_of_exp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : MetricBundle T V} {z : M → V} (hz : G.IsSmooth z) {δ : ℝ}
    (hδ : 0 < δ) {C : ℝ≥0}
    (hC : ∀ x, G.orderSize 1 z x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x))) :
    MemLp z 2 T.volume ∧ ∃ J : G.jets, G.IsJet J.1 z := by
  have hc : Continuous fun y => Real.exp (-δ * W.time y) :=
    Real.continuous_exp.comp (continuous_const.mul W.isEndSystem.contMDiff.continuous)
  have h1 : MemLp (fun y => Real.exp (-δ * W.time y)) 2 T.volume := by
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
      ((W.isEndSystem.integrable_exp (mul_pos two_pos hδ)).congr (.of_forall fun y => ?_))
    simp only [sq, ← Real.exp_add]
    ring_nf
  have h2 {V' : Type _} [NormedAddCommGroup V'] {f : M → V'} (hf : StronglyMeasurable f)
      (h : ∀ y, ‖f y‖ₑ ≤ G.orderSize 1 z y) : MemLp f 2 T.volume := by
    refine (h1.const_mul (C : ℝ)).mono' hf.aestronglyMeasurable
      (.of_forall fun y => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
    rw [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact (h y).trans (hC y)
  have h3 := h2 hz.stronglyMeasurable fun y => le_self_add
  exact ⟨h3, MetricBundle.exists_isJet_of_memLp W.isEndSystem.isExhaustion hz h3
    (h2 (MetricBundle.isSmooth_gradient hz).stronglyMeasurable fun y => le_add_self)⟩

omit [J.Boundaryless] [I.Boundaryless] [T2Space M] [Finite κ] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- A connection which decays is bounded. -/
theorem exists_norm_le_of_exp {z : M → FormSpace} (hz : F.forms.IsSmooth z) {δ : ℝ}
    (hδ : 0 < δ) {C : ℝ≥0}
    (hC : ∀ x, F.forms.orderSize 1 z x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x))) :
    (∀ x, ‖z x‖ ≤ C * Real.exp (-δ * W.time x)) ∧ ∃ D : ℝ, ∀ x, ‖z x‖ ≤ D := by
  have h1 (x : M) : ‖z x‖ ≤ C * Real.exp (-δ * W.time x) := by
    have h1 := (F.forms.enorm_le_orderSize 1 z x).trans (hC x)
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  obtain ⟨D, hD⟩ := (W.isEndSystem.isCompact_le 0).exists_bound_of_continuousOn
    hz.continuous_norm.continuousOn
  refine ⟨h1, max D C, fun x => ?_⟩
  rcases le_or_gt (W.time x) 0 with h0 | h0
  · exact ((norm_norm _).symm.trans_le (hD x h0)).trans (le_max_left _ _)
  · refine ((h1 x).trans (mul_le_of_le_one_right C.coe_nonneg (Real.exp_le_one_iff.2 ?_))).trans
      (le_max_right _ _)
    nlinarith

end FurtherProofs.Orbifold
