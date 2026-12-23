/-
Ends of four-manifolds which begin at other times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Ends which begin at other times

The connections with given limits at the ends of a four-manifold stay the same if the ends begin
earlier or later.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsShift W W'`: the ends `W'` are the ends `W`
  which begin at other times.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsShift.near_eq`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsShift.withLimits_eq`: the connections with
  given limits.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W W' : F.Ends N ε}

/-- The ends `W'` are the ends `W` which begin at other times. -/
def IsShift (W W' : F.Ends N ε) : Prop :=
  ∃ (c : κ → ℝ) (R : ℝ), ∀ k p, R < ε k * p.1 →
    (W'.endAt k).map p = (W.endAt k).map (p.1 + ε k * c k, p.2)

namespace IsShift

variable [Finite κ]

theorem symm (h : W.IsShift W') : W'.IsShift W := by
  obtain ⟨c, R, h⟩ := h
  obtain ⟨C, hC⟩ := (finite_range c).bddAbove
  refine ⟨fun k => -c k, R + C, fun k p hp => ?_⟩
  have h1 := hC (mem_range_self k)
  have h2 := h k (p.1 + ε k * -c k, p.2) (by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    linarith)
  rw [h2, mul_neg, neg_add_cancel_right]

/-- The late slices of the ends `W'` are late slices of the ends `W`. -/
private theorem exists_map_eq (h : W.IsShift W') (R : ℝ) : ∃ R', ∀ k t, R' < ε k * t →
    ∃ t', R < ε k * t' ∧ ∀ y, (W'.endAt k).map (t, y) = (W.endAt k).map (t', y) := by
  obtain ⟨c, R₀, h⟩ := h
  obtain ⟨C, hC⟩ := (finite_range fun k => -c k).bddAbove
  refine ⟨max R₀ (R + C), fun k t ht => ⟨t + ε k * c k, ?_, fun y => h k (t, y)
    ((le_max_left _ _).trans_lt ht)⟩⟩
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have h1 := hC (mem_range_self k)
  have h2 := (le_max_right _ _).trans_lt ht
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

private theorem near_subset (h : W.IsShift W') (B : ∀ k, {B // (N k).term.IsCritical B}) :
    W.near B ⊆ W'.near B := by
  rintro A ⟨A₀, R, hA₀, hA, h1⟩
  obtain ⟨R', hR'⟩ := h.exists_map_eq R
  refine ⟨A₀, R', hA₀, hA, fun k t y ht => ?_⟩
  obtain ⟨t', ht', h2⟩ := hR' k t ht
  exact (congrArg A₀ (h2 y)).trans (h1 k t' y ht')

private theorem withLimits_subset (h : W.IsShift W') (x : ∀ k, (N k).CriticalClass) :
    W.withLimits x ⊆ W'.withLimits x := by
  rintro A ⟨A₀, R, hA₀, hA, h1⟩
  obtain ⟨R', hR'⟩ := h.exists_map_eq R
  refine ⟨A₀, R', hA₀, hA, fun k => (h1 k).imp fun B hB => ⟨hB.1, fun t y ht => ?_⟩⟩
  obtain ⟨t', ht', h2⟩ := hR' k t ht
  exact (congrArg A₀ (h2 y)).trans (hB.2 t' y ht')

/-- **The connections near given ones** do not change. -/
theorem near_eq (h : W.IsShift W') (B : ∀ k, {B // (N k).term.IsCritical B}) :
    W'.near B = W.near B :=
  (h.symm.near_subset B).antisymm (h.near_subset B)

/-- **The connections with given limits** do not change. -/
theorem withLimits_eq (h : W.IsShift W') (x : ∀ k, (N k).CriticalClass) :
    W'.withLimits x = W.withLimits x :=
  (h.symm.withLimits_subset x).antisymm (h.withLimits_subset x)

/-- The orientations, if the ends begin at other times. -/
def signs {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (h : W.IsShift W')
    (o : ∀ x, P.Signs (W.withLimits x)) (x : ∀ k, (N k).CriticalClass) :
    P.Signs (W'.withLimits x) :=
  (o x).mono fun _ hz => (h.withLimits_eq x).subset hz

end IsShift

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
