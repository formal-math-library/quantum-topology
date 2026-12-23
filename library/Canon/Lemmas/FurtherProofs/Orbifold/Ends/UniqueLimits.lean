/-
The limits of a connection at the ends of a four-orbifold are unique.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Separation

/-!
# Uniqueness of the limits

A connection has at most one limit at each end of a four-orbifold: two limits would come close to
each other on the slices, after gauge transformations, and those of a closed three-orbifold separate
the classes of connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.End.IsConstantAfter.exists_eLpNorm_sub_lt`: the slices
  of a connection come near to its limit.
* `FurtherProofs.Orbifold.QuaternionBundle.End.IsConstantAfter.exists_isGaugeEquivalent`: the
  limit of a connection whose slices are equivalent.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.eq_of_mem_withLimits`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open FurtherProofs.InstantonKnot (eLpNorm_two_sq norm_tailForm_le)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A A' : M → FormSpace}

/-- **The slices of a connection come near to its limit** at an end, after gauge transformations. -/
theorem End.IsConstantAfter.exists_eLpNorm_sub_lt {e : F.End J} {x : e.term.CriticalClass} {R : ℝ}
    (hx : e.IsConstantAfter A x R) (h : F.InClass A A') :
    ∃ B : {B // e.term.IsCritical B}, (⟦B⟧ : e.term.CriticalClass) = x ∧
      ∀ (r : ℝ) {ε : ℝ≥0∞}, ε ≠ 0 → ∃ s, r < e.toEnd.sign * s ∧ ∃ w ∈ e.bundle.gaugeGroup,
        eLpNorm (fun y => e.bundle.gaugeTransform w (e.slice A' s) y - B.1 y) 2
          e.toEnd.frame.volume < ε := by
  obtain ⟨u, hu, hn⟩ := h
  obtain ⟨B, hBx, hB⟩ := hx
  refine ⟨B, hBx, fun r ε hε => ?_⟩
  by_contra! h1
  refine pow_ne_zero 2 hε (e.toEnd.eq_zero_of_le_lintegral (le_max_left 0 (max R r))
    (hn.memLp_two.1.enorm.pow_const 2) ?_ fun s hs => ?_)
  · rw [← eLpNorm_two_sq]
    exact ENNReal.pow_lt_top hn.memLp_two.2
  have hs0 := (le_max_left _ _).trans_lt hs
  have hs1 := (le_max_right _ _).trans_lt hs
  rw [← eLpNorm_two_sq]
  refine pow_le_pow_left' ((h1 s ((le_max_right _ _).trans_lt hs1) _
    (e.slice_mem_gaugeGroup hu hs0)).trans (eLpNorm_mono fun y => ?_)) 2
  have h2 : e.slice A s = B.1 := funext fun y => PiLp.ext fun i =>
    congrArg (fun v : FormSpace => v i.succ) (hB s y ((le_max_left _ _).trans_lt hs1))
  rw [← h2, ← e.slice_gaugeTransform hu.1 A' hs0]
  exact norm_tailForm_le (F.gaugeTransform u A' (e.toEnd.map (s, y)) - A (e.toEnd.map (s, y)))

/-- A connection whose slices at an end are equivalent to `X` has the limit `X` there. -/
theorem End.IsConstantAfter.exists_isGaugeEquivalent {e : F.End J} {x : e.term.CriticalClass}
    {R R' : ℝ} (hx : e.IsConstantAfter A x R) (h : F.InClass A A')
    {X : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : e.bundle.forms.IsSmooth X)
    (h' : ∀ s, R' < e.toEnd.sign * s → e.bundle.IsGaugeEquivalent X (e.slice A' s)) :
    ∃ B : {B // e.term.IsCritical B}, (⟦B⟧ : e.term.CriticalClass) = x ∧
      e.bundle.IsGaugeEquivalent X B.1 := by
  obtain ⟨B, hBx, hB⟩ := hx.exists_eLpNorm_sub_lt h
  refine ⟨B, hBx, ?_⟩
  by_contra hne
  obtain ⟨K, ε, -, hε, h1⟩ := exists_le_eLpNorm_gaugeTransform_sub hX B.2.1.1 hne
  obtain ⟨s, hs, w, hw, h2⟩ := hB R' (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨v, hv, hvX⟩ := h' s hs
  have hvw := mul_mem hv hw
  refine ((h1 _ fun y _ => ⟨hvw.1.isSmoothAt y, hvw.2 y⟩).trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)).not_gt ?_
  rwa [gaugeTransform_mul hv hw, hvX]

/-- Connections of one class which are constant at an end have the same limit there. -/
theorem End.IsConstantAfter.eq {e : F.End J} {x x' : e.term.CriticalClass} {R R' : ℝ}
    (hx : e.IsConstantAfter A x R) (hx' : e.IsConstantAfter A' x' R') (h : F.InClass A A') :
    x = x' := by
  obtain ⟨B', rfl, hB'⟩ := hx'
  obtain ⟨B, rfl, hB⟩ := hx.exists_isGaugeEquivalent h B'.2.1.1 (R' := R') fun s hs => by
    have h1 : e.slice A' s = B'.1 := funext fun y => PiLp.ext fun i =>
      congrArg (fun v : FormSpace => v i.succ) (hB' s y hs)
    exact h1 ▸ .refl _
  exact Quotient.sound hB.symm

/-- **The limits of a connection are unique.** -/
theorem Ends.eq_of_mem_withLimits {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {x x' : ∀ k, (N k).CriticalClass} (h : A ∈ W.withLimits x) (h' : A ∈ W.withLimits x') :
    x = x' := by
  obtain ⟨A₀, R, -, hn, hx⟩ := h
  obtain ⟨A₀', R', -, hn', hx'⟩ := h'
  exact funext fun k => (hx k).eq (hx' k) (hn'.symm.trans hn)

end FurtherProofs.Orbifold.QuaternionBundle
