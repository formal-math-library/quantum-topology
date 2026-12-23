/-
Fields on four-manifolds which tend to critical points at the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.OfDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.EndEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.TermDeriv

/-!
# Solutions have limits

A field on a four-manifold with ends which tends exponentially to monopoles has the limits of their
classes.  All solutions of a family of monopole equations with regular ends tend to zeros of the
gradient, so the linearised equations exist at solutions.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsAsymptotic.mem_withLimits`: fields which tend to
  monopoles.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isAsymptotic_of_isSolution`: solutions tend
  to zeros of the gradient.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isAsymptotic_of_mem_withLimits`: solutions
  with given limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isLinearization`: the linearised problem at
  a solution.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {κ : Type*} [Finite κ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace SpincBundle

/-- **Fields which tend exponentially to monopoles** have the limits of their classes. -/
theorem IsAsymptotic.mem_withLimits {τ : M → ℝ} {Φ : κ → S.End}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {v : M → PairSpace}
    {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} (hv : IsAsymptotic Φ v x)
    {a : ∀ k, (Φ k).datum.CriticalClass} (ha : ∀ k, (a k).IsRepresentedBy (x k)) :
    v ∈ withLimits Φ a := by
  obtain ⟨v₀, R, hv₀, hR⟩ := exists_isSmooth_eq h fun k => (ha k).isMonopole.smooth
  have h1 (k : κ) : ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic (v - v₀) 0 r δ := by
    obtain ⟨r, δ, hδ, hr⟩ := hv.2 k
    exact ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := v₀) (by rwa [add_sub_cancel]) (hR k)⟩
  have h2 := hv.1.sub hv₀
  obtain ⟨J, hJ⟩ := exists_isSecondJet_of_isAsymptotic h h2 h1
  exact ⟨v₀, v, R, hv₀, (equivalence_isGaugeEquivalent T).refl v,
    ⟨(Lp.memLp _).ae_eq hJ.fst.fst_ae_eq,
      exists_norm_le_of_isAsymptotic h h2 (fun k => ⟨contMDiff_const, contMDiff_const⟩) h1⟩,
    fun k => ⟨x k, ha k, hR k⟩⟩

/-- Fields which tend exponentially to generators have limits. -/
theorem IsAsymptotic.exists_mem_withLimits {τ : M → ℝ} {Φ : κ → S.End}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {v : M → PairSpace}
    {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} (hv : IsAsymptotic Φ v x)
    (hx : ∀ k, (Φ k).datum.IsGenerator (x k)) : ∃ a, v ∈ withLimits Φ a :=
  (Classical.skolem.1 fun k => (hx k).exists_isRepresentedBy).imp fun _ => hv.mem_withLimits h

namespace Ends

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {N : κ → SliceDatum}
  {ε : κ → ℝ} (W : S.Ends N ε) {z : Λ × (M → PairSpace)} (hN : ∀ k, (N k).IsRegular)
  (hP : P.HasEnds W.toEnd)
include hN hP

section

variable {Φ : Type*} [Zero Φ] {c : Λ → (M → PairSpace) → Φ} (hz : (P.problem c).IsSolution z)
include hz

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
/-- **Solutions converge on the ends** to zeros of the gradient, after a gauge transformation. -/
theorem exists_isAsymptotic_of_isSolution : ∃ w, IsGaugeEquivalent T z.2 w ∧
    ∃ y : ∀ k, MonopoleFloer.Field (N k).Slice,
      (∀ k, IsStationary (N k).isLocalFrameOn (N k).field (N k).perturbation (y k)) ∧
        SpincBundle.IsAsymptotic W.toEnd w y := by
  obtain ⟨R, -, hR⟩ := hP.isAdapted.exists_equation_eq W.isEndSystem
  obtain ⟨C, hC⟩ := hz.isField.2
  obtain ⟨w, hw, r, δ, hδ, h⟩ := exists_isAsymptotic_of_bounded W.isEndSystem hN hz.isField.1 hC
    (R := R) fun k t y ht => by
      have h1 := hR k z.1 z.2 _ y hz.isField.1 ht
      rw [← mul_assoc, (W.toEnd k).sign_mul_self, one_mul] at h1
      exact h1.symm.trans (congrFun hz.equation_eq_zero _)
  choose y hy hyw using h
  exact ⟨w, hw, y, hy, hw.isSmooth hz.isField.1, fun k => ⟨r, δ, hδ, hyw k⟩⟩

omit [SigmaCompactSpace M] in
/-- **Solutions with given limits** converge on the ends to monopoles of these classes, after a
gauge transformation. -/
theorem exists_isAsymptotic_of_mem_withLimits {x : ∀ k, (N k).CriticalClass}
    (hx : z.2 ∈ withLimits W.toEnd x) : ∃ w, S.theory.IsField w ∧ IsGaugeEquivalent T z.2 w ∧
      ∃ y : ∀ k, MonopoleFloer.Field (N k).Slice,
        (∀ k, (x k).IsRepresentedBy (y k)) ∧ SpincBundle.IsAsymptotic W.toEnd w y := by
  obtain ⟨w, hw, y, hy, h⟩ := W.exists_isAsymptotic_of_isSolution hN hP hz
  refine ⟨w, ⟨h.1, exists_norm_le_of_isAsymptotic W.isEndSystem h.1 (fun k => (hy k).smooth) h.2⟩,
    hw, y, fun k => ?_, h⟩
  obtain ⟨r, δ, hδ, h1⟩ := h.2 k
  exact h1.isRepresentedBy hδ (hy k).smooth h.1 (hw.mem_withLimits hx)

end

/-- **The linearised problem at a solution** exists. -/
theorem exists_isLinearization [FiniteDimensional ℝ Λ] {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {c : Λ → (M → PairSpace) → Φ} (hz : (P.problem c).IsSolution z)
    (hc : S.theory.IsCondition c) : ∃ L, (P.problem c).IsLinearization z L := by
  obtain ⟨w, hw, y, hy, h⟩ := W.exists_isAsymptotic_of_isSolution hN hP hz
  have hys (k : κ) := (hy k).smooth
  have hwf : S.theory.IsField w :=
    ⟨h.1, exists_norm_le_of_isAsymptotic W.isEndSystem h.1 hys h.2⟩
  obtain ⟨B, hB, -⟩ := Family.exists_isTermDeriv W.isEndSystem hP.isAdapted z.1 h.1 hys h.2
  obtain ⟨L, hL⟩ := Family.exists_isLinearization hc hwf hB
  obtain ⟨g, hg⟩ := exists_turn_eq hwf hz.isField ((equivalence_isGaugeEquivalent T).symm hw)
  have h1 := (P.isGaugeInvariant_problem hc).isLinearization hwf g hL
  rw [hg] at h1
  exact ⟨_, h1⟩

end Ends

end SpincBundle

end FurtherProofs.MonopoleKnot
