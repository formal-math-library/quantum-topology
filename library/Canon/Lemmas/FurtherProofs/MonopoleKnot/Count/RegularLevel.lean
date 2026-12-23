/-
The boundary formula for regular families of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.FiniteLevel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.HasSlices

/-!
# The boundary of a regular family

Let the monopoles of a family with regular ends be regular up to dimension one where `φ ≤ c`, for a
function `φ` of the parameters and some `c > 0`, and let those with `φ = 0` be regular.  Then the
latter are finitely many, and the boundary formula holds.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.number_level_add_sum_eq_zero`
-/

open scoped Manifold ContDiff
open Set Manifold Function Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : S.Family Λ}
  {C : Λ → (M → PairSpace) → Φ}

/-- **The boundary of a regular family.**  The monopoles with `φ = 0` are finitely many, and their
number and those of the monopoles which lose a trajectory at an end add up to zero. -/
theorem HasRegularEnds.number_level_add_sum_eq_zero (hE : finrank ℝ E = 4)
    (hP : P.HasRegularEnds W C) {φ : Λ → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hφc : IsCompact {l | φ l ≤ c})
    (h1 : ∀ x, (P.problem C).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x ∧ φ z.1 ≤ c} 1)
    (hr : ∀ x, ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x} 0) (x : ∀ k, (N k).CriticalClass)
    {o : P.Signs (withLimits W.toEnd x)} (ho : o.IsInvariant) :
    Finite (Quotient (((P.problem C).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem C) x 1))) ∧ ∀ {b : κ → ℤ},
        (∀ k, W.HasLoss x (P.problem C) {l | φ l < 0} (o.sgn (Ψ := Φ × ℝ)) k (b k)) →
          ((P.problem C).level (fun l _ => φ l) 0).number {z | z.2 ∈ withLimits W.toEnd x}
            (o.sgn (Ψ := Φ × ℝ)) + ∑ k, b k = 0 := by
  classical
  have h2 := hP.breaksAtMostOnce hφc h1 x
  have h3 (U : Set Λ) (hU : IsOpen U) := hP.hasSecondSlices x 1 hU
  have h4 (k s z) (hz : z ∈ (P.problem C).solutions
      (W.ofDimension (P.problem C) (update x k s) 0)) : φ z.1 ≠ 0 := fun h0 => by
    have h5 := hz.2.2.level hz.1.isField (S.theory.isCondition_of_contDiff hφ) 0
    have h6 := (hr _).nonneg (Problem.mem_solutions_level.2 ⟨⟨hz.1, hz.2.1⟩, h0⟩) h5 (by norm_num)
    norm_num at h6
  exact ⟨h2.finite_quotient_level hE hP.toHasRegularSlices hφ hc h3 h4 (hr x), fun hb =>
    Ends.number_level_add_sum_eq_zero hE hP.toHasRegularSlices hφ hc h2 ho h3
      ((h1 x).mono fun z hz => ⟨hz.1, hz.2.trans hc.le⟩) h4 (hr x) hb⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Family
