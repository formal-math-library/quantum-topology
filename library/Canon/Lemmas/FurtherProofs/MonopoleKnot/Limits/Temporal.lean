/-
Limits of pairs on a four-manifold with ends, in temporal gauge on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndRetraction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.TemporalGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.EndEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Patching

/-!
# Limits in temporal gauge

If a sequence of pairs on a four-manifold with ends has limits near all points, a subsequence
converges after gauge transformations of the whole manifold.  These can be chosen such that the
transforms have no component along the times of the ends.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_tendstoGauge`: the gauge transformations.
-/

open scoped Manifold ContDiff
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {Φ : κ → S.End} {τ : M → ℝ}

/-- **Limits after gauge transformations**, in temporal gauge on the ends. -/
theorem exists_tendstoGauge (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {v : ℕ → M → PairSpace}
    (hv : ∀ n, S.pairs.IsSmooth (v n))
    (hl : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x, S.HasLocalLimit (v ∘ φ) x) :
    ∃ (ψ : ℕ → ℕ) (g : ℕ → M → ℂ) (a : M → PairSpace), StrictMono ψ ∧
      S.TendstoGauge (v ∘ ψ) g a ∧
      ∀ n k (s : ℝ), 2 ≤ s → (Φ k).time (gauge T (g n) (v (ψ n))) ((Φ k).sign * s) = 0 := by
  have hτ := h.contMDiff.continuous
  choose r hr hr1 hr2 using fun m : ℕ => h.exists_retraction (R := m + 1) (by positivity)
  have hC (m : ℕ) : {x | τ x ≤ m + 1} ⊆ interior {x | τ x ≤ (m + 1 : ℕ) + 1} := by
    refine fun x (hx : τ x ≤ m + 1) => interior_maximal (s := {x | τ x ≤ (m + 1 : ℕ) + 1})
      (fun y (hy : τ y < m + 2) => ?_) (isOpen_lt hτ continuous_const) (by
        show τ x < m + 2
        linarith)
    show τ y ≤ (m + 1 : ℕ) + 1
    push_cast
    linarith
  obtain ⟨ψ, g, a, hψ, hg, ha, hga⟩ := exists_gauge_convergesSmoothly S
    (C := fun m : ℕ => {x | τ x ≤ m + 1}) (fun m => h.isCompact_le _) hC
    (iUnion_eq_univ_iff.2 fun x => (exists_nat_ge (τ x)).imp fun m hm =>
      hm.trans (le_add_of_nonneg_right zero_le_one)) hr (fun m x hx => hr1 m x hx)
    (fun m x => (hr2 m x).trans_eq (by push_cast; rfl)) hv fun x φ hφ => hl φ hφ x
  obtain ⟨g', a', h1, -, h2⟩ := TendstoGauge.exists_time_eq_zero h (fun n => hv (ψ n))
    ⟨fun n => (hg n).1, fun n => (hg n).2, ha, hga⟩ one_pos
  exact ⟨ψ, g', a', hψ, h1, fun n k s hs => h2 n k s (by linarith)⟩

end FurtherProofs.MonopoleKnot.SpincBundle
