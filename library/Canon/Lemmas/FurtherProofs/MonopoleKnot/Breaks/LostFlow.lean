/-
A bound for the dimension which monopoles lose in the limit.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.EndPieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# Bounds for lost dimensions

The functional does not increase along the trajectories which are lost at an end.  As there are
finitely many classes of critical points, this bounds the flow of these trajectories, and so the
dimension which a sequence of monopoles loses in the limit.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsFlowBound D C`: the bound `C`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isFlowBound`: bounds exist.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.flow_le`: lost trajectories.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The flow between monopoles is at most `C` if the functional does not increase. -/
def SliceDatum.IsFlowBound (D : SliceDatum) (C : ℕ) : Prop :=
  ∀ ⦃x y⦄, D.IsGenerator x → D.IsGenerator y → D.functional y ≤ D.functional x →
      D.flow x y ≤ C

/-- **The flow is bounded** if the functional does not increase. -/
theorem SliceDatum.IsRegular.exists_isFlowBound {D : SliceDatum} (hD : D.IsRegular) :
    ∃ C, D.IsFlowBound C := by
  have := hD.finite_criticalClass
  choose x₀ hx₀ using fun a : D.CriticalClass => a.exists_isRepresentedBy
  obtain ⟨C, hC⟩ := (finite_range fun p : D.CriticalClass × D.CriticalClass =>
    2 * Real.pi ^ 2 * D.flow (x₀ p.1) (x₀ p.2) +
      (D.functional (x₀ p.1) - D.functional (x₀ p.2))).bddAbove
  -- the flow between monopoles of one class
  have h0 {a : D.CriticalClass} {x y : MonopoleFloer.Field D.Slice} (hx : a.IsRepresentedBy x)
      (hy : a.IsRepresentedBy y) :
      2 * Real.pi ^ 2 * D.flow x y = D.functional y - D.functional x := by
    obtain ⟨g, hg, rfl⟩ := hx.iff.1 hy
    exact flow_gaugeField hg hx.isMonopole.smooth
  refine ⟨⌈C / (2 * Real.pi ^ 2)⌉₊, fun x y hx hy hxy => ?_⟩
  obtain ⟨a, ha⟩ := hx.exists_isRepresentedBy
  obtain ⟨b, hb⟩ := hy.exists_isRepresentedBy
  have h1 := hC ⟨(a, b), rfl⟩
  have h2 := h0 ha (hx₀ a)
  have h3 := h0 (hx₀ b) hb
  have h4 := flow_add (D := D) hx.smooth (hx₀ a).isMonopole.smooth (hx₀ b).isMonopole.smooth
  have h5 := flow_add (D := D) hx.smooth (hx₀ b).isMonopole.smooth hy.smooth
  have h6 : (D.flow x y : ℝ) ≤ C / (2 * Real.pi ^ 2) := by
    rw [le_div_iff₀' (by positivity), ← h5, ← h4]
    push_cast
    simp only at h1
    linarith
  exact_mod_cast h6.trans (Nat.le_ceil _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T}
  {e : S.End} {t₀ : ℝ} {u : ℕ → M → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice}
  {m : ℕ} {τ : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
  {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}

namespace SpincBundle.End.IsBrokenLimit

variable (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x)
include h

/-- The functional does not increase along the lost trajectories. -/
theorem functional_le (i : Fin (m + 1)) :
    e.sign * (e.datum.functional (x i.succ) - e.datum.functional (x 1)) ≤ 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i hi =>
    have h0 : i.succ ≠ 0 := i.succ_ne_zero
    have h1 (t : ℝ) := (h.isFlowOn_piece i.succ).2 t fun h => (h0 h).elim
    have h2 := h.tendsToField_atBot h0
    rw [← Fin.succ_castSucc] at h2
    rcases mul_self_eq_one_iff.1 e.sign_mul_self with hσ | hσ
    · simp only [hσ, one_mul] at h1 hi ⊢
      have h3 := e.datum.functional_le_of_isFlowLine (h.isSmoothField _) (h.isSmoothField _)
        ⟨h.isSmoothFamily _, h1, h2, h.tendsToField_atTop _⟩
      linarith
    · simp only [hσ, neg_one_mul] at h1 hi ⊢
      have h3 := e.datum.functional_le_of_isFlowLine (z := fun t => w i.succ (-t))
        (h.isSmoothField _) (h.isSmoothField _)
        ⟨isSmoothFamily_comp (h.isSmoothFamily _) contDiff_neg, h1,
          (h.tendsToField_atTop _).comp tendsto_neg_atBot_atTop, h2.comp tendsto_neg_atTop_atBot⟩
      linarith

/-- **The flow of the lost trajectories** is bounded. -/
theorem flow_le (hx : ∀ i : Fin (m + 1), e.datum.IsGenerator (x i.succ)) {C : ℕ}
    (hC : e.datum.IsFlowBound C) (i : Fin (m + 1)) : e.flow (x 1) (x i.succ) ≤ C := by
  have h1 := h.functional_le i
  rcases mul_self_eq_one_iff.1 e.sign_mul_self with hσ | hσ
  · rw [End.flow, if_pos (hσ ▸ one_pos)]
    rw [hσ] at h1
    exact hC (hx 0) (hx i) (by linarith)
  · rw [End.flow, if_neg (by rw [hσ]; norm_num)]
    rw [hσ] at h1
    exact hC (hx i) (hx 0) (by linarith)

end SpincBundle.End.IsBrokenLimit

end FurtherProofs.MonopoleKnot
