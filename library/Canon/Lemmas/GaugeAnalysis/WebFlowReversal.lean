/-
Trajectories run in one direction only.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Canon.Lemmas.GaugeAnalysis.WebFlow

/-!
# The direction of a trajectory

The equation of a trajectory is of first order in time, so the reversed path of a trajectory is
again one only if the path is constant.

## Main results

* `GaugeAnalysis.isFlowLine_reverse_iff`: a trajectory reversed in time is a trajectory exactly when it
  is constant at a critical point.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {π : Perturbation A U w}
  {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}

/-- A trajectory whose reversal in time is a trajectory between the exchanged connections does not
move. -/
theorem eq_const_of_isFlowLine_reverse {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (h : IsFlowLine g π L α β B) (h' : IsFlowLine g π L β α fun t => B (-t)) (t : ℝ) :
    B t = B 0 := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · funext μ
    have hd : Differentiable ℝ fun s => B s i x μ := fun s =>
      (((h.2.1 i μ).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
        (show (s, x) ∈ _ from ⟨mem_univ _, hx⟩))).comp s
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    refine is_const_of_deriv_eq_zero hd (fun s => ?_) t 0
    have e₁ := h.2.2.1 s i μ x hx
    have e₂ := h'.2.2.1 (-s) i μ x hx
    rw [deriv_comp_neg (f := fun r => B r i x μ), neg_neg] at e₂
    simp only [neg_neg] at e₂
    have e₃ : (2 : ℝ) • deriv (fun r => B r i x μ) s = 0 := by
      rw [eq_neg_of_add_eq_zero_left e₁] at e₂ ⊢
      rw [neg_neg] at e₂
      exact (two_smul ℝ _).trans ((neg_add _ _).symm.trans (neg_eq_zero.2 e₂))
    exact (smul_eq_zero.1 e₃).resolve_left two_ne_zero
  · rw [(h.1 t).2.1 i x hx, (h.1 0).2.1 i x hx]

/-- A trajectory reversed in time is a trajectory exactly when it is constant at a critical
point. -/
theorem isFlowLine_reverse_iff {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (hα : P.IsConnection α) (hβ : P.IsConnection β) (h : IsFlowLine g π L α β B) :
    IsFlowLine g π L β α (fun t => B (-t)) ↔
      α ∈ criticalForms g π L ∧ α = β ∧ B = fun _ => α := by
  constructor
  · intro h'
    have hc : B = fun _ => B 0 := funext (eq_const_of_isFlowLine_reverse h h')
    rw [hc] at h
    obtain ⟨hB, rfl, rfl⟩ := (isFlowLine_const_iff hα hβ).1 h
    exact ⟨hB, rfl, hc⟩
  · rintro ⟨hc, rfl, rfl⟩
    exact h

end GaugeAnalysis
