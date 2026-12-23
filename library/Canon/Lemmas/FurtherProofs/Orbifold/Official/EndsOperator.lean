/-
The linearised equation at connections with limits, over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting

/-!
# The linearised equation at connections with limits

Over a bifold of dimension four with cylindrical ends let a connection tend exponentially to
critical connections of the slices.  Over the orbifold it differs from a connection which is
constant on the ends by a form which decays exponentially.  The linearised equation of a family with
one metric is that of a perturbation which is given by the slices far out.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_operator_eq`
-/

open scoped Manifold NNReal
open Filter Set InstantonWeb
open GaugeAnalysis (isOneForm_sub)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [LindelofSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W] {R : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W R} {κ : Type} [Finite κ] {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ)

/-- **The linearised equation** at a connection which tends exponentially to critical connections of
the slices. -/
theorem exists_operator_eq {Q : Family m.bundle Unit} (hQ : Q.metric () = 1)
    (hQ' : Q.IsCylindrical m.ends) {B : FrameOneForm A} (hB : P.IsConnection B)
    {α : ∀ e, FrameOneForm (N e).atlas} (hα : ∀ e, (N e).bundle.IsConnection (α e))
    (hc : ∀ e, (S e).IsCritical (toForm (N e).metric (N e).convex_domain (α e - (N e).form)))
    {r : ℝ} (hr : 0 < r) (h : D.TendsTo B α r) :
    ∃ (T : Orbifold.Perturbation m.bundle) (R : ℝ) (A₁ : Bifold A → FormSpace)
      (hA : m.bundle.IsConnection (m.read (B - m.form)))
      (hb : ∃ K, ∀ x, ‖m.read (B - m.form) x‖ ≤ K) (C : ℝ≥0)
      (hC : m.bundle.imaginaryForms.IsEmbedded C),
      (∀ e, (m.ends.toEnd e).IsSliceTermAfter T.toFun R) ∧ m.bundle.IsConnection A₁ ∧
      (∀ e t y, R < ε e * t → A₁ ((m.ends.endAt e).map (t, y)) =
        liftForm (toForm (N e).metric (N e).convex_domain (α e - (N e).form) y)) ∧
      m.read (B - m.form) - A₁ ∈ m.ends.decayingForms ∧
      Q.operator () (m.read (B - m.form)) = T.sliceDeriv hA hb hC 0 := by
  obtain ⟨T, -, hT, -⟩ := Q.exists_perturbation ()
  obtain ⟨B₁, hB₁, hBα⟩ := exists_slicePart_eq (D := D) (ho := ho) (hA := hA) hB hα (half_pos hr)
  obtain ⟨C, hC⟩ := m.ends.exists_isEmbedded
  have hb := (m.read_mem_withLimits hB hα (X := fun e => ⟨_, hc e⟩) (fun _ => rfl) hr h).1
  have ha := m.isConnection_read (isOneForm_sub hB m.isConnection)
  obtain ⟨R, hR, hR'⟩ := (hQ'.eventually.and (eventually_ge_atTop (max 0 (r / 2 - δ)))).exists
  refine ⟨T, R, _, ha, hb, C, hC, fun e A hA t y ht => ?_,
    m.isConnection_read (isOneForm_sub hB₁ m.isConnection),
    fun e t y ht => m.read_map_eq hB₁ hBα (hR'.trans_lt ht) y, ?_, ?_⟩
  · rw [hT]
    exact hR.term_map hA ((le_max_left _ _).trans hR') ht y
  · rw [← m.read_sub, sub_sub_sub_cancel_right]
    have h1 := isOneForm_sub hB hB₁
    exact ⟨m.isConnection_read h1,
      (m.isExpSmall_iff h1 hr).1 ((tendsTo_iff hBα (half_lt_self hr)).1 h)⟩
  · obtain ⟨L, hL, h1⟩ := Q.exists_operator_eq () ⟨ha, hb⟩ hC
    exact ContinuousLinearMap.ext fun J => (h1 J).trans
      (Family.linearization_apply_zero (fun x => by rw [hQ]; rfl) hT ha hL hb hC J)

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
