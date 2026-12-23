/-
Solutions over bifolds with ends tend to given critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SameLimits

/-!
# Solutions near given critical connections of the slices

Over a bifold of dimension four with cylindrical ends let a solution over the orbifold be close to
given critical connections of the slices.  After a gauge transformation it is a connection over the
bifold which tends exponentially to these connections.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isAsymptotic_read`: the limits of connections.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_tendsTo_of_mem_near`.
-/

open scoped Manifold ContDiff Quaternion
open Set GaugeAnalysis InstantonWeb
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} [Finite κ] {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] [MeasurableSpace W]
  [BorelSpace W] {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ)

/-- **Connections which tend to connections of the slices** have them as limits. -/
theorem isAsymptotic_read {B : FrameOneForm A} (hB : P.IsConnection B)
    {α : ∀ e, FrameOneForm (N e).atlas} (hα : ∀ e, (N e).bundle.IsConnection (α e)) {r : ℝ}
    (hr : 0 < r) (h : D.TendsTo B α r) : m.ends.IsAsymptotic (m.read (B - m.form)) fun e =>
      (toForm (N e).metric (N e).convex_domain (α e - (N e).form) : (N e).Slice → _) := by
  obtain ⟨B₁, hB₁, h1⟩ := exists_slicePart_eq (D := D) (ho := ho) (hA := hA) hB hα (half_pos hr)
  have hb := isOneForm_sub hB hB₁
  obtain ⟨δ₀, hδ₀, hd⟩ := (m.isExpSmall_iff hb hr).1 ((tendsTo_iff h1 (half_lt_self hr)).1 h)
  obtain ⟨C, hC⟩ := hd 1
  have h2 : m.read (B - B₁) = fun x => m.read (B - m.form) x - m.read (B₁ - m.form) x := by
    rw [← sub_sub_sub_cancel_right B B₁ m.form, m.read_sub]
    rfl
  exact ⟨m.read (B₁ - m.form), max 0 (r / 2 - δ), fun e t y ht => m.read_map_eq hB₁ h1 ht y,
    QuaternionBundle.Ends.isAsymptotic_of_exp
      (m.isConnection_read (isOneForm_sub hB₁ m.isConnection))
      (m.isConnection_read (isOneForm_sub hB m.isConnection)) hδ₀ (C := C) (h2 ▸ hC)⟩

variable [∀ e, ConnectedSpace (N e).Space]

/-- **Solutions near the critical connections** `α` tend to them after a gauge transformation. -/
theorem exists_tendsTo_of_mem_near (hS : ∀ e, (S e).IsRegular) {a : Bifold A → FormSpace}
    (ha : m.bundle.IsConnection a) {α : ∀ e, FrameOneForm (N e).atlas}
    (hα : ∀ e, (N e).bundle.IsConnection (α e)) {X : ∀ e, {X // (S e).IsCritical X}}
    (hX : ∀ e, (X e).1 = toForm (N e).metric (N e).convex_domain (α e - (N e).form))
    (h : a ∈ m.ends.near X) (hs : ∀ e, ∃ r, (m.ends.toEnd e).IsSolutionAfter a r) {r : ℝ}
    (hr : 0 < r) : ∃ u ∈ m.bundle.gaugeGroup, ∃ B, P.IsConnection B ∧
      m.read (B - m.form) = m.bundle.gaugeTransform u a ∧ D.TendsTo B α r := by
  have (e : κ) : ConnectedSpace ((N e).datum (S e)).Slice :=
    inferInstanceAs (ConnectedSpace (N e).Space)
  obtain ⟨u, hu, A₁, -, hA₁, δ₀, hδ₀, hd⟩ :=
    m.ends.exists_orderSize_sub_le_exp_of_mem_near hS ha h hs
  obtain ⟨B, hB, hBu, α', hα', hBα'⟩ :=
    m.exists_tendsTo_of_orderSize_le (ha.gaugeTransform hu) hA₁ hδ₀ hd hr
  have h1 : α' = α := funext fun e => by
    have h2 := isOneForm_sub (hα' e).1 (N e).isConnection
    have h3 := isOneForm_sub (hα e) (N e).isConnection
    refine sub_left_injective (b := (N e).form) ?_
    show α' e - (N e).form = α e - (N e).form
    rw [← ofForm_toForm (N e).metric (N e).convex_domain h2, ← (hα' e).2, hX,
      ofForm_toForm (N e).metric (N e).convex_domain h3]
  exact ⟨u, hu, B, hB, hBu, h1 ▸ hBα'⟩

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
