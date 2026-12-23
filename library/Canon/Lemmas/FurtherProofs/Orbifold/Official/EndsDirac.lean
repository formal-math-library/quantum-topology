/-
The part of order zero of the linearised equation over a bifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrderZero
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.DiracOver

/-!
# The part of order zero over a bifold with ends

Over a bifold of dimension four with cylindrical ends the terms of the equation only depend at each
time on the connection on the slice.  So the part of order zero of the linearised equation commutes
with functions of the time.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isDiracOver_operator`
-/

open InstantonWeb
open GaugeAnalysis (isOneForm_sub)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)
  {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas} {τ : Bifold A → ℝ}
  {k : κ → ℝ} (hτ : m.ends.IsClock τ k) (hδ : 0 ≤ δ)
include hτ hδ

/-- Connections which agree at one time have the same term there. -/
private theorem term_eq_of_slice_eq {q : (Bifold A → FormSpace) → Bifold A → FormSpace}
    (hq : m.IsTermOf q V) {a a' : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    (ha' : m.bundle.IsConnection a') {x : Bifold A} (h : ∀ y, τ y = τ x → a y = a' y) :
    q a x = q a' x := by
  obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq ha
  obtain ⟨B', hB', rfl⟩ := m.exists_read_sub_eq ha'
  rcases le_or_gt (m.ends.time x) 0 with hx | hx
  · rw [(hq B hB).1 x hx, (hq B' hB').1 x hx]
  obtain ⟨e, ⟨t, y⟩, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq hx
  have ht : 0 < ε e * t := ((m.ends.endAt e).mem_source_map _).1 hp
  have ht' : ρ e < ε e * D.time δ e t := by
    rw [D.sign_mul_time]
    linarith
  have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht' hB).2
  have hC' := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht' hB').2
  have h1 : slicePart (D.index e) B (D.time δ e t) = slicePart (D.index e) B' (D.time δ e t) := by
    refine sub_eq_zero.1 (eq_zero_of_toForm (N e).metric (N e).convex_domain (isOneForm_sub hC hC')
      fun z _ => ?_)
    have h2 : (m.ends.toEnd e).slice (m.read (B - m.form)) t z =
        (m.ends.toEnd e).slice (m.read (B' - m.form)) t z := PiLp.ext fun i =>
      congrArg (fun v : FormSpace => v i.succ) (h _ ((hτ.apply_map e (t, z) ht).trans
        (hτ.apply_map e (t, y) ht).symm))
    rw [m.slice_read_sub hB e ht, m.slice_read_sub hB' e ht, toForm_sub, toForm_sub] at h2
    rw [toForm_sub]
    exact sub_eq_zero.2 (sub_left_injective h2)
  exact ((hq B hB).2 e (t, y) ht).trans (((hq B' hB').2 e (t, y) ht).trans (by rw [h1])).symm

/-- **The part of order zero** of the linearised equation commutes with functions of the time. -/
theorem isDiracOver_operator [MeasurableSpace W] [BorelSpace W] [Finite κ]
    {Q : Family m.bundle Unit} (hQ : Q.metric () = 1) (hQV : m.IsTermOf (Q.term ()) V)
    {a : Bifold A → FormSpace} (ha : m.bundle.theory.IsField a) :
    m.bundle.IsDiracOver τ (Q.operator () a) :=
  have ⟨_, hC⟩ := m.ends.exists_isEmbedded
  Family.exists_operator_eq_diracOperator hC hQ
    (fun _ _ ha ha' _ h => m.term_eq_of_slice_eq hτ hδ hQV ha ha' h) ha

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
