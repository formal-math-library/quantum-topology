/-
Solutions over bifolds with ends, whose slices have several components, tend to given critical
connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ComponentSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ExactLimits

/-!
# Solutions near given critical connections of slices with several components

The slices of the ends of a bifold of dimension four may have several components.  A solution over
the orbifold which is close to given critical connections of the slices is, after a gauge
transformation, a connection over the bifold which tends exponentially to them.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isSolutionAfter_components`: solutions on
  the components of the ends.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_tendsTo_of_mem_near_components`.
-/

open scoped Manifold
open GaugeAnalysis InstantonWeb
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open SliceDatum

section Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- Solutions on an end are solutions on its components. -/
theorem QuaternionBundle.Ends.exists_isSolutionAfter_components (W : F.Ends N ε)
    (hN : ∀ k, (N k).term.IsLocal) {A : M → FormSpace} (hA : F.IsConnection A)
    (e : Σ k, ConnectedComponents (N k).Slice) (h : ∃ r, (W.toEnd e.1).IsSolutionAfter A r) :
    ∃ r, (W.components.toEnd e).IsSolutionAfter A r := by
  obtain ⟨r, hr⟩ := h
  refine ⟨max r 0, fun t y ht i => ?_⟩
  obtain ⟨ht1, ht0⟩ := max_lt_iff.1 ht
  have h1 := hr t ((N e.1).inclusion e.2 y) ht1 i
  have h2 := (W.toEnd e.1).isConnection_slice hA ht0
  have h3 := congrFun ((areLocalParts_component hN).toFun_comp e h2) y
  rw [W.slice_components]
  refine Eq.trans (congrArg₂ (· + ·) ?_ (congrArg (fun v => v i) h3)) h1
  exact congrArg _ (W.components_map e (t, y))

end Slice

namespace Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type} [Finite κ]
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)
  [MeasurableSpace W] [BorelSpace W]

/-- **Solutions near the critical connections** `α` of slices with several components tend to them
after a gauge transformation. -/
theorem exists_tendsTo_of_mem_near_components (hSl : ∀ e, (S e).IsLocal)
    (hS : ∀ e, (S e).IsRegular) {a : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    {α : ∀ e, FrameOneForm (N e).atlas} (hα : ∀ e, (N e).bundle.IsConnection (α e))
    {X : ∀ e, {X // (S e).IsCritical X}}
    (hX : ∀ e, (X e).1 = toForm (N e).metric (N e).convex_domain (α e - (N e).form))
    (h : a ∈ m.ends.near X) (hs : ∀ e, ∃ r, (m.ends.toEnd e).IsSolutionAfter a r) {r : ℝ}
    (hr : 0 < r) : ∃ u ∈ m.bundle.gaugeGroup, ∃ B, P.IsConnection B ∧
      m.read (B - m.form) = m.bundle.gaugeTransform u a ∧ D.TendsTo B α r := by
  have hN (e : κ) : ((N e).datum (S e)).term.IsLocal := hSl e
  have h0 (e : κ) : Nonempty ((N e).datum (S e)).CriticalClass := ⟨⟦X e⟧⟩
  have h' := (QuaternionBundle.Ends.near_divide (W := m.ends) (fun _ => rfl)
    (areLocalParts_component hN) X).symm ▸ h
  obtain ⟨u, hu, A₁, -, hA₁, δ₀, hδ₀, hd⟩ :=
    QuaternionBundle.Ends.exists_orderSize_sub_le_exp_of_mem_near (W := m.ends.components)
      (fun e => isRegular_component (hN e.1) (hS e.1) e.2) ha h' fun e =>
        m.ends.exists_isSolutionAfter_components hN ha e (hs e.1)
  have hA₁X (e : κ) (t : ℝ) (y : (N e).Slice) (ht : 1 < ε e * t) :
      A₁ ((m.ends.endAt e).map (t, y)) = liftForm ((X e).1 y) := by
    obtain ⟨k, z, rfl⟩ := ((N e).datum (S e)).exists_inclusion_eq y
    exact hA₁ ⟨e, k⟩ t z ht
  obtain ⟨B, hB, hBu, α', hα', hBα'⟩ :=
    m.exists_tendsTo_of_orderSize_le (ha.gaugeTransform hu) hA₁X hδ₀ hd hr
  have h1 : α' = α := funext fun e => by
    have h2 := isOneForm_sub (hα' e).1 (N e).isConnection
    have h3 := isOneForm_sub (hα e) (N e).isConnection
    refine sub_left_injective (b := (N e).form) ?_
    show α' e - (N e).form = α e - (N e).form
    rw [← ofForm_toForm (N e).metric (N e).convex_domain h2, ← (hα' e).2, hX,
      ofForm_toForm (N e).metric (N e).convex_domain h3]
  exact ⟨u, hu, B, hB, hBu, h1 ▸ hBα'⟩

end Official.BifoldEnds.Model

end FurtherProofs.Orbifold
