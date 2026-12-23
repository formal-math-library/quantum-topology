/-
Instantons over a bifold with cylindrical ends whose slices have several components.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions

/-!
# Slices with several components

The slices of the ends of a bifold may have several components.  The equation of anti-self-duality
with perturbations of the slices is then one for the components of the slices, and solutions with
limits tend to critical connections on each component.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_family_components`: the family of
  equations.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_tendsTo_components`: the limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open SliceDatum

section Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The restriction of a connection to a component of a slice. -/
theorem QuaternionBundle.Ends.slice_components (W : F.Ends N ε)
    (e : Σ k, ConnectedComponents (N k).Slice) (A : M → FormSpace) (t : ℝ) :
    (W.components.toEnd e).slice A t = (W.toEnd e.1).slice A t ∘ (N e.1).inclusion e.2 :=
  funext fun y => PiLp.ext fun i => congrArg (fun x => A x i.succ) (W.components_map e (t, y))

end Slice

namespace Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type} [Finite κ]
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)
  [MeasurableSpace W] [BorelSpace W]

/-- **The equation with terms on the ends**, whose slices may have several components. -/
theorem exists_family_components {S' : ∀ e, SliceTerm (N e).quaternions}
    (hSl : ∀ e, (S e).IsLocal) (hSl' : ∀ e, (S' e).IsLocal)
    {v v' : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
    (hδ : 0 ≤ δ) (hS : ∀ e, (N e).IsTermOf (S e) (v e)) (hS' : ∀ e, (N e).IsTermOf (S' e) (v' e))
    {φ ψ : κ → ℝ → ℝ} (hφ : ∀ e, ContDiff ℝ ∞ (φ e)) (hψ : ∀ e, ContDiff ℝ ∞ (ψ e)) {r r' : ℝ}
    (hr : 0 < r) (h0 : ∀ e t, ε e * t ≤ ρ e + δ + r → φ e t = 0 ∧ ψ e t = 0)
    (h1 : ∀ e t, ρ e + δ + r' ≤ ε e * t → φ e t = 1 ∧ ψ e t = 0) :
    ∃ Q : Family m.bundle Unit, Q.metric () = 1 ∧ Q.IsCylindrical m.ends.components ∧
      Q.IsSlicedAfter m.ends.components 0 r ∧
        m.IsTermOf (Q.term ()) (fun e t C => φ e t • v e C + ψ e t • v' e C) ∧
          ((∀ e, (S e).IsSmoothTerm) → (∀ e, (S' e).IsSmoothTerm) →
            Q.fixedTerm.IsSmoothTerm ∧ IsEmpty Q.Index) := by
  obtain ⟨Q, hQ, hQc, hQs, hQ0, hQ', hQS, -⟩ := m.ends.components.exists_weightedFamily
    (fun e => (((N e.1).datum (S' e.1)).component e.2).term) (fun _ => isClosed_univ)
    (fun _ => dependsOn_univ _) (fun _ => dependsOn_univ _)
    (φ := fun e t => φ e.1 (D.time δ e.1 t)) (ψ := fun e t => ψ e.1 (D.time δ e.1 t)) (R' := r')
    (fun e => (hφ e.1).comp (contDiff_id.add contDiff_const))
    (fun e => (hψ e.1).comp (contDiff_id.add contDiff_const)) hr
    (fun e t ht => h0 e.1 _ (by rw [D.sign_mul_time]; linarith))
    (fun e t ht => h1 e.1 _ (by rw [D.sign_mul_time]; linarith))
  refine ⟨Q, hQ, hQc, hQs, m.isTermOf_add hδ hS hS' hQ0 fun a ha e p hp => ?_, fun h h' =>
    hQS (fun e => isSmoothTerm_component (N := (N e.1).datum (S e.1)) (h e.1) e.2) fun e =>
      isSmoothTerm_component (N := (N e.1).datum (S' e.1)) (h' e.1) e.2⟩
  obtain ⟨t, z⟩ := p
  obtain ⟨k, y, rfl⟩ := ((N e).datum (S e)).exists_inclusion_eq z
  have h2 := (m.ends.toEnd e).isConnection_slice ha hp
  have h3 := hQ' a ha ⟨e, k⟩ (t, y) hp
  rw [m.ends.components_map ⟨e, k⟩ (t, y), m.ends.slice_components ⟨e, k⟩ a t] at h3
  exact h3.trans (congrArg liftForm (congrArg₂ (· + ·)
    (congrArg _ (congrFun ((areLocalParts_component (N := fun e => (N e).datum (S e))
      hSl).toFun_comp ⟨e, k⟩ h2) y))
    (congrArg _ (congrFun ((areLocalParts_component (N := fun e => (N e).datum (S' e))
      hSl').toFun_comp ⟨e, k⟩ h2) y))))

/-- **Solutions with limits** are those which tend exponentially to critical connections. -/
theorem exists_tendsTo_components (hSl : ∀ e, (S e).IsLocal) (hS : ∀ e, (S e).IsRegular)
    {a : Bifold A → FormSpace} (ha : m.bundle.IsConnection a) {x : ∀ e, (S e).CriticalClass}
    (hx : a ∈ withLimits m.ends.toEnd x) (h : ∀ e, ∃ r, (m.ends.toEnd e).IsSolutionAfter a r)
    {r : ℝ} (hr : 0 < r) : ∃ u ∈ m.bundle.gaugeGroup, ∃ B, P.IsConnection B ∧
      m.read (B - m.form) = m.bundle.gaugeTransform u a ∧
        ∃ (X : ∀ e, {X // (S e).IsCritical X}) (α : ∀ e, FrameOneForm (N e).atlas),
          (∀ e, (⟦X e⟧ : (S e).CriticalClass) = x e) ∧
          (∀ e, (N e).bundle.IsConnection (α e) ∧
            (X e).1 = toForm (N e).metric (N e).convex_domain (α e - (N e).form)) ∧
              D.TendsTo B α r := by
  have hN (e : κ) : ((N e).datum (S e)).term.IsLocal := hSl e
  have h0 (e : κ) : Nonempty ((N e).datum (S e)).CriticalClass := ⟨x e⟩
  have hx' := (m.ends.withLimits_components hN x).symm ▸ (show a ∈ m.ends.withLimits x from hx)
  obtain ⟨u, hu, Y, A₁, hA₁, hY, hYx, δ₀, hδ₀, hd⟩ :=
    QuaternionBundle.Ends.exists_orderSize_sub_le_exp (W := m.ends.components)
      (fun e => isRegular_component (hN e.1) (hS e.1) e.2) ha hx' fun e => by
        obtain ⟨r, hr⟩ := h e.1
        refine ⟨max r 0, fun t y ht i => ?_⟩
        obtain ⟨ht1, ht0⟩ := max_lt_iff.1 ht
        have h1 := hr t (((N e.1).datum (S e.1)).inclusion e.2 y) ht1 i
        have h2 := (m.ends.toEnd e.1).isConnection_slice ha ht0
        have h3 := congrFun ((areLocalParts_component hN).toFun_comp e h2) y
        rw [m.ends.slice_components]
        refine Eq.trans (congrArg₂ (· + ·) ?_ (congrArg (fun v => v i) h3)) h1
        exact congrArg _ (m.ends.components_map e (t, y))
  -- the critical connections of the slices
  have hε (e : κ) : 1 < ε e * (2 * ε e) := by
    rw [mul_left_comm, m.ends.sign_mul_self]
    norm_num
  have hYs (e : κ) (k) : (m.ends.toEnd e).slice A₁ (2 * ε e) ∘ ((N e).datum (S e)).inclusion k =
      (Y ⟨e, k⟩).1 := by
    rw [← m.ends.slice_components ⟨e, k⟩]
    exact funext fun y => PiLp.ext fun i =>
      congrArg (fun v : FormSpace => v i.succ) (hY ⟨e, k⟩ _ y (hε e))
  let X (e : κ) : {X // (S e).IsCritical X} :=
    ⟨(m.ends.toEnd e).slice A₁ (2 * ε e), (isCritical_iff_component (hN e)).2 fun k =>
      (hYs e k).symm ▸ (Y ⟨e, k⟩).2⟩
  have hX (e : κ) : (⟦X e⟧ : (S e).CriticalClass) = x e :=
    (bijective_componentClass (hN e)).1 (funext fun k =>
      (congrArg (Quotient.mk _) (Subtype.ext (hYs e k))).trans (hYx ⟨e, k⟩))
  have hA₁X (e : κ) (t : ℝ) (y : (N e).Slice) (ht : 1 < ε e * t) :
      A₁ ((m.ends.endAt e).map (t, y)) = liftForm ((X e).1 y) := by
    obtain ⟨k, z, rfl⟩ := ((N e).datum (S e)).exists_inclusion_eq y
    rw [← m.ends.components_map ⟨e, k⟩ (t, z)]
    exact (hY ⟨e, k⟩ t z ht).trans (congrArg liftForm (congrFun (hYs e k) z).symm)
  obtain ⟨B, hB, hBu, α, hα, h1⟩ := m.exists_tendsTo_of_orderSize_le (ha.gaugeTransform hu) hA₁X
    hδ₀ hd hr
  exact ⟨u, hu, B, hB, hBu, X, α, hX, hα, h1⟩

end Official.BifoldEnds.Model

end FurtherProofs.Orbifold
