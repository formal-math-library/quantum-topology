/-
The components of three-orbifolds with a bundle and a perturbation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global

/-!
# The components of three-orbifolds

A closed three-orbifold with a metric, a bundle and a perturbation has finitely many components,
which are such orbifolds as well.  If the perturbation is local then the critical connections are
the families of critical connections over the components.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.onPart N O hO`: the closed and open part `O`.
* `FurtherProofs.Orbifold.SliceDatum.component N k`: the component `k`, with its inclusion
  `FurtherProofs.Orbifold.SliceDatum.inclusion N k`.
* `FurtherProofs.Orbifold.SliceDatum.glue f`: functions which are given on the components.
* `FurtherProofs.Orbifold.SliceDatum.componentClass`: the classes of the components of a critical
  connection.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.isCritical_iff_component`: the critical connections.
* `FurtherProofs.Orbifold.SliceDatum.bijective_componentClass`: the critical classes.
-/

open scoped Manifold Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Part

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **Open parts** of orbifolds whose local groups are small off finitely many points. -/
theorem IsNearlyDouble.onPart [IsNearlyDouble I X] (O : Opens X) : IsNearlyDouble I O where
  isSharp (y : coverOver I O) := fun ⟨V, hV, hi⟩ => IsNearlyDouble.isSharp y.1
    ⟨Subtype.val '' V, (coverOver I O).2.isOpenMap_subtype_val.image_mem_nhds hV, by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
      exact congrArg Subtype.val (hi hu hv (Subtype.ext e))⟩
  hasOrder := IsNearlyDouble.hasOrder.openPart O
  exists_finite := by
    obtain ⟨P, hP, h⟩ := IsNearlyDouble.exists_finite (I := I) (X := X)
    refine ⟨Subtype.val ⁻¹' P, hP.preimage Subtype.val_injective.injOn,
      fun (y : coverOver I O) hy => ?_⟩
    obtain ⟨W, hW, h1⟩ := h y.1 hy
    refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt hW, fun u hu => ?_⟩
    refine (encard_le_encard_of_injOn (f := (Subtype.val : coverOver I O → Cover I X))
      (fun z hz => ?_) Subtype.val_injective.injOn).trans (h1 _ hu)
    exact ⟨hz.1, congrArg Subtype.val hz.2⟩

end Part

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

/-- The slice over a closed and open part. -/
def onPart (N : SliceDatum J) (O : Opens N.Slice) (hO : IsClosed (O : Set N.Slice)) [Nonempty O] :
    SliceDatum J :=
  letI := borel O
  haveI : BorelSpace O := ⟨rfl⟩
  haveI : CompactSpace O := isCompact_iff_compactSpace.1 hO.isCompact
  haveI := IsNearlyDouble.onPart (I := J) O
  { Slice := O
    frame := N.frame.onPart O
    bundle := N.bundle.onPart O
    term := N.term.onPart O hO }

variable (N : SliceDatum J)

instance : LocallyConnectedSpace N.Slice := OrbifoldSpace.locallyConnectedSpace_quotient J N.Slice

/-- The component `k` as an open part. -/
def componentPart (k : ConnectedComponents N.Slice) : Opens N.Slice :=
  ⟨(↑) ⁻¹' {k}, (isOpen_discrete {k}).preimage ConnectedComponents.continuous_coe⟩

omit [J.Boundaryless] in
theorem isClosed_componentPart (k : ConnectedComponents N.Slice) :
    IsClosed (N.componentPart k : Set N.Slice) :=
  (isClosed_discrete {k}).preimage ConnectedComponents.continuous_coe

omit [J.Boundaryless] in
theorem isConnected_componentPart (k : ConnectedComponents N.Slice) :
    IsConnected (N.componentPart k : Set N.Slice) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
  show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

instance (k : ConnectedComponents N.Slice) : Nonempty (N.componentPart k) :=
  (N.isConnected_componentPart k).nonempty.to_subtype

/-- **The components** of a slice, with their metric, bundle and perturbation. -/
def component (k : ConnectedComponents N.Slice) : SliceDatum J :=
  N.onPart (N.componentPart k) (N.isClosed_componentPart k)

instance (k : ConnectedComponents N.Slice) : ConnectedSpace (N.component k).Slice :=
  isConnected_iff_connectedSpace.1 (N.isConnected_componentPart k)

/-- The inclusion of the component `k`. -/
def inclusion (k : ConnectedComponents N.Slice) :
    OpenPartialHomeomorph (N.component k).Slice N.Slice :=
  (N.componentPart k).openPartialHomeomorphSubtypeCoe inferInstance

theorem isClopenPart_component (k : ConnectedComponents N.Slice) :
    N.bundle.toMetricBundle.IsClopenPart (N.component k).bundle.toMetricBundle (N.inclusion k) :=
  N.bundle.toMetricBundle.isClopenPart_onPart (N.isClosed_componentPart k) inferInstance

theorem component_term (k : ConnectedComponents N.Slice) :
    (N.component k).term = (N.isClopenPart_component k).restrictTerm N.term := rfl

/-! ### Gluing -/

/-- Each point is in one of the components. -/
theorem exists_inclusion_eq (x : N.Slice) : ∃ k y, N.inclusion k y = x := ⟨x, ⟨x, rfl⟩, rfl⟩

variable {N}

/-- The function which is `f k` on the component `k`. -/
def glue {V : Type*} (f : ∀ k, (N.component k).Slice → V) (x : N.Slice) : V :=
  f x (⟨x, rfl⟩ : N.componentPart x)

@[simp]
theorem glue_comp_inclusion {V : Type*} (f : ∀ k, (N.component k).Slice → V)
    (k : ConnectedComponents N.Slice) : glue f ∘ N.inclusion k = f k := by
  funext y
  obtain ⟨x, hx⟩ : N.componentPart k := y
  obtain rfl : (x : ConnectedComponents N.Slice) = k := hx
  rfl

theorem eq_of_forall_comp_inclusion {V : Type*} {f g : N.Slice → V}
    (h : ∀ k, f ∘ N.inclusion k = g ∘ N.inclusion k) : f = g := funext fun x => by
  obtain ⟨k, y, rfl⟩ := N.exists_inclusion_eq x
  exact congrFun (h k) y

/-- A form is a connection if it is one over each component. -/
theorem isConnection_iff_component {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    N.bundle.IsConnection A ↔ ∀ k, (N.component k).bundle.IsConnection (A ∘ N.inclusion k) := by
  refine ⟨fun hA k => (N.isClopenPart_component k).isConnection_comp hA, fun hA =>
    ⟨(MetricBundle.IsClopenPart.isSmooth_iff_forall (fun k => (N.isClopenPart_component k).forms)
      N.exists_inclusion_eq).2 fun k => (hA k).1, fun x => ?_⟩⟩
  obtain ⟨k, y, rfl⟩ := N.exists_inclusion_eq x
  exact (hA k).2 y

/-- A function is a gauge transformation if it is one over each component. -/
theorem mem_gaugeGroup_iff_component {u : N.Slice → ℍ[ℝ]} : u ∈ N.bundle.gaugeGroup ↔
    ∀ k, u ∘ N.inclusion k ∈ (N.component k).bundle.gaugeGroup := by
  refine ⟨fun hu k => (N.isClopenPart_component k).comp_mem_gaugeGroup hu, fun hu =>
    ⟨(MetricBundle.IsClopenPart.isSmooth_iff_forall N.isClopenPart_component
      N.exists_inclusion_eq).2 fun k => (hu k).1, fun x => ?_⟩⟩
  obtain ⟨k, y, rfl⟩ := N.exists_inclusion_eq x
  exact (hu k).2 y

/-- Connections are gauge equivalent if they are so over each component. -/
theorem isGaugeEquivalent_iff_component {A B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    N.bundle.IsGaugeEquivalent A B ↔ ∀ k,
      (N.component k).bundle.IsGaugeEquivalent (A ∘ N.inclusion k) (B ∘ N.inclusion k) := by
  refine ⟨fun ⟨u, hu, h⟩ k => ⟨u ∘ N.inclusion k,
    (N.isClopenPart_component k).comp_mem_gaugeGroup hu,
    ((N.isClopenPart_component k).gaugeTransform_comp hu A).symm.trans
      (congrArg (· ∘ N.inclusion k) h)⟩, fun h => ?_⟩
  choose u hu h using h
  have hu' : glue u ∈ N.bundle.gaugeGroup :=
    mem_gaugeGroup_iff_component.2 fun k => by rw [glue_comp_inclusion]; exact hu k
  refine ⟨glue u, hu', eq_of_forall_comp_inclusion fun k => ?_⟩
  rw [(N.isClopenPart_component k).gaugeTransform_comp hu', glue_comp_inclusion]
  exact h k

/-! ### Critical connections -/

/-- **A connection is critical** if it is critical over each component. -/
theorem isCritical_iff_component (hN : N.term.IsLocal)
    {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    N.term.IsCritical A ↔ ∀ k, (N.component k).term.IsCritical (A ∘ N.inclusion k) := by
  refine ⟨fun hA k => (N.isClopenPart_component k).isCritical_comp hN hA, fun hA => ?_⟩
  have hA' : N.bundle.IsConnection A := isConnection_iff_component.2 fun k => (hA k).1
  refine ⟨hA', fun i x => ?_⟩
  obtain ⟨k, y, rfl⟩ := N.exists_inclusion_eq x
  exact ((N.isClopenPart_component k).isCritical_comp_iff hN hA').1 (hA k) i y

/-- The classes of the components of a critical connection. -/
def componentClass (hN : N.term.IsLocal) (s : N.CriticalClass) (k : ConnectedComponents N.Slice) :
    (N.component k).CriticalClass :=
  Quotient.map (fun A : {A // N.term.IsCritical A} =>
    (⟨A.1 ∘ N.inclusion k, (isCritical_iff_component hN).1 A.2 k⟩ :
      {A // (N.component k).term.IsCritical A}))
    (fun _ _ h => isGaugeEquivalent_iff_component.1 h k) s

/-- **The critical classes** of a slice are the families of critical classes of its components. -/
theorem bijective_componentClass (hN : N.term.IsLocal) :
    Function.Bijective (componentClass hN) := by
  refine ⟨fun s t h => ?_, fun s => ?_⟩
  · induction s using Quotient.inductionOn with | _ A
    induction t using Quotient.inductionOn with | _ B
    exact Quotient.sound (isGaugeEquivalent_iff_component.2 fun k => Quotient.exact (congrFun h k))
  · have h1 (k : ConnectedComponents N.Slice) : glue (fun k => (s k).out.1) ∘ N.inclusion k =
        (s k).out.1 := glue_comp_inclusion _ k
    refine ⟨⟦⟨glue fun k => (s k).out.1, (isCritical_iff_component hN).2 fun k => ?_⟩⟧,
      funext fun k => ?_⟩
    · rw [h1]
      exact (s k).out.2
    · refine Eq.trans ?_ (s k).out_eq
      exact congrArg (Quotient.mk _) (Subtype.ext (h1 k))

end SliceDatum

end FurtherProofs.Orbifold
