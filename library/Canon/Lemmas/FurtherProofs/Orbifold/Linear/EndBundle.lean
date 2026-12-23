/-
Bundles over the ends of an orbifold which are those of the slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End

/-!
# Bundles over cylindrical ends of orbifolds

On a cylindrical end a bundle may be the pull-back of a bundle over the slice, where the fibres are
turned by a fixed isometry.  The one-forms on an end, for example, are the pairs of a section and a
one-form over the slices.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle`: the bundle is that of the slices.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle.isSmooth_pull`,
  `FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle.deriv_pull`: sections and their
  derivatives.
* `FurtherProofs.Orbifold.MetricFrame.End.IsSliceBundle.exists_isSmooth`: sections with
  compact support over the cylinder as sections over the orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame.End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X (n + 1)} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {e : T.End J} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] {F : MetricBundle T V} {F₁ : MetricBundle e.frame S} {ρ : V ≃ₗᵢ[ℝ] S}

/-- On the end the bundle `F` is the bundle `F₁` over the slices, where `ρ` identifies the
fibres. -/
def IsSliceBundle (e : T.End J) (F : MetricBundle T V) (F₁ : MetricBundle e.frame S)
    (ρ : V ≃ₗᵢ[ℝ] S) : Prop :=
  ∃ G : MetricBundle e.frame.cylinder V, G.IsIdentification F e.map ∧
    IsParallel G F₁.cylinder ρ.toLinearEquiv.toLinearMap

namespace IsSliceBundle

variable [I.Boundaryless] [J.Boundaryless] [FiniteDimensional ℝ V] (h : e.IsSliceBundle F F₁ ρ)
include h

/-- **A section with compact support over the end** is one over the orbifold. -/
theorem exists_isSmooth [FiniteDimensional ℝ S] [T2Space X] {v : ℝ × e.Slice → S}
    (hv : F₁.cylinder.IsSmooth v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ e.map.source) :
    ∃ u, F.IsSmooth u ∧ HasCompactSupport u ∧ tsupport u ⊆ e.map '' tsupport v ∧
      ∀ p, ρ (e.pull u p) = v p := by
  obtain ⟨G, hG, hρ⟩ := h
  have hK : IsCompact (e.map '' tsupport v) :=
    hc.isCompact.image_of_continuousOn (e.map.continuousOn.mono hs)
  set u : X → V := e.map.target.indicator fun x => ρ.symm (v (e.map.symm x)) with hu
  have h1 (p : ℝ × e.Slice) (hp : p ∈ e.map.source) : u (e.map p) = ρ.symm (v p) := by
    rw [hu, indicator_of_mem (e.map.map_source hp), e.map.left_inv hp]
  have h2 : tsupport u ⊆ e.map '' tsupport v := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    have hx' : x ∈ e.map.target := mem_of_indicator_ne_zero hx
    refine ⟨e.map.symm x, subset_tsupport v fun h0 => hx ?_, e.map.right_inv hx'⟩
    rw [hu, indicator_of_mem hx', h0, map_zero]
  refine ⟨u, MetricBundle.isSmooth_iff.2 fun x => ?_,
    hK.of_isClosed_subset (isClosed_tsupport u) h2, h2, fun p => ?_⟩
  · by_cases hx : x ∈ tsupport u
    · obtain ⟨p, hp, rfl⟩ := h2 hx
      have hp' := hs hp
      refine (hG.isSmoothAt_comp_iff hp').1 ?_
      refine MetricBundle.IsSmoothAt.congr_of_eventuallyEq ((hρ.symm.isSmooth hv).isSmoothAt p) ?_
      filter_upwards [e.map.open_source.mem_nhds hp'] with q hq using h1 q hq
    · exact (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 hx)
  · by_cases hp : p ∈ e.map.source
    · rw [pull_apply u hp, h1 p hp, ρ.apply_symm_apply]
    · rw [pull, indicator_of_notMem hp, map_zero,
        image_eq_zero_of_notMem_tsupport fun h0 => hp (hs h0)]

variable {u : X → V} (hu : F.IsSmooth u) {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ p ∈ e.map.source, e.sign * p.1 ≤ δ → u (e.map p) = 0)
include hu hδ h0

/-- A smooth section which vanishes at small times is a smooth section over the cylinder. -/
theorem isSmooth_pull [FiniteDimensional ℝ S] :
    F₁.cylinder.IsSmooth fun p => ρ (e.pull u p) := by
  obtain ⟨G, hG, hρ⟩ := h
  exact hρ.isSmooth (End.isSmooth_pull hG hu hδ h0)

/-- Its derivatives are those on the end. -/
theorem deriv_pull (i : Fin (n + 1)) (p : ℝ × e.Slice) :
    F₁.cylinder.deriv i (fun p => ρ (e.pull u p)) p = ρ (e.pull (F.deriv i u) p) := by
  obtain ⟨G, hG, hρ⟩ := h
  refine (hρ.deriv ((End.isSmooth_pull hG hu hδ h0).isDiffAt p) i).trans ?_
  rw [End.deriv_pull hG hu hδ h0]
  rfl

end IsSliceBundle

end FurtherProofs.Orbifold.MetricFrame.End
