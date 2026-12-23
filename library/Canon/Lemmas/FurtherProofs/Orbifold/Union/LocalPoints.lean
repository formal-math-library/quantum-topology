/-
Orbifolds which are locally like another one have the same kinds of points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups

/-!
# Orbifolds which are locally alike

Let an orbifold be covered by the images of partial homeomorphisms from another one, which lift to
the manifolds over the orbifolds.  Then its local groups and its singular set are like those of the
other one.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsSharp.of_isPositive`: the regular points.
* `FurtherProofs.Orbifold.IsLocallyDouble.of_isPositive`: the local groups.
* `FurtherProofs.Orbifold.IsSlight.compl_regular`: the singular set.
-/

open scoped Manifold ContDiff Topology
open Set Module

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}
  (h : ∀ x : X, ∃ j : OpenPartialHomeomorph X' X, x ∈ j.target ∧ T'.IsPositive T j)
include h

/-- Each point of the manifold over the orbifold lies in the image of a local diffeomorphism. -/
private theorem exists_lift (y : Cover I X) : ∃ (j : OpenPartialHomeomorph X' X)
    (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)), y ∈ e.target ∧
      ContMDiffOn I' I ∞ e e.source ∧ (∀ u ∈ e.source, proj (e u) = j (proj u)) ∧
        ∀ u ∈ e.source, e u ∈ regular ↔ u ∈ regular := by
  obtain ⟨j, hy, hj⟩ := h (proj y)
  obtain ⟨e, he, -⟩ := hj _ (j.map_target hy)
  have h1 : e (lift (j.symm (proj y))) = lift (proj y) := by rw [he.apply_lift, j.right_inv hy]
  have h2 : lift (j.symm (proj y)) ∈ (e.trans (move (base y))).source :=
    ⟨he.lift_mem_source, (h1.symm ▸ lift_mem_source y : e _ ∈ (move (base y)).source)⟩
  refine ⟨j, e.trans (move (base y)), ?_, ?_, fun u hu => ?_, fun u hu => ?_⟩
  · convert (e.trans (move (base y))).map_source h2
    exact ((congrArg (move (base y)) h1).trans (move_base y)).symm
  · exact (contMDiffOn_move _).comp (he.contMDiffOn.mono fun u hu => hu.1) fun u hu => hu.2
  · exact (proj_move _ hu.2).trans (he.proj_apply hu.1)
  · exact (move_mem_regular_iff _ hu.2).trans (he.mem_regular_iff hu.1)

/-- **All points with injective projections are regular** if this is so for the other orbifold. -/
theorem OrbifoldSpace.IsSharp.of_isPositive (hX' : IsSharp I' X') : IsSharp I X := by
  rintro y ⟨V, hV, hi⟩
  obtain ⟨j, e, hy, -, he, hr⟩ := exists_lift h y
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.source, e u = y := ⟨_, e.map_target hy, e.right_inv hy⟩
  refine (hr u hu).2 (hX' u ⟨e.source ∩ e ⁻¹' V, Filter.inter_mem (e.open_source.mem_nhds hu)
    ((e.continuousAt hu).preimage_mem_nhds hV), fun v hv w hw hvw => ?_⟩)
  exact e.injOn hv.1 hw.1 (hi hv.2 hw.2 (by rw [he v hv.1, he w hw.1, hvw]))

/-- **The local groups** have order at most two if this is so for the other orbifold. -/
theorem IsLocallyDouble.of_isPositive [I.Boundaryless] [I'.Boundaryless]
    (hX' : IsLocallyDouble I' X') : IsLocallyDouble I X :=
  hasOrder_two_iff.1 fun y => by
    obtain ⟨j, hy, hj⟩ := h (proj y)
    exact hj.hasOrderAt (hasOrder_two_iff.2 hX') hy

/-- All local groups have order at most two, and the regular points are those with injective
projections, if this is so for the other orbifold. -/
theorem IsLocallyDouble.isNearlyDouble [I.Boundaryless] [I'.Boundaryless] (hX : IsSharp I' X')
    (hX' : IsLocallyDouble I' X') : IsNearlyDouble I X :=
  ⟨hX.of_isPositive h, fun y => (hasOrder_two_iff.2 (hX'.of_isPositive h) y).of_dvd (by norm_num),
    ∅, finite_empty, fun y _ => hX'.of_isPositive h y⟩

/-- **The singular set** is slight if this is so for the other orbifold. -/
theorem IsSlight.compl_regular [I'.Boundaryless] (hE : 2 ≤ finrank ℝ E)
    (hEE' : finrank ℝ E = finrank ℝ E')
    (hX' : IsSlight I' (regular : Set (Cover I' X'))ᶜ) :
    IsSlight I (regular : Set (Cover I X))ᶜ := by
  let L : E ≃L[ℝ] E' := .ofFinrankEq hEE'
  refine IsSlight.of_forall isOpen_regular.isClosed_compl hE fun y _ => ?_
  obtain ⟨j, e, hy, he, -, hr⟩ := exists_lift h y
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.source, e u = y := ⟨_, e.map_target hy, e.right_inv hy⟩
  let φ := extChartAt I' u
  have h1 : IsOpen (φ.target ∩ φ.symm ⁻¹' e.source) :=
    (continuousOn_extChartAt_symm u).isOpen_inter_preimage (isOpen_extChartAt_target u)
      e.open_source
  have h2 := hX'.dimH_add_two_le u
  refine ⟨e '' (e.source ∩ φ.source), e.image_mem_nhds hu (Filter.inter_mem
    (e.open_source.mem_nhds hu) (extChartAt_source_mem_nhds u)), _,
      L ⁻¹' (φ '' (φ.source ∩ regularᶜ) ∩ (φ.target ∩ φ.symm ⁻¹' e.source)),
      fun v => e (φ.symm (L v)), h1.preimage L.continuous, preimage_mono inter_subset_right,
      ?_, ?_, ?_⟩
  · refine (he.of_le (mod_cast le_top)).comp ((contMDiffOn_extChartAt_symm u).comp
      L.contDiff.contMDiff.contMDiffOn fun v hv => hv.1) fun v hv => hv.2
  · rintro _ ⟨⟨v, ⟨hv, hvu⟩, rfl⟩, hvr⟩
    have h3 : φ.symm (φ v) = v := φ.left_inv hvu
    refine ⟨L.symm (φ v), ?_, by simp [h3]⟩
    rw [mem_preimage, L.apply_symm_apply]
    exact ⟨⟨v, ⟨hvu, fun h => hvr ((hr v hv).2 h)⟩, rfl⟩, φ.map_source hvu,
      by rwa [mem_preimage, h3]⟩
  · rw [hEE']
    refine (add_le_add_left ?_ 2).trans h2
    rw [L.dimH_preimage]
    exact dimH_mono inter_subset_left

end FurtherProofs.Orbifold
