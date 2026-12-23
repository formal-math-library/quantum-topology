/-
The instanton homology of a slice with a handle.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.CappedFun
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Gluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Marked
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official
import Canon.Lemmas.FurtherProofs.PropertyP.Count.BallPartition
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Closure

/-!
# The instanton homology of a slice with a handle

A slice gets a handle in a ball away from its surface and its curve.  These stay as they are, and
the slice with the handle separates the ends of the cylinder over the slice.  So its instanton
homology contains that of the slice.

## Main result

* `FurtherProofs.InstantonKnot.exists_handle`
-/

open Set Function Module Topology InstantonFloer.Admissible
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Handle (Ball IsHandle outside)
open AdmissibleFloer (apply_mem_maxGenEigenspace)

/-- **A handle keeps instanton homology.**  A slice gets a handle in a ball away from its curve and
its surface.  If the operator of a point has the value `p`, so it has afterwards. -/
theorem exists_handle (F : Values) (L : OperatorLaws) {N : FloerSlice} (e : Ball N.Space)
    (he : ∀ y ∈ e.core, y ∉ N.marked.curve ∧ N.marked.surface y ≠ 1) :
    ∃ (K : FloerSlice) (b : Bool → EuclideanSpace ℝ (Fin 3) → N.Space) (q : N.Space → K.Space),
      IsHandle b q ∧ (∀ x, b true x ∈ e.core ∧ 1 / 4 < e.toFun (b true x) 0) ∧
      (∀ x, b false x ∈ e.core ∧ e.toFun (b false x) 0 < -(1 / 4)) ∧
      (∀ y ∈ outside b, N.marked.orientation.PreservesAt K.marked.orientation q y ∧
        (q y ∈ K.marked.curve ↔ y ∈ N.marked.curve)) ∧
      ∀ p, End.maxGenEigenspace N.orientation.muPoint p ≠ ⊥ →
        End.maxGenEigenspace K.orientation.muPoint p ≠ ⊥ := by
  obtain ⟨b, q, hq, hbt, hbf, hq0, hqc⟩ := e.exists_isHandle
  obtain ⟨oK, hc, hK⟩ := e.exists_isCrossNeck N.marked.orientation
  have hb (s x) : b s x ∈ e.core := by
    cases s
    exacts [(hbf x).1, (hbt x).1]
  have hout : IsPreconnected (outside b) := by
    refine PropertyP.isPreconnected_compl_iUnion_image_closedBall ?_ hq.isOpenEmbedding
      (fun s s' h => ?_) (by norm_num) (by norm_num)
    · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    · refine Disjoint.mono (image_subset_range _ _) (image_subset_range _ _) ?_
      cases s <;> cases s'
      exacts [(h rfl).elim, hq.disjoint, hq.disjoint.symm, (h rfl).elim]
  -- a point away from the handle
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero N.marked.odd_ncard.pos.ne'
  have h0 : y₀ ∉ e.core := fun h => (he y₀ h).1 hy₀.1
  have hcore {y : N.Space} (hy : y ∉ e.core) : y ∉ ⋃ s, b s '' Metric.ball 0 2 := by
    simp only [mem_iUnion, not_exists]
    rintro s ⟨x, -, rfl⟩
    exact hy (hb s x)
  have h1 : y₀ ∈ outside b := by
    simp only [outside, mem_compl_iff, mem_iUnion, not_exists]
    rintro s ⟨x, -, rfl⟩
    exact h0 (hb s x)
  have : ConnectedSpace e.slice := by
    refine connectedSpace_iff_univ.2 ?_
    rw [← hq.image_outside]
    exact ⟨⟨_, mem_image_of_mem q h1⟩, hout.image q fun y hy =>
      (hq.isLocalDiffeomorphOn ⟨y, hy⟩).contMDiffAt.continuousAt.continuousWithinAt⟩
  have hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : e.slice => y.1.2 := contMDiff_snd.comp e.contMDiff_val
  have hq1 : N.marked.orientation.PreservesAt oK q y₀ := by
    have h2 : (q y₀).1.2 = y₀ := congrArg Prod.snd (hq0 y₀ (hcore h0))
    refine (hK (q y₀) (h2.symm ▸ h0)).of_comp_left ?_ (hp.mdifferentiable (by simp) _)
      ((hq.isLocalDiffeomorphOn ⟨y₀, h1⟩).contMDiffAt.mdifferentiableAt (by simp))
    refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    filter_upwards [e.isCompact_core.isClosed.isOpen_compl.mem_nhds h0] with y hy
    exact (congrArg Prod.snd (hq0 y (hcore hy))).symm
  obtain ⟨a, ⟨d⟩⟩ := L.exists_data (Handle.marked he hK)
  obtain ⟨ε, hε⟩ := L.exists_isParity d
  obtain ⟨f, hf, hfp⟩ := Handle.exists_injective F he hK hc d hε
    (SurgeryFrame.nonempty_orientedFrame _)
  refine ⟨.ofData d hε (SurgeryFrame.nonempty_orientedFrame _), b, q, hq, hbt, hbf,
    fun y hy => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · exact hq1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hout
      (fun x hx => hq.isLocalDiffeomorphOn ⟨x, hx⟩) h1 hy
  · show (q y).1.2 ∈ N.marked.curve ↔ _
    by_cases h2 : y ∈ ⋃ s, b s '' Metric.ball 0 2
    · obtain ⟨s, x, -, rfl⟩ := mem_iUnion.1 h2
      refine iff_of_false (fun h3 => (he _ (hqc s x ?_)).1 h3) (he _ (hb s x)).1
      by_contra! h3
      exact hy (mem_iUnion.2 ⟨s, x, mem_closedBall_zero_iff.2 h3, rfl⟩)
    · rw [hq0 y h2]
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hp
    exact (Submodule.ne_bot_iff _).2 ⟨f x, apply_mem_maxGenEigenspace hfp hx,
      (map_ne_zero_iff f hf).2 hx0⟩

end FurtherProofs.InstantonKnot
