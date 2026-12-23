/-
The regions of the basepoints in the diagram of a flow with boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Domains
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Foot
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Inner

/-!
# The regions of the basepoints

A diagram is read off from a flow with the same zeros as a changed flow and with the same orbits
near the middle discs of the boxes.  A basepoint under the middle disc of a box lies in the region
of the feet of this disc.

## Main definitions

* `RimField.FlowBoxes.ReadsBoxes`: such a diagram.

## Main results

* `RimField.FlowBoxes.ReadsBoxes.nonempty_homeomorph`: the region is an open disc.
* `RimField.FlowBoxes.ReadsBoxes.exists_rim_of_mem_closure`: the crossings in its closure are feet
  of the rim.
-/

noncomputable section

open Set Filter Topology
open Canon (ClosedOrientedManifold LinearZeroFlow)
open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {D : PointedDiagram}

/-- The lower circles of a diagram are the feet of the saddles of index one. -/
theorem FlowReading.iUnion_range_lower (R : FlowReading H D) :
    ⋃ i, range (D.lower i) = lowerFeet H R.collar := by
  ext z
  simp only [mem_iUnion, R.range_lower, lowerFeet]
  exact ⟨fun ⟨i, h⟩ => ⟨R.lowIndex i, (R.lowIndex i).2, h⟩,
    fun ⟨q, hq, h⟩ => ⟨R.lowIndex.symm ⟨q, hq⟩, by simpa using h⟩⟩

/-- The upper circles of a diagram are the feet of the saddles of index two. -/
theorem FlowReading.iUnion_range_upper (R : FlowReading H D) :
    ⋃ i, range (D.upper i) = upperFeet H R.collar := by
  ext z
  simp only [mem_iUnion, R.range_upper, upperFeet]
  exact ⟨fun ⟨i, h⟩ => ⟨R.highIndex i, (R.highIndex i).2, h⟩,
    fun ⟨q, hq, h⟩ => ⟨R.highIndex.symm ⟨q, hq⟩, by simpa using h⟩⟩

namespace RimField.FlowBoxes

variable {N : ℕ} {B : FlowBoxes M.carrier N}

/-- A diagram read off from a flow with the same zeros as a changed flow, on a surface between the
graphs of the changed flow, near the middle discs with the same orbits. -/
structure ReadsBoxes (h : B.Settles) (h' : B.reverse.Settles) (R : FlowReading H D)
    (C : D.Surface × ℝ → M.carrier) : Prop where
  zeros_eq : H.zeros = (toLinearZeroFlow h h').zeros
  isFlowCollar : IsFlowCollar ℂ (toLinearZeroFlow h h') C
  eventually_eq : ∀ i, ∀ z ∈ closure (B.middleFeet C i (Metric.ball 0 1)),
    ∀ᶠ z' in 𝓝 z, ∀ t, R.collar (z', t) = C (z', t)

namespace ReadsBoxes

variable {h : B.Settles} {h' : B.reverse.Settles} {R : FlowReading H D}
  {C : D.Surface × ℝ → M.carrier} (hB : ReadsBoxes h h' R C)
include hB

theorem mem_lower_iff {z : D.Surface} (hz : ∀ t, R.collar (z, t) = C (z, t)) :
    z ∈ ⋃ i, range (D.lower i) ↔ z ∈ lowerFeet (toLinearZeroFlow h h') C := by
  simp only [R.iUnion_range_lower, lowerFeet, comingFrom, mem_ofPred_eq, hB.zeros_eq, hz]

theorem mem_upper_iff {z : D.Surface} (hz : ∀ t, R.collar (z, t) = C (z, t)) :
    z ∈ ⋃ i, range (D.upper i) ↔ z ∈ upperFeet (toLinearZeroFlow h h') C := by
  simp only [R.iUnion_range_upper, upperFeet, goingTo, mem_ofPred_eq, hB.zeros_eq, hz]

variable {m : Fin D.k} {i : Fin N} (hw : D.w m ∈ B.middleFeet C i (Metric.ball 0 1))
include hw

/-- The region of a basepoint under the middle disc of a box. -/
theorem baseRegion_eq : baseRegion D m = B.middleFeet C i (Metric.ball 0 1) := by
  have hC := hB.isFlowCollar
  obtain ⟨F, hF, hFr, -⟩ := exists_isOpenEmbedding_middleFeet hC i
  have hball : PreconnectedSpace (Metric.ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball 0 1).isPreconnected
  have heq := fun z hz => (hB.eventually_eq i z hz).self_of_nhds
  have hsub : B.middleFeet C i (Metric.ball 0 1) ⊆
      ((⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i))ᶜ := fun z hz => by
    have h1 := heq z (subset_closure hz)
    rintro (h2 | h2)
    exacts [middleFeet_subset hC i hz (.inl ((hB.mem_lower_iff h1).1 h2)),
      middleFeet_subset hC i hz (.inr ((hB.mem_upper_iff h1).1 h2))]
  refine Subset.antisymm ?_ (IsPreconnected.subset_connectedComponentIn
    (hFr ▸ isPreconnected_range hF.continuous) hw hsub)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (isOpen_middleFeet hC i Metric.isOpen_ball Subset.rfl)
    ⟨D.w m, mem_connectedComponentIn (hsub hw), hw⟩ fun y hy => ?_
  have h1 := connectedComponentIn_subset _ _ hy.2
  exact mem_middleFeet_of_unitBall hC (mem_unitBall_of_mem_closure hC hy.1)
    (fun h => h1 (.inl ((hB.mem_lower_iff (heq y hy.1)).2 h)))
    fun h => h1 (.inr ((hB.mem_upper_iff (heq y hy.1)).2 h))

/-- **The region of the basepoint is an open disc.** -/
theorem nonempty_homeomorph : Nonempty (baseRegion D m ≃ₜ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨F, hF, hFr, -⟩ := exists_isOpenEmbedding_middleFeet hB.isFlowCollar i
  rw [hB.baseRegion_eq hw, ← hFr]
  exact ⟨hF.isEmbedding.toHomeomorph.symm⟩

/-- **The crossings in the closure of the region** are the feet of the orbits on the rim. -/
theorem exists_rim_of_mem_closure {p : D.Surface} (hp : p ∈ closure (baseRegion D m))
    (hlu : p ∈ (⋃ i, range (D.lower i)) ∩ ⋃ i, range (D.upper i)) (t : ℝ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ C (p, t) = B.point i (v, 0) ∧ R.collar (p, t) = C (p, t) := by
  rw [hB.baseRegion_eq hw] at hp
  have h1 := (hB.eventually_eq i p hp).self_of_nhds
  obtain ⟨v, hv, h2⟩ := norm_eq_one_of_unitBall hB.isFlowCollar
    (mem_unitBall_of_mem_closure hB.isFlowCollar hp) ((hB.mem_lower_iff h1).1 hlu.1)
    ((hB.mem_upper_iff h1).1 hlu.2) t
  exact ⟨v, hv, h2, h1 t⟩

end ReadsBoxes

end RimField.FlowBoxes

end FurtherProofs.TautFoliation

end
