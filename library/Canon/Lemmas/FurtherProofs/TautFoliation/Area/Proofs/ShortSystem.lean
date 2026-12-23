/-
The orbits on the rims of the boxes of a flow as a system of orbits.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OrbitIntegral
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.ToRims

/-!
# The short orbits

From every saddle of index one a changed flow has two short orbits, which run on the rim of a box
to the next saddles of index two.  Those in one direction are a system of orbits.

## Main results

* `FurtherProofs.TautFoliation.RimField.FlowBoxes.exists_isOrbitSystem`
-/

noncomputable section

open Set Filter Function Topology
open Canon (ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Every zero where the turning function falls is the next one to a zero where it grows. -/
theorem exists_nextZero_eq {c : ℂ → ℝ} (hc : IsTurning c) (b : Bool) {w' : ℂ}
    (hw' : w' ∈ rimZeros c (-1)) : ∃ w, nextZero hc b w = w' := by
  obtain ⟨u, w, hu, hb⟩ := exists_isRimOrbit_of_source hc.neg (w := w') (by
    rwa [rimZeros_neg]) (k := side b) (neg_ne_zero.1 (side_ne_zero b))
  have hv := hu.reverse
  simp only [neg_neg] at hv
  refine ⟨⟨w, hv.source_mem⟩, ?_⟩
  have hs := isRimOrbit_shortOrbit hc b ⟨w, hv.source_mem⟩
  obtain ⟨s, h⟩ := hs.exists_add hc hv (by
    have h1 := side_mul_neg hc b ⟨w, hv.source_mem⟩
    rw [neg_zero]
    cases b <;> simp only [side, cond_true, cond_false] at h1 hb <;> nlinarith)
  exact tendsto_nhds_unique ((hs.tendsto_atTop.comp
    (tendsto_atTop_add_const_right atTop s tendsto_id)).congr fun t => (h t).symm) hv.tendsto_atTop

namespace FlowBoxes

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}

/-- **The short orbits in one direction** are a system of orbits. -/
theorem exists_isOrbitSystem (h : B.Settles) (h' : B.reverse.Settles) (b : Bool) :
    ∃ σ u : M.carrier → M.carrier, IsOrbitSystem (toLinearZeroFlow h h') σ u ∧
      ∀ w : RimSaddle B.turning,
        u (B.point w.1 (w.2, 0)) = B.point w.1 (shortOrbit (B.isTurning w.1) b w.2 0, 0) := by
  set f : RimSaddle B.turning → M.carrier := fun w => B.point w.1 (w.2, 0)
  have hf : Injective f := fun w w' hw => (saddleEquiv h h').injective (Subtype.ext hw)
  have hmem : ∀ q ∈ (toLinearZeroFlow h h').zeros 1, ∃ w, f w = q := fun q hq => by
    obtain ⟨w, hw⟩ := (saddleEquiv h h').surjective ⟨q, hq⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  refine ⟨extend f (fun w => (nextSaddle h h' b w).1) id,
    extend f (fun w => B.point w.1 (shortOrbit (B.isTurning w.1) b w.2 0, 0)) id,
    ⟨⟨fun q hq => ?_, fun q hq q' hq' he => ?_, fun q hq => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩,
    fun w => hf.extend_apply _ _ w⟩
  · obtain ⟨w, rfl⟩ := hmem q hq
    rw [hf.extend_apply]
    exact (nextSaddle h h' b w).2
  · obtain ⟨w, rfl⟩ := hmem q hq
    obtain ⟨w', rfl⟩ := hmem q' hq'
    rw [hf.extend_apply, hf.extend_apply] at he
    rw [nextSaddle_injective h h' b (Subtype.ext he)]
  · obtain ⟨i, w', hw', rfl⟩ := mem_iUnion.1 ((B.finite_zerosOf 2).mem_toFinset.1 hq)
    obtain ⟨w, hw⟩ := exists_nextZero_eq (B.isTurning i) b hw'
    refine ⟨f ⟨i, w⟩, (saddleEquiv h h' ⟨i, w⟩).2, ?_⟩
    rw [hf.extend_apply]
    exact congrArg (fun v => B.point i (v, 0)) hw
  · obtain ⟨w, rfl⟩ := hmem q hq
    rw [hf.extend_apply]
    exact (tendsto_rim (toLinearZeroFlow h h').isFlow w.1 (isRimOrbit_shortOrbit _ b w.2)).1
  · obtain ⟨w, rfl⟩ := hmem q hq
    rw [hf.extend_apply, hf.extend_apply]
    exact (tendsto_rim (toLinearZeroFlow h h').isFlow w.1 (isRimOrbit_shortOrbit _ b w.2)).2

end FlowBoxes

end FurtherProofs.TautFoliation.RimField

end
