/-
The cylinder over a slice with its product metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Bend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Reindexed

/-!
# Product metrics on cylinders

Each cylinder is isomorphic to the product of the line with the slice.  This has a product metric,
for which the ends begin at the times `-1` and `1`.

## Main definitions

* `FurtherProofs.InstantonKnot.FloerSlice.line N`: the product as a bordism.
* `FurtherProofs.InstantonKnot.FloerSlice.lineModel N W`: the product metric.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsCylinder.exists_isIsomorphism`: cylinders are isomorphic
  to the product.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace FloerSlice

variable (N : FloerSlice)

/-- The product of the line with the slice `N`.  The ends begin at the times `-1` and `1`. -/
def line : Bordism (fun _ : Unit => N) fun _ : Unit => N :=
  LineData.toBordism
    { time := .shift 1 zero_le_one
      side := (SliceIso.straight N).side
      incoming := (SliceIso.straight N).incoming
      outgoing := (SliceIso.straight N).outgoing
      hasSign_incoming := (SliceIso.straight N).hasSign_incoming
      hasSign_outgoing := (SliceIso.straight N).hasSign_outgoing
      turn := (SliceIso.straight N).turn
      turn_mul := (SliceIso.straight N).turn_mul
      measurable_turn := (SliceIso.straight N).measurable_turn
      turn_incoming := fun _ _ _ _ _ => rfl
      turn_outgoing := fun _ _ _ _ _ => rfl }

theorem agreesAlong_line : N.bundle.cylinder.AgreesAlong N.line.bundle.toMetricBundle
    (.refl (ℝ × N.Space)) := by
  rw [← OpenPartialHomeomorph.refl_prod_refl]
  exact (SliceIso.hasSign_refl N).agreesAlong (hmul := (SliceIso.straight N).turn_mul)
    (hR := (SliceIso.straight N).measurable_turn) contDiff_id.contDiffOn contDiff_id.contDiffOn
    (fun t _ => by
      show 0 < 1 * deriv id t
      simp) fun _ _ _ _ => rfl

/-- The product metric, with the ends `W` of the cylinder. -/
def lineModel (W : N.datum.bundle.cylinder.Ends
      (Bordism.slice (fun _ : Unit => N) fun _ : Unit => N) (Bordism.endSign Unit Unit))
    (hW : W.IsReindexed N.datum.cylinder
      ((Equiv.ofUnique Unit (Fin 1)).sumCongr (Equiv.ofUnique Unit (Fin 1)))) : N.line.Model where
  frame := N.frame.cylinder
  bundle := N.bundle.cylinder
  agreesAlong := N.agreesAlong_line.symm
  ends := W
  exists_incoming _ := ⟨0, fun p _ => by
    rw [eq_of_heq (hW.endAt_heq (.inl ()))]
    refine Prod.ext ?_ rfl
    show p.1 + -1 = -(1 + -p.1)
    ring⟩
  exists_outgoing _ := ⟨0, fun p _ => by
    rw [eq_of_heq (hW.endAt_heq (.inr ()))]
    exact Prod.ext (add_comm p.1 1) rfl⟩

end FloerSlice

/-- **Cylinders are isomorphic** to the product of the line with the slice. -/
theorem Bordism.IsCylinder.exists_isIsomorphism {N : FloerSlice}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (h : X.IsCylinder) :
    ∃ j, N.line.IsIsomorphism X j fun _ => .refl ℝ ℍ[ℝ] := by
  obtain ⟨j, hs, ht, hj, hi, ho⟩ := h
  obtain ⟨τ, hτs, hτt, hm, hτ, hτ', h1, h2⟩ := exists_timeChange
  have h3 := N.agreesAlong_line.symm.trans
    (((MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle).prod hτ.contDiffOn hτ'.contDiffOn
      fun t ht => deriv_pos_of_strictMonoOn (hm.strictMonoOn _) hτ.contDiffOn hτ'.contDiffOn
        ht).trans hj)
  refine ⟨_, eq_univ_of_forall fun x => ?_, eq_univ_of_forall fun x => ?_, h3.isPositive,
    fun _ _ _ => rfl, h3.isCovered, fun ⟨⟩ => ⟨1, fun p hp => ⟨?_, rfl⟩⟩,
      fun ⟨⟩ => ⟨1, fun p hp => ⟨?_, rfl⟩⟩⟩
  · exact ⟨trivial, ⟨hτs ▸ trivial, trivial⟩, hs ▸ trivial⟩
  · exact ⟨⟨ht ▸ trivial, hτt ▸ trivial, trivial⟩, trivial⟩
  · have h4 : τ (-(1 + -p.1)) = p.1 := by
      rw [h1 _ (by linarith)]
      ring
    exact (congrArg (fun t => j (t, p.2)) h4).trans (hi p (by linarith)).symm
  · have h4 : τ (1 + p.1) = p.1 := by
      rw [h2 _ (by linarith)]
      ring
    exact (congrArg (fun t => j (t, p.2)) h4).trans (ho p (by linarith)).symm

end FurtherProofs.InstantonKnot
