/-
The link of a tetrahedral point as an end at which trajectories are counted modulo two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Uniformized
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Parity
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Regular

/-!
# Trajectories over the link of a tetrahedral point

Over the link of a tetrahedral point the flat connections are non-degenerate, automorphisms of the
bundle join them, and the trajectories between them are regular.  Their numbers are even.

## Main results

* `FurtherProofs.Orbifold.TetrahedralEnd.isRegularModTwo`: trajectories can be counted.
* `FurtherProofs.Orbifold.TetrahedralEnd.isLink`: the numbers.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open StatementNotions.Berger (S3)

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

open OrbifoldSpace

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one action

variable {X : Type} [TopologicalSpace X] {p : S3 → X}
  (h : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ) p) [MeasurableSpace S3] [BorelSpace S3]
  [CompactSpace X] [T2Space X]

/-- The bundle over the slice. -/
private theorem exists_isEightfold_slice : ∃ m t v w, (slice h).bundle.IsEightfold m t v w :=
  exists_isEightfold h

/-- The singular points of the link are slight. -/
theorem isSlight_slice : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (slice h).Slice))ᶜ :=
  (slice h).frame.isSlight_compl_regular (by simp)

/-- **Flat connections are non-degenerate.** -/
theorem isRegular_slice : (slice h).term.IsRegular := by
  obtain ⟨m, t, v, w, h1⟩ := exists_isEightfold_slice h
  have := h1.simplyConnectedSpace
  exact SliceTerm.isRegular_zero_of_simplyConnected h.isUniformized
    fun A hA f hf h0 hfA => h1.eq_zero hA.1 hf h0 hfA

/-- **Trajectories over the link can be counted** modulo two. -/
theorem isRegularModTwo : (slice h).IsRegularModTwo := by
  obtain ⟨m, t, v, w, h1⟩ := exists_isEightfold_slice h
  have := h1.simplyConnectedSpace
  have : ConnectedSpace (slice h).Slice :=
    (isOpenQuotientMap_proj (𝓡 3) (slice h).Slice).surjective.connectedSpace continuous_proj
  have h2 : (0 : SliceTerm (slice h).bundle).IsSmoothTerm := SliceTerm.isSmoothTerm_ofField .zero
  refine ⟨this, h2, isRegular_slice h, fun x => isRegularTo h _ 1, ?_,
    SliceDatum.exists_isClock (isSlight_slice h) (isRegular_slice h)⟩
  exact (SliceDatum.exists_keeps_detectsAt (isSlight_slice h) (Γ := Empty) (u := fun g => g.elim)
    (c := fun g => g.elim) (fun g => g.elim) fun g => g.elim).imp fun _ h => ⟨h.1, fun S hS =>
      (h.2.1 S hS).1, fun b hb h0 => h.2.2 b hb h0 fun g => g.elim⟩

/-- **The numbers of trajectories over the link** vanish modulo two. -/
theorem isLink : (isRegularModTwo h).slice.IsLink := by
  obtain ⟨m, t, v, w, h1⟩ := exists_isEightfold_slice h
  refine ⟨fun A y => rfl, SliceDatum.isUniformGroup_of_isEightfold h1 rfl, ⟨?_⟩, fun s t => ?_⟩
  · rintro ⟨⟨A⟩⟩ ⟨⟨B⟩⟩
    have hA := SliceTerm.isCritical_zero_iff.1 A.2
    have hB := SliceTerm.isCritical_zero_iff.1 B.2
    obtain ⟨U, hU, b, hb, hbA⟩ := h1.exists_carry_eq hA.1 hA.2 hB.1 hB.2
    exact Quot.sound ⟨U, hU, b, hb, A, B, rfl, rfl, hbA⟩
  · refine (finsum_congr fun y => ?_).trans finsum_zero
    have h2 : (isRegularModTwo h).slice.differential s.out y = 0 :=
      SliceDatum.even_ncard_orbits h1 rfl (isRegularModTwo h) s.out.out y
    rw [h2, ite_self]

end FurtherProofs.Orbifold.TetrahedralEnd
