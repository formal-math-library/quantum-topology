/-
Trajectories change the degree of a critical class.
-/
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures

/-!
# Degrees of the critical classes

The signed number of trajectories between two critical classes can be different from zero only if
their degrees are different.

## Main result

* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.parity_of_count_ne_zero`
-/

open scoped Manifold ContDiff
open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The framings of the ends of a trajectory differ by one equation. -/
theorem SliceDatum.natCast_framing {D : SliceDatum} (d : D.OrientationData) {a b : D.CriticalClass}
    (h : integralRigid d a b ≠ 0) :
    (((d.framing a).n + (d.framing a).m : ℕ) : ZMod 2) =
      ((d.framing b).n + (d.framing b).m : ℕ) + 1 := by
  have h1 : ∃ P σ, d.IsSignOf
      (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧ β.m = 0) a b P σ := by
    by_contra! h1
    refine h ?_
    rw [integralRigid_eq_signedCount, signedCount]
    split_ifs with hf
    · exact finsum_mem_eq_zero_of_forall_eq_zero fun P _ => dif_neg fun hP =>
        h1 P _ hP.choose_spec.1
    · rfl
  obtain ⟨P, σ, γ, -, g, -, -, -, β, ⟨⟨-, hn, -⟩, hm⟩, -, τ, -, hτ,
    ⟨c, ⟨k, l, ψ, Q, M, rfl, -⟩, T, hT⟩, -⟩ := h1
  have h2 : β.n + (d.framing a).n + (k * 2 + (d.framing b).m) =
      l * 2 + (d.framing b).n + (β.m + (d.framing a).m) := (hT T le_rfl).index_eq hτ.ne_zero
  refine (ZMod.natCast_eq_natCast_iff' _ _ 2).2 ?_ |>.trans (Nat.cast_add_one _)
  omega

/-- **Trajectories change the degree.** -/
theorem FramedSlice.FloerData.parity_of_count_ne_zero {Y : FramedSlice} {N : Y.FloerData}
    {s t : N.CriticalClass} (h : N.count s t ≠ 0) : N.parity s = N.parity t + 1 :=
  SliceDatum.natCast_framing N.orientation h

end FurtherProofs.MonopoleKnot
