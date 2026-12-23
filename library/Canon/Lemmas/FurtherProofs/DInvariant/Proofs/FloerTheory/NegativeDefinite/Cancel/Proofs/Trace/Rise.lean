import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Framing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.FramingOrder

/-!
# The rise of the order

The rational framing of the tube twisted `n` times is `a - n`, and the orders of the first
homology of the two ends of its surgery have the ratio of its absolute value.  So for `n < a - 1`
the surgery has the greater order.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.exists_order_lt`: the rise.
-/

open scoped Manifold ContDiff

open Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open _root_.FloerTheory.NegativeDefinite.Trace

variable {N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) N.carrier 1}

/-- **Very negative twists raise the order.**  The surgery along a tube in a rational homology
sphere twisted few enough times is a rational homology sphere whose first homology is larger. -/
theorem exists_order_lt (hN : IsRationalHomologySphere (𝓡 3) N.carrier) (T : Knot.Tube K)
    (hT : T.PreservesOrientation N.orientation) :
    ∃ B : ℤ, ∀ n < B, ∀ N' : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery N.orientation (twist T n) (fun _ => 0) (fun _ => 1) N'.orientation →
      IsRationalHomologySphere (𝓡 3) N'.carrier ∧
        firstHomologyOrder N.carrier < firstHomologyOrder N'.carrier := by
  obtain ⟨a, ha⟩ := exists_twistFraming hN hT
  refine ⟨⌊a⌋ - 1, fun n hn N' hN' => ?_⟩
  have h1 : 1 < a - n := by
    have h : (n : ℚ) < (⌊a⌋ : ℚ) - 1 := by exact_mod_cast hn
    linarith [Int.floor_le a]
  have hQ : IsRationalHomologySphere (𝓡 3) N'.carrier :=
    isRationalHomologySphere_of_twist hN hT (ha n 1 one_pos) (zero_lt_one.trans h1).ne' hN'
  refine ⟨hQ, ?_⟩
  have hscale : (twist T n).scale 1 one_ne_zero = twist T n := by
    cases hτ : twist T n
    simp [Knot.Tube.scale]
  have hmul := abs_framing_mul_order hN hQ (T := (twist T n).scale 1 one_ne_zero)
    (by rwa [hscale]) (by rw [hscale]; exact preservesOrientation_twist hT n) (a := a - n)
    fun g hg y l m hl hm => apply_longitude_eq_of_twist (ha n 1 one_pos) one_ne_zero hg l m hl hm
  have hpos : (0 : ℚ) < firstHomologyOrder N.carrier :=
    Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨0⟩, hN.2.2.2.2.2⟩)
  rw [abs_of_pos (zero_lt_one.trans h1)] at hmul
  exact_mod_cast (lt_mul_of_one_lt_left hpos h1).trans_eq hmul

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
