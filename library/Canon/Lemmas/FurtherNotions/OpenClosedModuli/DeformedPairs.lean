/-
Pairs of spaces without relative cohomology.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluedOrientations
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Positive
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Pairs of spaces without relative cohomology

If a space can be deformed into a subspace, the pair has no cohomology, so its determinant line has
a standard orientation.

## Main results

* `FurtherNotions.OpenClosedModuli.PairOrientation.exists_isOne_of_homotopy`
-/

open Set StatementNotions.OpenModuli

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {S : Type} [TopologicalSpace S] {A : Set S} {g : C(S, S)}

theorem isQuis_zeroApprox_of_homotopy (H : (ContinuousMap.id S).Homotopy g)
    (hA : ∀ t, ∀ x ∈ A, H (t, x) ∈ A) (hg : ∀ x, g x ∈ A) :
    (zeroApprox (relCoboundary A)).IsQuis := by
  refine isQuis_zeroApprox_iff.2 ⟨(injective_iff_map_eq_zero _).2 fun m hm =>
    Subtype.ext (funext fun x => ?_), fun c => ?_⟩
  · exact (eq_of_relCoboundary_eq_zero hm (H.evalAt x).symm).trans (m.2 _ (hg x))
  · refine ⟨⟨fun x => -c.1 _ _ (H.evalAt x), fun x hx => neg_eq_zero.2
      (c.2.eq_zero _ fun t => hA t x hx)⟩,
      Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)⟩
    have h := c.2.homotopic (Path.Homotopic.map_trans_evalAt H p)
    rw [c.2.trans, c.2.trans, c.2.eq_zero (p.map g.continuous) fun t => hg _, add_zero] at h
    exact (neg_sub_neg _ _).trans (sub_eq_of_eq_add h.symm)

/-- A pair that can be deformed into the subspace has a standard orientation. -/
theorem PairOrientation.exists_isOne_of_homotopy (H : (ContinuousMap.id S).Homotopy g)
    (hA : ∀ t, ∀ x ∈ A, H (t, x) ∈ A) (hg : ∀ x, g x ∈ A) : ∃ o : PairOrientation A, o.IsOne :=
  (Orientation.exists_isOne (isQuis_zeroApprox_of_homotopy H hA hg)).imp' _ fun _ =>
    Orientation.isOne_toPair.2

end FurtherNotions.OpenClosedModuli

end
