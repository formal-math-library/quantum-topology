import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetStrands
import Canon.Lemmas.Braid.Combing.Generation
import Canon.Lemmas.Links3.Proofs.Braid.LastLoop
import Canon.Lemmas.Links3.Proofs.Braid.TracedEquivalence

/-!
# Standard bands of the pure braid group

The proofs about the deletion of strands use standard bands `Canon.BraidGroup.standardBand l k` for
positions `k < l`. Under the isomorphism of the two presentations of the braid group they are the
official generators `Braid.PureBraidGroup.A k l` of the pure braid group.

## Main results

* `Published3.Links.StandardBand.groupEquiv_A_eq_standardBand`
-/

namespace Published3.Links.StandardBand

/-- **Standard bands.** For positions `k < l` the full twist `A k l` of the strands `k` and `l` is
the standard band of these positions. -/
theorem groupEquiv_A_eq_standardBand : ∀ {n : ℕ} (l : Fin n) (k : Fin (l : ℕ)),
    Bridge.Braid.groupEquiv n (Braid.PureBraidGroup.A ⟨k, k.isLt.trans l.isLt⟩ l) =
      Canon.BraidGroup.standardBand l k
  | 0, l, _ => l.elim0
  | n + 1, l, k => by
    induction l using Fin.lastCases with
    | last =>
      rw [Canon.BraidGroup.coe_standardBand]
      exact (groupEquiv_A_eq_lastLoop n k).trans (Canon.BraidGroup.inclusion_le_rfl _).symm
    | cast l =>
      have h := congrArg Subtype.val (Canon.BraidGroup.pureInclusion_standardBand l k)
      rw [Canon.coe_pureInclusion, ← groupEquiv_A_eq_standardBand l k] at h
      refine Eq.trans ?_ h
      rw [← Canon.TracedBraid.widen, ← TracedEquivalence.groupEquiv_inclSucc,
        Braid.Combing.inclSucc_A]
      rfl

end Published3.Links.StandardBand
