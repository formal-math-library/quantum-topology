/-
A straight strand added to a pure braid.
-/
import Canon.Braid.PureForget
import Canon.Bridge.Proofs.Export.FiniteType.StrandLoops
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Bands

/-!
# Adding a strand to a pure braid

`Canon.pureInclusion n` adds a straight last strand to a pure braid on `n` strands.  The isomorphism
of the two presentations of the braid group that keeps the Artin generators carries pure braids to
pure braids, and through it `Canon.pureInclusion` is the official `Braid.PureBraidGroup.inclSucc`.

## Main results

* `Published3.Links.exists_pureBraidGroup_equiv_pureInclusion`: the two inclusions agree.
-/

namespace Published3.Links

/-- The pure braid groups of the two presentations are isomorphic, by isomorphisms `e n` that come
from the isomorphism of the braid groups keeping the Artin generators, and adding a straight last
strand in one presentation is adding it in the other. -/
theorem exists_pureBraidGroup_equiv_pureInclusion :
    ∃ e : ∀ n, ↥(Braid.PureBraidGroup n) ≃* ↥(Canon.BraidGroup.pureBraidGroup n),
      (∀ n (x : ↥(Braid.PureBraidGroup n)),
        (e n x : Canon.BraidGroup n) = Bridge.Braid.groupEquiv n x) ∧
      ∀ n (x : ↥(Braid.PureBraidGroup n)),
        e (n + 1) (Braid.PureBraidGroup.inclSucc n x) = Canon.pureInclusion n (e n x) := by
  refine ⟨fun n => ((Bridge.Braid.groupEquiv n).subgroupMap (Braid.PureBraidGroup n)).trans
    (MulEquiv.subgroupCongr (Braid.map_groupEquiv_pureBraidGroup n)), fun _ _ => rfl,
    fun n x => Subtype.ext ?_⟩
  rw [Canon.coe_pureInclusion]
  exact Export.groupEquiv_inclSucc (x : Braid.BraidGroup n)

end Published3.Links
