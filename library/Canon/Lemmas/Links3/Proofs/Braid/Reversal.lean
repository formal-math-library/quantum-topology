import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.Braid.Word.Reversal
import Canon.Published3.Braid.Reversal

/-!
# Braids read backwards in both presentations

`Canon.BraidGroup.reversal` and `Published3.braidReversal` read the words of braids backwards. The
isomorphism of the two presentations of the braid group carries one to the other.

## Main results

* `Published3.Links.BraidReversal.reversal_groupEquiv`
-/

open MulOpposite

namespace Published3.Links.BraidReversal

/-- **Braids read backwards.** Corresponding braids of the two presentations are still corresponding
when they are read backwards. -/
theorem reversal_groupEquiv {n : ℕ} (β : Braid.BraidGroup n) :
    Canon.BraidGroup.reversal n (Bridge.Braid.groupEquiv n β) =
      op (Bridge.Braid.groupEquiv n (unop (braidReversal n β))) := by
  have h : (Canon.BraidGroup.reversal n).comp (Bridge.Braid.groupEquiv n).toMonoidHom =
      (MonoidHom.op (Bridge.Braid.groupEquiv n).toMonoidHom).comp
        (braidReversal n).toMonoidHom :=
    Braid.BraidGroup.hom_ext fun i => by
      simp [Canon.BraidGroup.reversal, braidReversal, reversalHom]
  exact DFunLike.congr_fun h β

end Published3.Links.BraidReversal
