import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteGerm
import Canon.Lemmas.Links3.Proofs.Coxeter.DualArtinMaps
import Canon.Lemmas.Links3.Proofs.Garside.IntervalGerm
import Canon.Published3.Coxeter.DualGermGroup

/-!
# The dual germ of a Coxeter group

The proofs on dual Artin groups have their own germ of noncrossing partitions and their own
isomorphism from its group to the dual Artin group. These are the official ones.

## Main results

* `Published3.Links.DualGerm.toGerm_lengthGerm`: the germ.
* `Published3.Links.DualGerm.exists_germDualEquiv_eq`: the isomorphism.
-/

open GarsideBaxter GarsideBaxter.NonCrossing Published3.Germ

namespace Published3.Links.DualGerm

/-- **The germ of noncrossing partitions** of a finite Coxeter group is the official dual germ for
the product of the generators. -/
theorem toGerm_lengthGerm {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Finite M.Group] (l : List B) (hl : l.Nodup) (hmem : ∀ b, b ∈ l) :
    Germ.toGerm (lengthGerm M l hl hmem).toGerm.toPreGerm =
      Coxeter.dualGerm M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) :=
  IntervalGerm.toGerm_eq_intervalGerm _

private theorem lift_of {S H : Type*} [Group H] (G : Published3.Germ S) (f : S → H)
    (hf : ∀ a b c, G.mul a b = some c → f a * f b = f c) (a : S) :
    EnvelopingGroup.lift G f hf (EnvelopingGroup.of G a) = f a :=
  PresentedGroup.toGroup.of _

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

/-- **The isomorphism from the group of the germ to the dual Artin group** is the official one,
after the isomorphism of the two groups of the germ that sends generators to generators. -/
theorem exists_germDualEquiv_eq (I : LengthGerm W) (hlen : I.len = reflectionLength cs)
    (hdelta : I.delta = w) : ∃ e : I.toGerm.Group ≃* (Coxeter.dualGerm cs w).EnvelopingGroup,
      (∀ u, e (I.toGerm.gen u) = EnvelopingGroup.of _ ⟨u, (mem_belowSet_iff I hlen hdelta).1 u.2⟩) ∧
        germDualEquiv I hlen hdelta = e.trans (Coxeter.dualGermGroupEquiv cs w) := by
  refine ⟨(germDualEquiv I hlen hdelta).trans (Coxeter.dualGermGroupEquiv cs w).symm,
    fun u => ?_, ?_⟩
  · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq, germDualEquiv_gen]
    refine (DualArtinMaps.dualLift_eq cs w ⟨u, (mem_belowSet_iff I hlen hdelta).1 u.2⟩).trans ?_
    exact (lift_of _ _ Coxeter.simple_mul_simple _).symm
  · ext
    simp

end Published3.Links.DualGerm
