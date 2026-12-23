/-
The graded germ of a balanced interval in the proofs and the official germ.
-/
import Canon.Lemmas.GarsideBaxter.Garside.GermInterval
import Canon.Lemmas.Links3.Proofs.Garside.Germ
import Canon.Published3.Garside.BalancedInterval

/-!
# The germ of a balanced interval that need not be a lattice

The proofs on Garside germs have a graded germ on every balanced interval of a group with a length
in the natural numbers.  Its elements, its unit and its products are those of the official germ.

## Main results

* `Published3.Links.GradedIntervalGerm.toGerm_toPreGerm`
-/

open GarsideBaxter

namespace Published3.Links.GradedIntervalGerm

variable {W : Type*} [Group W]

/-- **The germ of a balanced interval** of the proofs is the official one. -/
theorem toGerm_toPreGerm (I : BalancedInterval W) :
    Links.Germ.toGerm I.toPreGerm =
      intervalGerm I.len I.delta I.len_one I.mul_le
        (show IsBalancedInterval _ _ from I.balanced) := by
  refine (Published3.Germ.mk.injEq ..).mpr ⟨rfl, funext₂ fun x y => Option.ext fun z =>
    Links.Germ.toGerm_mul_eq_some_iff.trans (.trans ?_ Option.dite_none_right_eq_some.symm)⟩
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨by rw [h]; exact h'.symm, h ▸ z.2⟩, congrArg some (Subtype.ext h)⟩
  · rintro ⟨h, hz⟩
    have hz := congrArg Subtype.val (Option.some.inj hz)
    exact ⟨hz, by rw [← hz]; exact h.1.symm⟩

end Published3.Links.GradedIntervalGerm
