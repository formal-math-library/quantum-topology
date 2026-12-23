/-
The germ of a balanced lattice interval.
-/
import Canon.Lemmas.GarsideBaxter.Garside.GermInterval
import Canon.Lemmas.Links3.Proofs.Garside.Germ
import Canon.Published3.Garside.BalancedInterval

/-!
# The germ of a balanced interval

The proofs about dual braid groups use balanced lattice intervals of a group whose length has values
in the natural numbers, and a graded germ on each.  These are balanced lattices, and the germs are
those of the intervals.

## Main results

* `Published3.Links.IntervalGerm.isBalancedLattice`: the intervals are balanced lattices.
* `Published3.Links.IntervalGerm.toGerm_eq_intervalGerm`: the germs agree.
-/

open GarsideBaxter GarsideBaxter.BalancedInterval

namespace Published3.Links.IntervalGerm

variable {W : Type*} [Group W]

/-- In the germ of an interval, left divisibility is the prefix order. -/
theorem pre_iff_prefixLE (I : BalancedInterval W) {a b : I.belowSet} :
    I.toPreGerm.Pre a b ↔ PrefixLE I.len (a : W) b := by
  refine ⟨fun ⟨c, hc, hl⟩ => ?_, fun h => ⟨⟨(a : W)⁻¹ * b, ?_⟩, mul_inv_cancel_left _ _, h⟩⟩
  · rwa [PrefixLE, ← hc, inv_mul_cancel_left, hc]
  · exact mem_belowSet_of_right (a := (a : W)) (by simp) (by rwa [mul_inv_cancel_left])

/-- **The intervals of the proofs are balanced lattices.** -/
theorem isBalancedLattice (I : LengthGerm W) : IsBalancedLattice I.len I.delta where
  isBalancedInterval := I.balanced
  exists_meet hx hy := by
    obtain ⟨d, h₁, h₂, h⟩ := I.exists_meet _ _ hx hy
    exact ⟨d, h₁, h₂, h⟩
  exists_join {x y} hx hy := by
    obtain ⟨m, h₁, h₂, h⟩ := I.toGerm.exists_join ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨m, m.2, (pre_iff_prefixLE _).1 h₁, (pre_iff_prefixLE _).1 h₂, fun c hc h₃ h₄ =>
      (pre_iff_prefixLE _).1 (h ⟨c, hc⟩ ((pre_iff_prefixLE _).2 h₃) ((pre_iff_prefixLE _).2 h₄))⟩

/-- **The germ of a balanced lattice interval** has the same elements and the same products as the
official germ of the interval. -/
theorem toGerm_eq_intervalGerm (I : LengthGerm W) : Germ.toGerm I.toGerm.toPreGerm =
    intervalGerm I.len I.delta I.len_one I.mul_le (isBalancedLattice I).isBalancedInterval := by
  refine (Published3.Germ.mk.injEq ..).mpr ⟨rfl, funext₂ fun x y => Option.ext fun z => ?_⟩
  refine Germ.partialMul_eq_some_iff.trans (.trans ?_ Option.dite_none_right_eq_some.symm)
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨⟨(h ▸ hl).symm, h ▸ z.2⟩, congrArg some (Subtype.ext h)⟩
  · rintro ⟨h, hz⟩
    have hz' : (x : W) * y = z := congrArg Subtype.val (Option.some.inj hz)
    exact ⟨hz', hz' ▸ h.1.symm⟩

end Published3.Links.IntervalGerm
