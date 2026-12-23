/-
The full twist of a row of strands and its inverse are one and minus one full twists.
-/
import Canon.Export.CGP.TwistPower
import Canon.Lemmas.CGP.Sweep.Realize

/-!
# Full twists of a row of strands

`Export.twistPower` draws a row of parallel strands with any integer number of full
twists.  `RibbonDiagramB.Row.tw` is the isotopy class of one positive or one negative full twist.

## Main results

* `Published2.Links.RibbonGraph.tw_eq_mk_twistPower`: it is the class for the numbers `1` and `-1`.
* `Published2.Links.RibbonGraph.mk_twistPower`: the class for any other number is a power of it.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.RibbonGraph

open RibbonDiagramB (IsotopicB Row)
open Export (twistPower)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The full twist of a row is the isotopy class of the strands of this row with one full twist, and
the inverse full twist is their class with minus one full twist, for every row. -/
theorem tw_eq_mk_twistPower (o : Bool) (X : Row C) :
    Row.tw o X = Row.mk (twistPower X (if o then -1 else 1)) := by
  cases o
  · exact (Row.sound (IsotopicB.id_comp _)).symm
  · exact (Row.sound (IsotopicB.id_comp _)).symm

/-- The class of the strands of a row with `n` full twists is the `n`-th power of the full twist of
the row, for every integer `n`. -/
theorem mk_twistPower {X : Row C} {a : Aut X} (ha : a.hom = Row.tw false X) (n : ℤ) :
    Row.mk (twistPower X n) = (a ^ n).hom := by
  have hi : a⁻¹.hom = Row.mk (RibbonDiagramB.twistInv X) :=
    congrArg Iso.inv (Iso.ext ha : a = Row.twist.app X)
  have key (S : RibbonDiagramB C X X) (c : Aut X) (hS : Row.mk S = c.hom) (k : ℕ) :
      Row.mk ((fun T => T.comp S)^[k] (RibbonDiagramB.id X)) = (c ^ k).hom := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Row.mk_comp, ih, hS, pow_succ']
      rfl
  unfold twistPower
  split_ifs with hn
  · rw [key _ a ha.symm, ← zpow_natCast, Int.natAbs_of_nonneg hn]
  · rw [key _ a⁻¹ hi.symm, ← zpow_natCast, Int.ofNat_natAbs_of_nonpos (not_le.1 hn).le, inv_zpow',
      neg_neg]

end Published2.Links.RibbonGraph
