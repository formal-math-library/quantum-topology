import Canon.Lemmas.FurtherTheory.CrossedRibbon.Examples
import Mathlib.Data.Fintype.Perm

/-!
# Lines with a degree and a charge

One-dimensional spaces are labelled here by an element of a group `G`, their degree, and by an
integer, their charge.  The group acts by conjugation on the degrees, and the crossings see the
charges.  So the action is not trivial, and the braiding is not symmetric.

* `FurtherTheory.CrossedRibbon.chargedLines`: the crossed category of these lines.
* `FurtherTheory.CrossedRibbon.chargeSign`: the pivotal structure with the dimension `(-1) ^ n` for a
  line of charge `n`.
* `FurtherTheory.CrossedRibbon.isGRibbon_chargedLines`: they form a ribbon crossed category.
* `FurtherTheory.CrossedRibbon.lines`: an example, with degrees in the group of the permutations of
  three letters.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w'

noncomputable section

namespace FurtherTheory.CrossedRibbon

variable (k : Type w) [Field k] (G : Type w') [Group G]

/-- An element of `G` conjugates the degree of a line and keeps its charge. -/
def conjCharged : G →* MulAut (G × Multiplicative ℤ) where
  toFun g := (MulAut.conj g).prodCongr (MulEquiv.refl _)
  map_one' := MulEquiv.ext fun a => Prod.ext (congrArg (· a.1) (map_one MulAut.conj)) rfl
  map_mul' g h := MulEquiv.ext fun a => Prod.ext (congrArg (· a.1) (map_mul MulAut.conj g h)) rfl

/-- **The crossed category of the lines with a degree and a charge.**  Lines of the charges `m` and
`n` cross with the scalar `q ^ (m * n)`. -/
def chargedLines (q : kˣ) : BraidedGCrossed k G (PointedSkel k (G × Multiplicative ℤ)) :=
  PointedSkel.crossed (MonoidHom.fst G (Multiplicative ℤ)) (conjCharged G)
    (fun a b => q ^ (a.2.toAdd * b.2.toAdd)) (fun _ _ => rfl)
    (fun a b => Prod.ext (inv_mul_cancel_right (a.1 * b.1) a.1) (mul_comm b.2 a.2))
    (fun a b b' => (congrArg (q ^ ·) (mul_add a.2.toAdd b.2.toAdd b'.2.toAdd)).trans
      (zpow_add q _ _))
    (fun a a' b => (congrArg (q ^ ·) (add_mul a.2.toAdd a'.2.toAdd b.2.toAdd)).trans
      (zpow_add q _ _))
    (fun _ _ _ => rfl)

/-- The sign `(-1) ^ n` of a line of charge `n`. -/
def chargeSign : G × Multiplicative ℤ →* kˣ :=
  (zpowersHom kˣ (-1)).comp (MonoidHom.snd G (Multiplicative ℤ))

/-- The pivotal structure for which a line of charge `n` has the dimension `(-1) ^ n`. -/
@[reducible] def chargePivotal : PivotalCategoryB (PointedSkel k (G × Multiplicative ℤ)) :=
  PointedSkel.charPivotal (chargeSign k G)

/-- **The lines with a degree and a charge are a ribbon crossed category.** -/
theorem isGRibbon_chargedLines (q : kˣ) :
    @BraidedGCrossed.IsGRibbon _ _ _ _ _ _ _ _ _ _ (chargePivotal k G) (chargedLines k G q) :=
  (isGRibbon_pointed_iff _ _ _ _ _ _ _ _ (chargeSign k G)).2
    ⟨fun _ _ => rfl, fun a => by simp [chargeSign, ← mul_zpow]⟩

/-- The rational lines with a permutation of three letters as their degree and with a charge.  Lines
of charge `1` cross with the scalar `2`. -/
abbrev lines : BraidedGCrossed ℚ (Equiv.Perm (Fin 3))
    (PointedSkel ℚ (Equiv.Perm (Fin 3) × Multiplicative ℤ)) :=
  chargedLines ℚ (Equiv.Perm (Fin 3)) (Units.mk0 2 two_ne_zero)

end FurtherTheory.CrossedRibbon

end
