/-
The value of a diagram and a change of scalars.
-/
import Canon.Lemmas.LinkPoly.DescentValue

/-!
# The HOMFLY-PT value under a ring map

The value of an oriented code is built from `a`, `z` and `δ` by sums and products, so a map of
commutative rings sends it to the value at the images of `a`, `z` and `δ`.  No relation between
the three and no planarity is needed.

## Main results

* `LinkPoly.Descent.map_descentValue`: the value computed with given times.
* `LinkPoly.Descent.homflyValue_map`: the value.
-/

namespace LinkPoly

namespace Descent

open Diagram

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring map commutes with the integer powers of a unit. -/
theorem map_unit_zpow (f : R →+* S) (a : Rˣ) (k : ℤ) :
    f ((a ^ k : Rˣ) : R) = ((Units.map (f : R →* S) a ^ k : Sˣ) : S) := by
  rw [← map_zpow]
  rfl

/-- A ring map sends the value computed with given times to the value computed with the images. -/
theorem map_descentValue (f : R →+* S) (a : Rˣ) (z δ : R) (Q : (Σ D : PD, D.Orientation) → R)
    (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) :
    f (descentValue a z δ Q X t) =
      descentValue (Units.map (f : R →* S) a) (f z) (f δ) (fun Y => f (Q Y)) X t := by
  induction hn : (badSet X t).card using Nat.strong_induction_on generalizing X t with
  | _ n ih =>
    rcases (badSet X t).eq_empty_or_nonempty with h | h
    · rw [descentValue_of_empty _ _ _ _ X t h, descentValue_of_empty _ _ _ _ X t h, map_pow]
    · have hc : IsBad X t ((badSet X t).min' h) := mem_badSet.1 (Finset.min'_mem _ h)
      rw [descentValue_of_nonempty _ _ _ _ X t h, descentValue_of_nonempty _ _ _ _ X t h, map_add,
        map_mul, map_mul, map_mul, map_mul, map_intCast, map_unit_zpow, map_unit_zpow,
        ih _ ((card_badSet_switched hc).trans_eq hn) (switched X ((badSet X t).min' h)) t rfl]

/-- A ring map sends the values at every level to the values at the images. -/
theorem map_homflyLevel (f : R →+* S) (a : Rˣ) (z δ : R) (n : ℕ) (X : Σ D : PD, D.Orientation) :
    f (homflyLevel a z δ n X) = homflyLevel (Units.map (f : R →* S) a) (f z) (f δ) n X := by
  induction n generalizing X with
  | zero => exact map_pow f δ _
  | succ n ih =>
    show f (descentValue a z δ (homflyLevel a z δ n) X (chosenMarking X)) = _
    rw [map_descentValue, funext ih]
    rfl

/-- **A ring map sends the value of a diagram to the value at the images of the parameters.** -/
theorem homflyValue_map (f : R →+* S) (a : Rˣ) (z δ : R) (X : Σ D : PD, D.Orientation) :
    f (homflyValue a z δ X) = homflyValue (Units.map (f : R →* S) a) (f z) (f δ) X :=
  map_homflyLevel f a z δ _ X

end Descent

end LinkPoly
