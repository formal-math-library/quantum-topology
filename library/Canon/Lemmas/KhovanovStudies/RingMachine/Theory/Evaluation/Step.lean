/-
The lasagna machine over a commutative ring: step (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Step
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.PathMap

/-!
# Over a commutative ring: step

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Step`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory.castDeg`: two homological degrees that are equal give the same space.
* `CappedSystem.slab`: the map of a slab.
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- Two homological degrees that are equal give the same space. -/
def SpaceTheory.castDeg {k : Type} [CommRing k] (A : SpaceTheory k) {L : SpaceLink} {n m : ℤ}
    (e : n = m) : A.space L n →ₗ[k] A.space L m := e ▸ LinearMap.id

@[simp]
theorem SpaceTheory.castDeg_rfl {k : Type} [CommRing k] (A : SpaceTheory k) {L : SpaceLink} {n : ℤ}
    (x : A.space L n) : A.castDeg rfl x = x := rfl

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι)

variable {k : Type} [CommRing k] (A : SpaceTheory k)

/-- The map of a slab. -/
def slab {J : Finset ι} {p : P} {a b : ℝ} (hab : a ≤ b) (ha : X.IsLevel J (p, a))
    (hb : X.IsLevel J (p, b)) (n : ℤ) : A.space (X.link ha) n →ₗ[k] A.space (X.link hb) n :=
  A.pathMap (X.isTransversal_slabPath hab ha hb)
    (by rw [slabPath_zero]; exact X.isLevelLink_link ha)
    (by rw [slabPath_one]; exact X.isLevelLink_link hb) n

end CappedSystem

end KhovanovStudies.RingMachine

end
