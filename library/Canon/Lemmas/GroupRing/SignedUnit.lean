/-
Elements of an integral group ring that become a signed group element in the ring of fractions.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Signed group elements in the ring of fractions of a group ring

The augmentation `ℤ[G] → ℤ` sends every element of `G` to `1`.  An element of `ℤ[G]` whose image
in the ring of fractions `Q(ℤ[G])` is `± g`, for a sign and an element `g` of `G`, is `± g`
already in `ℤ[G]`, so that its augmentation is that sign.  This separates `± G` from the elements
of augmentation other than `± 1`, such as `g - 1` and its powers.
-/

/-- If the image in the ring of fractions of the element `x` of the integral group ring `ℤ[G]`
is `ε g`, for a sign `ε` and an element `g` of `G`, then the augmentation of `x` is `ε`. -/
theorem MonoidAlgebra.lift_one_eq_of_algebraMap_eq_intCast_mul_of {G : Type*} [CommMonoid G]
    (x : MonoidAlgebra ℤ G) (ε : ℤˣ) (g : G)
    (h : algebraMap (MonoidAlgebra ℤ G) (FractionRing (MonoidAlgebra ℤ G)) x =
      ((ε : ℤ) : FractionRing (MonoidAlgebra ℤ G)) *
        algebraMap (MonoidAlgebra ℤ G) (FractionRing (MonoidAlgebra ℤ G))
          (MonoidAlgebra.of ℤ G g)) :
    MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) x = ε := by
  have h1 : x = ((ε : ℤ) : MonoidAlgebra ℤ G) * MonoidAlgebra.of ℤ G g := by
    apply IsFractionRing.injective (MonoidAlgebra ℤ G) (FractionRing (MonoidAlgebra ℤ G))
    rw [h, map_mul, map_intCast]
  rw [h1, map_mul, map_intCast, MonoidAlgebra.lift_of, MonoidHom.one_apply, mul_one]
  rfl

/-- An element of `G` is not `-1` in the ring of fractions of the integral group ring `ℤ[G]`:
its augmentation is `1`, that of `-1` is `-1`. -/
theorem MonoidAlgebra.algebraMap_of_ne_neg_one {G : Type*} [CommMonoid G] (g : G) :
    algebraMap (MonoidAlgebra ℤ G) (FractionRing (MonoidAlgebra ℤ G)) (MonoidAlgebra.of ℤ G g) ≠
      -1 := by
  intro h
  have h1 := MonoidAlgebra.lift_one_eq_of_algebraMap_eq_intCast_mul_of
    (MonoidAlgebra.of ℤ G g) (-1) 1
    (by rw [h, map_one, map_one, mul_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one])
  rw [MonoidAlgebra.lift_of, MonoidHom.one_apply, Units.val_neg, Units.val_one] at h1
  exact absurd h1 (by decide)
