/-
The braided functor between pointed categories induced by a homomorphism of pairings.
-/
import Canon.Lemmas.TensorCat.PointedMapDeg
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The braided functor of a homomorphism of groups with bicharacters

The functor `TensorCat.Pointed.mapDeg b b' f` of an additive map `f : G →+ H` is linear and
monoidal, with comparisons of scalar `1`.  It is braided when `b' (f x) (f y) = b x y` for all `x`
and `y`.
-/

universe v u u'

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} {H : Type u'} {R : Type v} [AddCommGroup G] [AddCommGroup H] [CommRing R]
  (b : Bicharacter G R) (b' : Bicharacter H R) (f : G →+ H)

instance mapDeg_additive : (mapDeg b b' f).Additive where
  map_add := hom_ext rfl

instance mapDeg_linear : (mapDeg b b' f).Linear R where
  map_smul _ _ := hom_ext rfl

/-- The functor of an additive map is monoidal: its comparisons have scalar `1`. -/
@[instance_reducible]
def mapDegMonoidal : (mapDeg b b' f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfUnit 1 (map_zero f).symm
      μIso := fun x y => isoOfUnit 1 (map_add f x.deg y.deg).symm
      μIso_hom_natural_left := fun φ _ => hom_ext (by
        change scalar φ * ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * scalar φ
        simp)
      μIso_hom_natural_right := fun _ φ => hom_ext (by
        change scalar φ * ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * scalar φ
        simp)
      associativity := fun _ _ _ => hom_ext rfl
      left_unitality := fun _ => hom_ext (by
        change ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        simp)
      right_unitality := fun _ => hom_ext (by
        change ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        simp) }

/-- The functor of an additive map that respects the bicharacters is braided. -/
@[instance_reducible]
def mapDegBraided (h : ∀ x y, b'.toFun (f x) (f y) = b.toFun x y) : (mapDeg b b' f).Braided where
  toMonoidal := mapDegMonoidal b b' f
  braided x y := hom_ext (by
    change ((1 : Rˣ) : R) * (b.toFun x.deg y.deg : R) =
      (b'.toFun (f x.deg) (f y.deg) : R) * ((1 : Rˣ) : R)
    rw [h, mul_comm])

end Pointed

end TensorCat
