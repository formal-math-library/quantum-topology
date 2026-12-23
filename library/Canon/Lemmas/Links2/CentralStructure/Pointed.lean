/-
Functors between the pointed categories of bicharacters.
-/
import Canon.Lemmas.TensorCat.Pointed

/-!
# Functors between pointed categories

A homomorphism of abelian groups gives a monoidal functor between the pointed categories of any two
bicharacters on them.

## Main definitions

* `TensorCat.Pointed.mapFunctor f`: the functor that sends the object `x` to `f x`.
-/

namespace TensorCat.Pointed

open CategoryTheory MonoidalCategory

universe v u₁ u₂

variable {A : Type u₁} {G : Type u₂} {R : Type v} [AddCommGroup A] [AddCommGroup G] [CommRing R]
  {a : Bicharacter A R} {b : Bicharacter G R} (f : A →+ G)

variable (a b) in
/-- The functor that sends the object `x` to `f x` and keeps the scalars. -/
def mapFunctor : Pointed a ⥤ Pointed b where
  obj x := ⟨f x.deg⟩
  map φ := ⟨scalar φ, fun h => scalar_eq_zero φ fun h' => h (congrArg f h')⟩

@[simp] theorem deg_mapFunctor_obj (x : Pointed a) : ((mapFunctor a b f).obj x).deg = f x.deg := rfl

@[simp] theorem scalar_mapFunctor_map {x y : Pointed a} (φ : x ⟶ y) :
    scalar ((mapFunctor a b f).map φ) = scalar φ := rfl

/-- The functor is monoidal. -/
def mapFunctorCore : (mapFunctor a b f).CoreMonoidal where
  εIso := isoOfUnit 1 (map_zero f).symm
  μIso x y := isoOfUnit 1 (map_add f x.deg y.deg).symm
  μIso_hom_natural_left φ _ := hom_ext (mul_comm (scalar φ) 1)
  μIso_hom_natural_right _ φ := hom_ext (mul_comm (scalar φ) 1)
  associativity _ _ _ := hom_ext rfl
  left_unitality _ := hom_ext (show (1 : R) = 1 * (1 * 1) by simp)
  right_unitality _ := hom_ext (show (1 : R) = 1 * (1 * 1) by simp)

instance : (mapFunctor a b f).Monoidal := (mapFunctorCore f).toMonoidal

@[simp] theorem scalar_μ (x y : Pointed a) :
    scalar (Functor.LaxMonoidal.μ (mapFunctor a b f) x y) = 1 := rfl

end TensorCat.Pointed
