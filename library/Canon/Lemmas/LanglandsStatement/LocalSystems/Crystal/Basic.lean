import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Algebra.Tower

/-!
# Crystals of algebras on nilpotently close points

For algebras `B → R` over `k` a crystal structure carries a point of `R` above a point of `B` to
one above every nilpotently close point, functorially in the ring of values and transitively. This
is descent data for `Spec R` along the map from `Spec B` to its de Rham space. The first order
part of it only knows pairs of points whose difference has square zero.

## Main definitions

* `DeRhamCrystal.IsNilClose`, `DeRhamCrystal.IsFirstOrderClose`: the two relations on points.
* `DeRhamCrystal.Crystal`, `DeRhamCrystal.FirstOrder`: the structures.
-/

universe u

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B]
  {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']

/-- Two points that differ by nilpotents. -/
def IsNilClose (f g : B →ₐ[k] A) : Prop := ∀ b, IsNilpotent (g b - f b)

/-- Two points in one first neighbourhood of the diagonal: all products of two differences
vanish. -/
def IsFirstOrderClose (f g : B →ₐ[k] A) : Prop := ∀ a b, (g a - f a) * (g b - f b) = 0

/-- Closeness is reflexive. -/
theorem IsNilClose.refl (f : B →ₐ[k] A) : IsNilClose f f := fun b => by simp

/-- Closeness is transitive. -/
theorem IsNilClose.trans {f g h : B →ₐ[k] A} (h₁ : IsNilClose f g) (h₂ : IsNilClose g h) :
    IsNilClose f h := fun b => by
  rw [← sub_add_sub_cancel (h b) (g b) (f b)]
  exact (Commute.all _ _).isNilpotent_add (h₂ b) (h₁ b)

/-- Closeness is symmetric. -/
theorem IsNilClose.symm {f g : B →ₐ[k] A} (h : IsNilClose f g) : IsNilClose g f := fun b => by
  rw [← neg_sub]
  exact IsNilpotent.neg (h b)

/-- Closeness is functorial. -/
theorem IsNilClose.comp {f g : B →ₐ[k] A} (h : IsNilClose f g) (φ : A →ₐ[k] A') :
    IsNilClose (φ.comp f) (φ.comp g) := fun b => by
  simpa using (h b).map φ

/-- First order closeness is reflexive. -/
theorem IsFirstOrderClose.refl (f : B →ₐ[k] A) : IsFirstOrderClose f f := fun a b => by simp

/-- First order closeness is functorial. -/
theorem IsFirstOrderClose.comp {f g : B →ₐ[k] A} (h : IsFirstOrderClose f g) (φ : A →ₐ[k] A') :
    IsFirstOrderClose (φ.comp f) (φ.comp g) := fun a b => by
  simpa using congrArg φ (h a b)

/-- First order close points are close. -/
theorem IsFirstOrderClose.isNilClose {f g : B →ₐ[k] A} (h : IsFirstOrderClose f g) :
    IsNilClose f g := fun b => ⟨2, by rw [pow_two]; exact h b b⟩

variable (k B) (R : Type u) [CommRing R] [Algebra k R] [Algebra B R] [IsScalarTower k B R]

/-- The point of the base under a point of `R`. -/
abbrev base (F : R →ₐ[k] A) : B →ₐ[k] A := F.comp (IsScalarTower.toAlgHom k B R)

/-- A crystal structure on an algebra over `B`. -/
@[ext]
structure Crystal where
  /-- The point above `g` close to the point `F`. -/
  map : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (g : B →ₐ[k] A),
    IsNilClose (base k B R F) g → (R →ₐ[k] A)
  /-- It lies above `g`. -/
  base_map : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (g : B →ₐ[k] A) (h),
    base k B R (map F g h) = g
  /-- It is functorial. -/
  comp_map : ∀ {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    (φ : A →ₐ[k] A') (F : R →ₐ[k] A) (g : B →ₐ[k] A) (h h'),
    φ.comp (map F g h) = map (φ.comp F) (φ.comp g) h'
  /-- Above the same point nothing moves. -/
  map_self : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (h),
    map F (base k B R F) h = F
  /-- It is transitive. -/
  map_map : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (g g' : B →ₐ[k] A)
    (h h' h''), map (map F g h) g' h' = map F g' h''

/-- The first order part of a crystal structure. -/
@[ext]
structure FirstOrder where
  /-- The point above `g` first order close to the point `F`. -/
  map : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (g : B →ₐ[k] A),
    IsFirstOrderClose (base k B R F) g → (R →ₐ[k] A)
  /-- It lies above `g`. -/
  base_map : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (g : B →ₐ[k] A) (h),
    base k B R (map F g h) = g
  /-- It is functorial. -/
  comp_map : ∀ {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    (φ : A →ₐ[k] A') (F : R →ₐ[k] A) (g : B →ₐ[k] A) (h h'),
    φ.comp (map F g h) = map (φ.comp F) (φ.comp g) h'
  /-- Above the same point nothing moves. -/
  map_self : ∀ {A : Type u} [CommRing A] [Algebra k A] (F : R →ₐ[k] A) (h),
    map F (base k B R F) h = F

variable {k B R}

/-- The value of a crystal structure depends only on the two points. -/
theorem Crystal.map_congr (c : Crystal k B R) {F F' : R →ₐ[k] A} {g g' : B →ₐ[k] A}
    (hF : F = F') (hg : g = g') {h h'} : c.map F g h = c.map F' g' h' := by
  subst hF hg; rfl

/-- The value of first order data depends only on the two points. -/
theorem FirstOrder.map_congr (c : FirstOrder k B R) {F F' : R →ₐ[k] A} {g g' : B →ₐ[k] A}
    (hF : F = F') (hg : g = g') {h h'} : c.map F g h = c.map F' g' h' := by
  subst hF hg; rfl

end DeRhamCrystal
