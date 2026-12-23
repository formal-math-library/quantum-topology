/-
Products with a unit that is no strict unit.
-/
import Canon.Lemmas.CategoryTheory.Linear.SemigroupDG

/-!
# Strictly associative products whose unit laws fail

Two dg symmetric monoidal categories in degree zero whose product is strictly associative.

* `CategoryTheory.SemigroupLine.lineProduct`: lines indexed by a set `S` with an operation `m`; the
  product of the lines at `a` and `b` is the line at `m a b`, and scalars are multiplied.  The
  operation need not be commutative, since all lines are isomorphic.  For `m a b = b` every object
  is a unit on the left and none is one on the right.
* `CategoryTheory.AlgebraPoint.augmentedProduct`: one object whose endomorphisms are an algebra `A` with an
  augmentation `ε`, with the product `ε f ε g` of endomorphisms.  Its object is a unit for the
  product of objects, but tensoring with it forgets all of a morphism but its augmentation.
-/

universe w v

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

namespace SemigroupLine

variable {S : Type} (m : S → S → S)

/-- The product of scalars, as a product of morphisms of lines. -/
def lineHom (X X' Y Y' : DG S) :
    (X ⟶ X') →ₗ[ℚ] (Y ⟶ Y') →ₗ[ℚ] (at' (m X.idx Y.idx) ⟶ at' (m X'.idx Y'.idx)) :=
  LinearMap.mul ℚ ℚ

/-- The product of lines indexed by a set with an operation `m`, with all structure maps `1`. -/
@[implicit_reducible]
def lineProduct : DGSymmetricMonoidalCategory ℚ (DG S) where
  tensorObj X Y := at' (m X.idx Y.idx)
  tensorHom {X X' Y Y'} := lineHom m X X' Y Y'
  tensorHom_mem {X X' Y Y' p r f g} hf hg := by
    refine DegreeZeroDG.mem_homDeg_iff.2 fun h => val_injective ?_
    by_cases hp : p = 0
    · rw [show g = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hg (by omega)]
      exact mul_zero (val f)
    · rw [show f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      exact zero_mul (val g)
  d_tensorHom {X X' Y Y' p f} g _ := by
    rw [show d X X' f = 0 from rfl, show d Y Y' g = 0 from rfl]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    rfl
  tensorHom_id _ _ := mul_one (1 : ℚ)
  tensorHom_comp {X X' X'' Y Y' Y'' p r f} f' g {g'} hf _ := by
    refine val_injective ?_
    rw [val_units_smul]
    show val f * val g * (val f' * val g') = _ * (val f * val f' * (val g * val g'))
    by_cases hp : p = 0
    · rw [hp, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one]
      ring
    · rw [show val f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      ring
  associator _ _ _ :=
    { hom := ofVal 1
      inv := ofVal 1
      hom_inv_id := mul_one (1 : ℚ)
      inv_hom_id := mul_one (1 : ℚ) }
  associator_mem _ _ _ := DegreeZeroDG.closedDegZero_all _
  associator_naturality f g h := by
    refine val_injective ?_
    show val f * val g * val h * 1 = 1 * (val f * (val g * val h))
    ring
  braiding _ _ :=
    { hom := ofVal 1
      inv := ofVal 1
      hom_inv_id := mul_one (1 : ℚ)
      inv_hom_id := mul_one (1 : ℚ) }
  braiding_mem _ _ := DegreeZeroDG.closedDegZero_all _
  braiding_naturality {X X' Y Y' p r f g} hf _ := by
    refine val_injective ?_
    rw [val_units_smul]
    show val f * val g * 1 = _ * (1 * (val g * val f))
    by_cases hp : p = 0
    · rw [hp, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one]
      ring
    · rw [show val f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      ring
  pentagon _ _ _ _ := val_injective (by
    show (1 : ℚ) * 1 * (1 * (1 * 1)) = 1 * 1
    norm_num)
  hexagon _ _ _ := val_injective (by
    show (1 : ℚ) * (1 * 1) = 1 * 1 * (1 * (1 * 1))
    norm_num)
  symmetry _ _ := mul_one (1 : ℚ)

end SemigroupLine

/-- The object of the one-object category of a ring `A`. -/
inductive AlgebraPoint (A : Type v) : Type
  | pt

namespace AlgebraPoint

section Category

variable {A : Type v} [Ring A]

/-- The endomorphisms of the one object are the elements of `A`. -/
instance : Category.{v} (AlgebraPoint A) where
  Hom _ _ := A
  id _ := (1 : A)
  comp f g := (f : A) * g
  id_comp f := one_mul (f : A)
  comp_id f := mul_one (f : A)
  assoc f g h := mul_assoc (f : A) g h

/-- Endomorphisms are added as elements of `A`. -/
instance : Preadditive (AlgebraPoint A) where
  homGroup _ _ := inferInstanceAs (AddCommGroup A)
  add_comp _ _ _ f f' g := @add_mul A _ _ _ f f' g
  comp_add _ _ _ f g g' := @mul_add A _ _ _ f g g'

variable {k : Type w} [CommRing k] [Algebra k A]

/-- Endomorphisms are multiplied by scalars as elements of `A`. -/
instance : Linear k (AlgebraPoint A) where
  homModule _ _ := inferInstanceAs (Module k A)
  smul_comp _ _ _ r f g := @smul_mul_assoc k A _ _ _ r f g
  comp_smul _ _ _ f r g := @mul_smul_comm k A _ _ _ r f g

end Category

variable (k : Type w) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

/-- The one-object category of `A` as a dg category in degree zero. -/
abbrev DG : Type := DegreeZeroDG k (AlgebraPoint A)

/-- Its object. -/
abbrev point : DG k A := (pt : AlgebraPoint A)

variable {k A}

/-- An endomorphism as an element of `A`. -/
def val {X Y : DG k A} (f : X ⟶ Y) : A := f

variable (ε : A →ₐ[k] k)

/-- The product `ε f ε g` of endomorphisms. -/
def augmentedHom (X X' Y Y' : DG k A) :
    (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k] (point k A ⟶ point k A) :=
  show A →ₗ[k] A →ₗ[k] A from
    ((LinearMap.mul k k).compl₁₂ ε.toLinearMap ε.toLinearMap).compr₂ (Algebra.linearMap k A)

theorem val_augmentedHom {X X' Y Y' : DG k A} (f : X ⟶ X') (g : Y ⟶ Y') :
    val (augmentedHom ε X X' Y Y' f g) = algebraMap k A (ε (val f) * ε (val g)) := rfl

theorem augmentedHom_id (X Y : DG k A) : augmentedHom ε X X Y Y (𝟙 X) (𝟙 Y) = 𝟙 (point k A) := by
  show algebraMap k A (ε 1 * ε 1) = 1
  rw [map_one, mul_one, map_one]

/-- The product `ε f ε g` on the endomorphisms of the one object of an algebra `A` with an
augmentation `ε`, with all structure maps the identity. -/
@[implicit_reducible]
def augmentedProduct : DGSymmetricMonoidalCategory k (DG k A) where
  tensorObj _ _ := point k A
  tensorHom {X X' Y Y'} := augmentedHom ε X X' Y Y'
  tensorHom_mem {X X' Y Y' p r f g} hf hg := by
    refine DegreeZeroDG.mem_homDeg_iff.2 fun h => ?_
    by_cases hp : p = 0
    · rw [show g = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hg (by omega)]
      exact map_zero (augmentedHom ε X X' Y Y' f)
    · rw [show f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      exact (augmentedHom ε X X' Y Y').map_zero₂ g
  d_tensorHom {X X' Y Y' p f} g _ := by
    rw [show d X X' f = 0 from rfl, show d Y Y' g = 0 from rfl]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    rfl
  tensorHom_id := augmentedHom_id ε
  tensorHom_comp {X X' X'' Y Y' Y'' p r f} f' g {g'} hf _ := by
    by_cases hp : p = 0
    · rw [hp, zero_mul, Int.negOnePow_zero, one_smul]
      show algebraMap k A (ε (val f) * ε (val g)) * algebraMap k A (ε (val f') * ε (val g')) =
        algebraMap k A (ε (val f * val f') * ε (val g * val g'))
      rw [← map_mul, map_mul ε, map_mul ε]
      congr 1
      ring
    · rw [show f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      simp only [map_zero, LinearMap.zero_apply, Limits.zero_comp, smul_zero]
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := DegreeZeroDG.closedDegZero_all _
  associator_naturality f g h := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    show algebraMap k A (ε (algebraMap k A (ε (val f) * ε (val g))) * ε (val h)) =
      algebraMap k A (ε (val f) * ε (algebraMap k A (ε (val g) * ε (val h))))
    rw [ε.commutes, ε.commutes]
    exact congrArg _ (mul_assoc _ _ _)
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := DegreeZeroDG.closedDegZero_all _
  braiding_naturality {X X' Y Y' p r f g} hf _ := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    by_cases hp : p = 0
    · rw [hp, zero_mul, Int.negOnePow_zero, one_smul]
      exact congrArg (algebraMap k A) (mul_comm _ _)
    · rw [show f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      simp only [map_zero, LinearMap.zero_apply, smul_zero]
  pentagon W X Y Z := by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rw [augmentedHom_id, augmentedHom_id, Category.comp_id]
  hexagon X Y Z := by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rw [augmentedHom_id, augmentedHom_id, Category.comp_id]
  symmetry _ _ := Category.comp_id _

end AlgebraPoint

end CategoryTheory

end
