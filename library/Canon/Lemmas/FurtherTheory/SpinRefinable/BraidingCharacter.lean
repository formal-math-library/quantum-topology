/-
The braiding character of a simple class on the group of invertible classes.
-/
import Canon.Lemmas.TensorCat.UniversalGrading.InvertibleClasses
import Canon.TensorCat.FusionGrading
import Canon.TensorCat.InvertibleClasses

/-!
# Braiding characters

In a braided fusion category over an algebraically closed field the double braiding of a simple
class with the invertible classes gives a character of their group, and these characters grade
the category.

* `FurtherTheory.exists_simpleClass_invertible`: an invertible class has a simple representative.
* `FurtherTheory.braidingCharacter`: the character of a simple class.
* `FurtherTheory.braidingGrading`: the grading by these characters.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace FurtherTheory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C] in
/-- A chosen object of an invertible class is invertible. -/
theorem isInvertible_fromSkeleton (g : InvertibleClasses C) :
    IsInvertible ((fromSkeleton C).obj g.1) := by
  refine (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 ?_)
  rw [toSkeleton_fromSkeleton_obj]
  exact g.isUnit

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C] in
/-- An object in the class `g` is isomorphic to the chosen one. -/
theorem nonempty_iso_fromSkeleton {g : InvertibleClasses C} {X : C}
    (hX : toSkeleton X = (g : Skeleton C)) : Nonempty (X ≅ (fromSkeleton C).obj g.1) :=
  Quotient.exact (s := isIsomorphicSetoid C)
    (show toSkeleton X = toSkeleton _ by rw [hX, toSkeleton_fromSkeleton_obj])

include k in
/-- An invertible class is the class of the representative of a simple class. -/
theorem exists_simpleClass_invertible (g : InvertibleClasses C) :
    ∃ a : SimpleClass C, toSkeleton a.out = (g : Skeleton C) ∧ IsInvertible a.out := by
  have := IsFusion.simple_unit k C
  have hg := isInvertible_fromSkeleton g
  have := hg.simple_tensor_left k (𝟙_ C)
  have : Simple ((fromSkeleton C).obj g.1) := Simple.of_iso (ρ_ _).symm
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso ((fromSkeleton C).obj g.1)
  exact ⟨SimpleClass.mk _, (congr_toSkeleton_of_iso e).trans (toSkeleton_fromSkeleton_obj _),
    hg.of_iso e.symm⟩

variable [BraidedCategory C]

/-- The character `g ↦ χ_b(g)` of the group of invertible classes given by the double braiding
with the simple class `b`. -/
noncomputable def braidingCharacter (b : SimpleClass C) : InvertibleClasses C →* kˣ :=
  MonoidHom.mk'
    (fun g => Units.mk0 (monodromyScalar k ((fromSkeleton C).obj g.1) b.out)
      (monodromyScalar_ne_zero (isInvertible_fromSkeleton g) b.out))
    fun g h => Units.ext (by
      have hg := isInvertible_fromSkeleton g
      have hh := isInvertible_fromSkeleton h
      obtain ⟨e⟩ := nonempty_iso_fromSkeleton (g := g * h)
        (X := (fromSkeleton C).obj g.1 ⊗ (fromSkeleton C).obj h.1)
        (by rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj,
          toSkeleton_fromSkeleton_obj, Units.val_mul])
      change monodromyScalar k ((fromSkeleton C).obj (g * h).1) b.out = _
      rw [monodromyScalar_congr_left e.symm (hg.tensor hh) b.out]
      exact monodromyScalar_tensor_left hg hh b.out)

/-- The double braiding of an object in the class `g` with the class `b` is `χ_b(g)`. -/
theorem braidingCharacter_spec (b : SimpleClass C) {g : InvertibleClasses C} {X : C}
    (hX : toSkeleton X = (g : Skeleton C)) :
    (β_ X b.out).hom ≫ (β_ b.out X).hom = (braidingCharacter k b g : k) • 𝟙 (X ⊗ b.out) := by
  obtain ⟨e⟩ := nonempty_iso_fromSkeleton hX
  have hg := isInvertible_fromSkeleton g
  rw [monodromyScalar_spec (k := k) (hg.of_iso e.symm) b.out,
    monodromyScalar_congr_left e hg b.out]
  rfl

/-- A scalar double braiding of an object in the class `g` with `b` is `χ_b(g)`. -/
theorem braidingCharacter_eq_of_smul {b : SimpleClass C} {g : InvertibleClasses C} {X : C}
    (hX : toSkeleton X = (g : Skeleton C)) {c : k}
    (h : (β_ X b.out).hom ≫ (β_ b.out X).hom = c • 𝟙 (X ⊗ b.out)) :
    (braidingCharacter k b g : k) = c := by
  obtain ⟨e⟩ := nonempty_iso_fromSkeleton hX
  have hg := isInvertible_fromSkeleton g
  rw [← monodromyScalar_eq_of_smul (hg.of_iso e.symm) h,
    monodromyScalar_congr_left e hg b.out]
  rfl

/-- The category graded by the characters of its group of invertible classes. -/
noncomputable def braidingGrading : FusionGrading k (InvertibleClasses C →* kˣ) C where
  deg := braidingCharacter k
  deg_eq_mul X Y Z _ _ _ := by
    rintro ⟨r⟩
    obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
    obtain ⟨eY⟩ := SimpleClass.nonempty_out_mk_iso Y
    obtain ⟨eZ⟩ := SimpleClass.nonempty_out_mk_iso Z
    refine MonoidHom.ext fun g => Units.ext ?_
    refine monodromyScalar_eq_mul_of_hom (isInvertible_fromSkeleton g)
      (eZ.hom ≫ r.i ≫ (eX.inv ⊗ₘ eY.inv)) fun h0 => id_nonzero Z ?_
    have h1 := congrArg (fun f => eZ.inv ≫ f ≫ (eX.hom ⊗ₘ eY.hom) ≫ r.r) h0
    simpa using h1

end FurtherTheory
