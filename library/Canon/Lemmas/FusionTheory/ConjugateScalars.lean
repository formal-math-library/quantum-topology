/-
The semion category with complex numbers that act on the copies of the semion by their conjugates.
-/
import Canon.Lemmas.FusionTheory.FusionCategory

/-!
# Conjugate scalars on the semion category

The semion category has a second linear structure, in which a complex number multiplies the part of
a morphism at the vacuum by itself and the part at the semion by its conjugate.  The product of
morphisms is not bilinear for it, as two semions fuse to the vacuum.

## Main definitions

* `FusionTheory.conjLinear`: the second linear structure.

## Main results

* `FusionTheory.conjLinear_smul_eq`: on morphisms out of a simple object the second scalar
  multiplication is the first one after `FusionTheory.conjScalar`.
-/

open CategoryTheory MonoidalCategory

namespace FusionTheory

/-- The automorphism of the complex numbers at a label: the conjugation at the semion. -/
noncomputable def conjScalar (a : ℤˣ) : ℂ ≃+* ℂ :=
  if a = -1 then starRingAut else .refl ℂ

/-- The semion category with scalars that act on the copies of the semion by their conjugates. -/
noncomputable abbrev conjLinear : Linear ℂ semion.Obj where
  homModule X Y :=
    { smul := fun z f a => conjScalar a z • f a
      one_smul := fun f => funext fun a => by
        change conjScalar a 1 • f a = f a
        rw [map_one, one_smul]
      mul_smul := fun y z f => funext fun a => by
        change conjScalar a (y * z) • f a = conjScalar a y • conjScalar a z • f a
        rw [map_mul, mul_smul]
      smul_zero := fun z => funext fun a => smul_zero (conjScalar a z)
      smul_add := fun z f g => funext fun a => smul_add (conjScalar a z) (f a) (g a)
      add_smul := fun y z f => funext fun a => by
        change conjScalar a (y + z) • f a = conjScalar a y • f a + conjScalar a z • f a
        rw [map_add, add_smul]
      zero_smul := fun f => funext fun a => by
        change conjScalar a 0 • f a = 0
        rw [map_zero, zero_smul] }
  smul_comp _ _ _ z f g := funext fun a => Matrix.smul_mul (conjScalar a z) (f a) (g a)
  comp_smul _ _ _ f z g := funext fun a => Matrix.mul_smul (f a) (conjScalar a z) (g a)

/-- On morphisms out of a simple object the scalars act by the automorphism of its label. -/
theorem conjLinear_smul_eq {c : ℤˣ} {X : semion.Obj} (z : ℂ) (f : simpleObj semion c ⟶ X) :
    (letI := conjLinear; z • f) = conjScalar c z • f :=
  simpleObj_hom_ext fun _ => rfl

/-- Real numbers act as before. -/
theorem conjLinear_smul_eq_of_star {X Y : semion.Obj} {z : ℂ} (hz : star z = z) (f : X ⟶ Y) :
    (letI := conjLinear; z • f) = z • f := by
  refine funext fun a => ?_
  change conjScalar a z • f a = z • f a
  rw [conjScalar]
  split_ifs
  · exact congrArg (· • f a) hz
  · rfl

/-- On morphisms out of a simple object every old multiple is a new one. -/
theorem conjLinear_symm_smul {c : ℤˣ} {X : semion.Obj} (z : ℂ) (f : simpleObj semion c ⟶ X) :
    (letI := conjLinear; (conjScalar c).symm z • f) = z • f :=
  (conjLinear_smul_eq _ f).trans (congrArg (· • f) ((conjScalar c).apply_symm_apply z))

/-- The endomorphisms of a simple object are the scalars for both structures. -/
theorem finrank_end_conjLinear (a : ℤˣ) :
    (letI := conjLinear; Module.finrank ℂ (simpleObj semion a ⟶ simpleObj semion a)) = 1 := by
  have h := (finrank_eq_one_iff_of_nonzero' _ (id_simpleObj_ne_zero (T := semion) a)).1
    (finrank_end_simpleObj a)
  let _ := conjLinear
  refine (finrank_eq_one_iff_of_nonzero' _ (id_simpleObj_ne_zero (T := semion) a)).2 fun f => ?_
  obtain ⟨z, hz⟩ := h f
  exact ⟨(conjScalar a).symm z, (conjLinear_symm_smul _ _).trans hz⟩

/-- The splittings form a basis for the conjugate scalars too. -/
noncomputable def conjBasis (a b c : ℤˣ) :
    letI := conjLinear
    Module.Basis (semion.V a b c) ℂ
      (simpleObj semion c ⟶ simpleObj semion a ⊗ simpleObj semion b) :=
  @Module.Basis.mapCoeffs _ ℂ _ _ _ (Linear.homModule _ _) (splittingBasis a b c) ℂ _
    (conjLinear.homModule _ _) (conjScalar c).symm conjLinear_symm_smul

/-- The vectors of this basis are the splittings. -/
theorem conjBasis_apply {a b c : ℤˣ} (i : semion.V a b c) :
    (letI := conjLinear; conjBasis a b c i) = splitting i :=
  (@Module.Basis.mapCoeffs_apply _ ℂ _ _ _ (Linear.homModule _ _) (splittingBasis a b c) ℂ _
    (conjLinear.homModule _ _) (conjScalar c).symm conjLinear_symm_smul i).trans
      (splittingBasis_apply i)

end FusionTheory
