/-
Gradings whose characters are realised by invertible objects of trivial degree.
-/
import Canon.Lemmas.FurtherTheory.SpinRefinable.BraidingCharacter
import Canon.Lemmas.FurtherTheory.SpinRefinable.Subgroup
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.UniversalGrading.InvertibleDual
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Refinable gradings

A grading of a modular category is refinable with spin character `v`, an element of the grading
group with `v² = 1`, when each character `χ` of the group is the double braiding with an invertible
simple object of trivial degree and twist `χ v`.  Such gradings come from the groups `H` of
invertible objects with trivial double braidings among themselves: the twists on `H` are a character
of `H`, and the category is graded by the characters of `H`.

## Main definitions

* `ReshetikhinTuraev.RealisesCharacter`, `ReshetikhinTuraev.IsSpinRefinable`

## Main results

* `ReshetikhinTuraev.exists_isSpinRefinable_of_subgroup`
-/

universe w w' v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory TensorCat FurtherTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] {A : Type w'} [CommGroup A]

/-- The simple class `a` is invertible, and its double braiding with every simple class `b` is the
value of the character `χ` at the degree of `b`. -/
def RealisesCharacter (γ : FusionGrading k A C) (χ : A →* kˣ) (a : SimpleClass C) : Prop :=
  IsInvertible a.out ∧ ∀ b : SimpleClass C,
    (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom = ((χ (γ.deg b) : kˣ) : k) • 𝟙 (a.out ⊗ b.out)

/-- The category with twist `θ` is modular, `v` squares to the unit, the characters of the grading
group separate its elements, and each character `χ` is given by the double braidings with an
invertible simple object of trivial degree and twist `χ v`. -/
def IsSpinRefinable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (γ : FusionGrading k A C) (v : A) :
    Prop :=
  IsModular k θ ∧ (v * v = 1 ∧ ∀ g : A, (∀ χ : A →* kˣ, χ g = 1) → g = 1) ∧
    ∀ χ : A →* kˣ, ∃ a : SimpleClass C,
      RealisesCharacter k γ χ a ∧ γ.deg a = 1 ∧ twistScalar k θ a.out = χ v

variable {k}

/-- For the trivial spin character the condition is that every character is given by the double
braidings with an invertible simple object of trivial degree and twist one. -/
theorem isSpinRefinable_one_iff [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {γ : FusionGrading k A C} :
    IsSpinRefinable k θ γ 1 ↔ IsModular k θ ∧ (∀ g : A, (∀ χ : A →* kˣ, χ g = 1) → g = 1) ∧
      ∀ χ : A →* kˣ, ∃ a : SimpleClass C,
        RealisesCharacter k γ χ a ∧ γ.deg a = 1 ∧ twistScalar k θ a.out = 1 := by
  simp [IsSpinRefinable]

/-- If the double braiding of an invertible object with a simple one is the scalar `s`, then their
product has the twist `s θ_X θ_Y`. -/
theorem twistScalar_tensor [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {X Y : C} [Simple X]
    [Simple Y] {s : k} (hX : IsInvertible X)
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = s • 𝟙 (X ⊗ Y)) :
    twistScalar k θ (X ⊗ Y) = s * (twistScalar k θ X * twistScalar k θ Y) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := simple_tensor hX Y
  have h' : θ.hom.app (X ⊗ Y) = (s * (twistScalar k θ X * twistScalar k θ Y)) • 𝟙 (X ⊗ Y) := by
    rw [hθ, reassoc_of% h,
      ← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k X),
      ← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k Y)]
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  rw [twistScalar, h']
  exact endScalar_smul_id k (id_nonzero (X ⊗ Y)) _

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D] {θ : 𝟭 D ≅ 𝟭 D}

/-- **The twists on a group of invertible classes with trivial double braidings** among themselves
are a character of the group, with values `1` and `-1`. -/
theorem exists_twistCharacter (hD : IsModular ℂ θ) {H : Subgroup (InvertibleClasses D)}
    (hH : ∀ g ∈ H, ∀ h ∈ H, ∀ a : SimpleClass D, toSkeleton a.out = (g : Skeleton D) →
      braidingCoefficient ℂ a h = 1) :
    ∃ v : H →* ℂˣ, v * v = 1 ∧ ∀ (h : H) (X : D),
      toSkeleton X = ((h : InvertibleClasses D) : Skeleton D) → twistScalar ℂ θ X = v h := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  choose t ht hti using fun h : H => exists_simpleClass_invertible ℂ (h : InvertibleClasses D)
  have hiso : ∀ {X : D} {h : H}, toSkeleton X = ((h : InvertibleClasses D) : Skeleton D) →
      Nonempty (X ≅ (t h).out) := fun hX => nonempty_iso_of_toSkeleton_eq (hX.trans (ht _).symm)
  have hmul : ∀ g h : H, Nonempty ((t g).out ⊗ (t h).out ≅ (t (g * h)).out) := fun g h =>
    hiso (by rw [Skeleton.toSkeleton_tensorObj, ht, ht, ← Units.val_mul, ← Subgroup.coe_mul])
  have hone : Nonempty (𝟙_ D ≅ (t 1).out) := hiso Skeleton.one_eq.symm
  let v : H →* ℂˣ := MonoidHom.mk'
    (fun h => Units.mk0 (twistScalar ℂ θ (t h).out) (twistScalar_out_ne_zero ℂ θ (t h)))
    fun g h => Units.ext (by
      have h1 := (braidingCoefficient_eq_iff (k := ℂ) (t h) (ht g) 1).1
        ((hH h h.2 g g.2 (t h) (ht h)).trans Units.val_one.symm)
      refine (twistScalar_eq_of_iso ℂ θ (hmul g h).some).symm.trans
        ((twistScalar_tensor hD.1.2.1 (hti g) h1).trans ?_)
      rw [Units.val_one, one_mul]
      rfl)
  refine ⟨v, MonoidHom.ext fun h => ?_, fun h X hX => twistScalar_eq_of_iso ℂ θ (hiso hX).some⟩
  obtain ⟨j⟩ := ExactPairing.nonempty_rightDual_iso_of_tensorIso (Z := ((t h).outᘁ : D))
    ((hmul h h⁻¹).some ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ hone.some.symm)
    ((hmul h⁻¹ h).some ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ hone.some.symm)
  have hv : v h⁻¹ = v h := Units.ext ((twistScalar_eq_of_iso ℂ θ j).symm.trans
    (hD.1.2.twistScalar_rightDual ℂ (IsLocallyFinite.bijective_algebraMap_end ℂ (t h).out)))
  rw [MonoidHom.mul_apply, MonoidHom.one_apply]
  nth_rw 2 [← hv]
  rw [← map_mul, mul_inv_cancel, map_one]

/-- **A group of invertible classes with trivial double braidings among themselves refines the
category**: this is refinable for the grading by the characters of the group, with the twists as
spin character. -/
theorem exists_isSpinRefinable_of_subgroup (hD : IsModular ℂ θ) {H : Subgroup (InvertibleClasses D)}
    (hH : ∀ g ∈ H, ∀ h ∈ H, ∀ a : SimpleClass D, toSkeleton a.out = (g : Skeleton D) →
      braidingCoefficient ℂ a h = 1) :
    ∃ (γ : FusionGrading ℂ (H →* ℂˣ) D) (v : H →* ℂˣ),
      (∀ (b : SimpleClass D) (h : H), braidingCoefficient ℂ b h = γ.deg b h) ∧
      (∀ (h : H) (X : D), toSkeleton X = ((h : InvertibleClasses D) : Skeleton D) →
        twistScalar ℂ θ X = v h) ∧ IsSpinRefinable ℂ θ γ v := by
  have := finite_units_skeleton ℂ (C := D)
  have : Finite (InvertibleClasses D) := this
  obtain ⟨v, hv, hvt⟩ := exists_twistCharacter hD hH
  let γ : FusionGrading ℂ (H →* ℂˣ) D :=
    { deg := fun b => (braidingCharacter ℂ b).comp H.subtype
      deg_eq_mul := fun X Y Z _ _ _ hr => by
        rw [← MonoidHom.mul_comp]
        exact congrArg (fun ψ => MonoidHom.comp ψ H.subtype)
          ((braidingGrading ℂ (C := D)).deg_eq_mul X Y Z hr) }
  have hγ : ∀ (b : SimpleClass D) (h : H), braidingCoefficient ℂ b h = γ.deg b h := fun b h => by
    obtain ⟨a, ha, -⟩ := exists_simpleClass_invertible ℂ (h : InvertibleClasses D)
    exact (braidingCoefficient_eq_iff b ha _).2 (braidingCharacter_spec ℂ b ha)
  refine ⟨γ, v, hγ, hvt, hD, ⟨hv, fun φ hφ => MonoidHom.ext fun h => hφ (MonoidHom.eval h)⟩,
    fun χ => ?_⟩
  have hχ := CommGroup.apply_monoidHomMonoidHomEquiv (G := H) (M := ℂ)
  obtain ⟨a, ha, hai⟩ := exists_simpleClass_invertible ℂ
    (CommGroup.monoidHomMonoidHomEquiv H ℂ χ : InvertibleClasses D)
  refine ⟨a, ⟨hai, fun b => ?_⟩, MonoidHom.ext fun h => Units.ext ?_, ?_⟩
  · rw [← hχ]
    exact (braidingCoefficient_eq_iff b ha _).1 (hγ b _)
  · rw [← hγ, hH _ (Subtype.prop _) _ h.2 a ha]
    rfl
  · rw [hvt _ _ ha, hχ]

end ReshetikhinTuraev
