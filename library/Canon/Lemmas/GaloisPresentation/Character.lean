import Canon.Lemmas.TensorCat.GradingTwist
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The twists of a grading by the cyclic group of prime order

A monoidal natural endomorphism of the identity functor of a monoidal category is an
endomorphism of every algebra of the category. For a grading `γ` by a finite group and a
character `χ` of the group, `γ.twistAt χ X` is the endomorphism of the object `X` that
multiplies its part of degree `a` by `χ a`. For the cyclic group with `p` elements and a
primitive `p`-th root of unity `ζ`, the characters `gradingChar hζ j : d ↦ ζ ^ (j * d)`,
`j : ZMod p`, are all the characters, and the projections onto the parts of a given degree are
recovered from the twists by Fourier inversion.

* `TensorCat.isMonHom_twist_app`, `TensorCat.Grading.twistAt`,
  `TensorCat.Grading.isMonHom_twistAt`;
* `TensorCat.gradingChar` with `gradingChar_zero`, `gradingChar_add`, the orthogonality relation
  `sum_gradingChar` and `gradingChar_ofAdd_one_ne_one`;
* `TensorCat.Grading.twistAt_one`, `TensorCat.Grading.twistAt_mul`;
* `TensorCat.Grading.smul_proj_eq_sum_twist`: Fourier inversion.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

section TwistAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal natural endomorphism of the identity functor is an endomorphism of every
algebra. -/
theorem isMonHom_twist_app (θ : 𝟭 C ⟶ 𝟭 C) [NatTrans.IsMonoidal θ] (A : C) [MonObj A] :
    IsMonHom (show A ⟶ A from θ.app A) where
  one_hom := by
    have h := θ.naturality η[A]
    simp only [Functor.id_obj, Functor.id_map] at h
    change η[A] ≫ θ.app A = η[A]
    rw [h, twist_unit, Category.id_comp]
  mul_hom := by
    have h := θ.naturality μ[A]
    simp only [Functor.id_obj, Functor.id_map] at h
    change μ[A] ≫ θ.app A = (θ.app A ⊗ₘ θ.app A) ≫ μ[A]
    rw [h, twist_tensor]

end TwistAlgebra

section TwistAt

variable {k : Type w} [Field k] {Z : Type*} [Group Z] [Fintype Z] [DecidableEq Z]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E]

/-- The twist of a grading by a character on an object, as an endomorphism of the object. -/
noncomputable def Grading.twistAt (γ : Grading Z E) (χ : Z →* kˣ) (X : E) : X ⟶ X :=
  (γ.twist χ).app X

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- The twist by a character is the sum of the projections onto the parts of degree `a`,
weighted by the values of the character. -/
theorem Grading.twistAt_eq (γ : Grading Z E) (χ : Z →* kˣ) (X : E) :
    γ.twistAt χ X = ∑ a, (χ a : k) • γ.proj a X := rfl

/-- The twist of a grading by a character is an endomorphism of every algebra. -/
theorem Grading.isMonHom_twistAt (γ : Grading Z E) (χ : Z →* kˣ) (A : E) [MonObj A] :
    IsMonHom (γ.twistAt χ A) :=
  isMonHom_twist_app (γ.twist χ) A

attribute [local instance] Grading.isMonHom_twistAt

end TwistAt

section Characters

/-- The character `d ↦ ζ ^ (j * d)` of the cyclic group with `p` elements, for `ζ ^ p = 1`. -/
noncomputable def gradingChar {k : Type w} [Field k] {p : ℕ} [NeZero p] {ζ : k}
    (hζ : ζ ^ p = 1) (j : ZMod p) : Multiplicative (ZMod p) →* kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun d => AddChar.zmodChar p hζ (j * Multiplicative.toAdd d)
      map_one' := by simp
      map_mul' := fun d d' => by simp [mul_add, AddChar.map_add_eq_mul] }

/-- The values of `gradingChar`: `d ↦ ζ ^ (j * d)`. -/
theorem gradingChar_apply {k : Type w} [Field k] {p : ℕ} [NeZero p] {ζ : k} (hζ : ζ ^ p = 1)
    (j : ZMod p) (d : Multiplicative (ZMod p)) :
    (gradingChar hζ j d : k) = ζ ^ (j * Multiplicative.toAdd d).val :=
  AddChar.zmodChar_apply hζ _

variable {k : Type w} [Field k] {p : ℕ} [NeZero p] {ζ : k} (hζ : ζ ^ p = 1)

/-- The value of `gradingChar` as a value of the additive character `AddChar.zmodChar`. -/
theorem gradingChar_val (j : ZMod p) (d : Multiplicative (ZMod p)) :
    (gradingChar hζ j d : k) = AddChar.zmodChar p hζ (j * Multiplicative.toAdd d) := rfl

/-- The character with index `0` is the trivial character. -/
theorem gradingChar_zero : gradingChar hζ 0 = 1 := by
  refine MonoidHom.ext fun d => Units.ext ?_
  rw [gradingChar_val, zero_mul, AddChar.map_zero_eq_one, MonoidHom.one_apply, Units.val_one]

/-- The characters multiply as their indices add. -/
theorem gradingChar_add (i j : ZMod p) :
    gradingChar hζ (i + j) = gradingChar hζ i * gradingChar hζ j := by
  refine MonoidHom.ext fun d => Units.ext ?_
  rw [MonoidHom.mul_apply, Units.val_mul, gradingChar_val, gradingChar_val, gradingChar_val,
    add_mul, AddChar.map_add_eq_mul]

/-- Orthogonality: the values at `a` of all the characters add up to `p` if `a = 1` and to `0`
otherwise. -/
theorem sum_gradingChar (hprim : IsPrimitiveRoot ζ p) (a : Multiplicative (ZMod p)) :
    ∑ j : ZMod p, (gradingChar hζ j a : k) = if a = 1 then (p : k) else 0 := by
  split_ifs with ha
  · subst ha
    have h1 : ∀ j : ZMod p, (gradingChar hζ j (1 : Multiplicative (ZMod p)) : k) = 1 :=
      fun j => by rw [map_one, Units.val_one]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, _root_.mul_one]
  · have hd : Multiplicative.toAdd a ≠ 0 := fun h => ha (by
      rw [← ofAdd_toAdd a, h, ofAdd_zero])
    have hne : AddChar.mulShift (AddChar.zmodChar p hζ) (Multiplicative.toAdd a) ≠ 1 :=
      AddChar.zmodChar_primitive_of_primitive_root p hprim hd
    rw [← AddChar.sum_eq_zero_of_ne_one hne]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gradingChar_val, AddChar.mulShift_apply, mul_comm]

/-- For a primitive root of unity the characters with non-zero index do not take the value `1`
at the generator. -/
theorem gradingChar_ofAdd_one_ne_one (hprim : IsPrimitiveRoot ζ p) {j : ZMod p} (hj : j ≠ 0) :
    (gradingChar hζ j (Multiplicative.ofAdd 1) : k) ≠ 1 := by
  rw [gradingChar_apply, toAdd_ofAdd, _root_.mul_one]
  intro h
  have hdvd : p ∣ j.val := (hprim.pow_eq_one_iff_dvd _).1 h
  have hlt : j.val < p := ZMod.val_lt j
  exact hj ((ZMod.val_eq_zero j).1 (Nat.eq_zero_of_dvd_of_lt hdvd hlt))

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E]

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- The twist by the trivial character is the identity. -/
theorem Grading.twistAt_one {Z : Type*} [Group Z] [Fintype Z] [DecidableEq Z]
    (γ : Grading Z E) (X : E) : γ.twistAt (1 : Z →* kˣ) X = 𝟙 X := by
  rw [Grading.twistAt_eq, ← γ.sum_proj X]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MonoidHom.one_apply, Units.val_one, one_smul]

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- The twist by a product of characters is the composite of the twists. -/
theorem Grading.twistAt_mul {Z : Type*} [Group Z] [Fintype Z] [DecidableEq Z]
    (γ : Grading Z E) (χ ψ : Z →* kˣ) (X : E) :
    γ.twistAt (χ * ψ) X = γ.twistAt χ X ≫ γ.twistAt ψ X := by
  calc γ.twistAt (χ * ψ) X
      = ∑ a, ((χ a : k) * (ψ a : k)) • γ.proj a X := by
        rw [Grading.twistAt_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MonoidHom.mul_apply, Units.val_mul]
    _ = ∑ a, ∑ b, ((χ a : k) * (ψ b : k)) • (γ.proj a X ≫ γ.proj b X) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a
          (fun b _ hb => by rw [γ.proj_comp_proj, if_neg (Ne.symm hb), smul_zero])
          (fun h => absurd (Finset.mem_univ a) h), γ.proj_comp_proj, if_pos rfl]
    _ = γ.twistAt χ X ≫ γ.twistAt ψ X := by
        rw [Grading.twistAt_eq, Grading.twistAt_eq, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul]

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- Fourier inversion: `p` times the projection onto the part of degree `a` is the sum of the
twists by the characters, weighted by the inverses of their values at `a`. -/
theorem Grading.smul_proj_eq_sum_twist (γ : Grading (Multiplicative (ZMod p)) E)
    (hprim : IsPrimitiveRoot ζ p) (a : Multiplicative (ZMod p)) (X : E) :
    (p : k) • γ.proj a X =
      ∑ j : ZMod p, ((gradingChar hζ j a)⁻¹ : kˣ) • γ.twistAt (gradingChar hζ j) X := by
  symm
  calc ∑ j : ZMod p, ((gradingChar hζ j a)⁻¹ : kˣ) • γ.twistAt (gradingChar hζ j) X
      = ∑ j : ZMod p, ∑ b, (gradingChar hζ j (a⁻¹ * b) : k) • γ.proj b X := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Grading.twistAt_eq, Units.smul_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_smul, ← Units.val_mul, ← map_inv, ← map_mul]
    _ = ∑ b, (∑ j : ZMod p, (gradingChar hζ j (a⁻¹ * b) : k)) • γ.proj b X := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_smul]
    _ = (p : k) • γ.proj a X := by
        rw [Finset.sum_eq_single a
          (fun b _ hb => by
            rw [sum_gradingChar hζ hprim, if_neg (fun h => hb (inv_mul_eq_one.1 h).symm),
              zero_smul])
          (fun h => absurd (Finset.mem_univ a) h), sum_gradingChar hζ hprim,
          if_pos (inv_mul_cancel a)]

end Characters

end TensorCat
