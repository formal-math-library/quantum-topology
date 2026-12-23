/-
Central tensors with product one and projectivity over the enveloping algebra.
-/
import Canon.Lemmas.Frobenius.CentralTensor
import Mathlib.Algebra.Azumaya.Defs

/-!
# Projectivity over the enveloping algebra

Let `A` be an algebra over a commutative ring `k`. The enveloping algebra `A ⊗[k] Aᵐᵒᵖ` acts on
`A` by `(x ⊗ yᵒᵖ) • a = x * a * y` (Mathlib's `instModuleTensorProductMop`). This file proves, in
terms of Mathlib alone, that `A` is projective for this action exactly when some element `e` of
`A ⊗[k] A` with `(w ⊗ 1) * e = e * (1 ⊗ w)` for all `w` has product `1`
(Schommer-Pries, Proposition 3.69; DeMeyer–Ingraham, *Separable algebras over commutative rings*,
Chapter II).

## Main results

* `Frobenius.CentralTensor.projective_enveloping_of_central`: such an `e` makes `A` a direct
  summand of its enveloping algebra, through `a ↦ (a ⊗ 1) * e`.
* `Frobenius.CentralTensor.exists_central_of_projective_enveloping`: a section of the action map
  `t ↦ t • 1` sends `1` to such an `e`.
* `Frobenius.CentralTensor.exists_central_iff_projective_enveloping`: the equivalence.
* `Frobenius.CentralTensor.module_enveloping_eq`: the action `(a ⊗ bᵒᵖ) • x = a * x * b`
  determines the module structure of the enveloping algebra on `A`.
* `Frobenius.CentralTensor.exists_central_iff_exists_enveloping`: a central tensor
  `e = ∑ xᵢ ⊗ yᵢ` with `∑ xᵢ * yᵢ = 1` is the same as an element `u` of the enveloping algebra that
  is killed by all `w ⊗ 1 - 1 ⊗ wᵒᵖ` and acts on `1` as `1`.
-/

open scoped TensorProduct

namespace Frobenius

namespace CentralTensor

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

attribute [local instance] instModuleTensorProductMop

/-- The action of the enveloping algebra on `A`: `(x ⊗ yᵒᵖ) • a = x * a * y`. -/
theorem enveloping_tmul_smul (x : A) (y : Aᵐᵒᵖ) (a : A) :
    (x ⊗ₜ[k] y : A ⊗[k] Aᵐᵒᵖ) • a = x * a * y.unop := by
  rw [TensorProduct.Algebra.smul_def]
  simp [mul_assoc]

/-- The image of `t` in the enveloping algebra acts on `1` as the product of `t`. -/
theorem toEnveloping_smul_one (t : A ⊗[k] A) :
    toEnveloping k A t • (1 : A) = LinearMap.mul' k A t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_smul (A ⊗[k] Aᵐᵒᵖ) (1 : A)
  | tmul x y => simp [enveloping_tmul_smul]
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]; exact add_smul _ _ _

/-- For a central `e`, the map `a ↦ (a ⊗ 1) * e` from `A` to the enveloping algebra is a map of
modules over the enveloping algebra. -/
theorem smul_tmul_one_mul_toEnveloping {e : A ⊗[k] A}
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) (t : A ⊗[k] Aᵐᵒᵖ) (a : A) :
    ((t • a) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e =
      t * ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e) := by
  have key : ∀ w : A, ((1 : A) ⊗ₜ[k] MulOpposite.op w) * toEnveloping k A e =
      (w ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e := by
    intro w
    have := (central_iff_enveloping e).1 he w
    rw [sub_mul, sub_eq_zero] at this
    exact this.symm
  induction t using TensorProduct.induction_on with
  | zero =>
    have h0 : (0 : A ⊗[k] Aᵐᵒᵖ) • a = 0 := zero_smul (A ⊗[k] Aᵐᵒᵖ) a
    rw [h0, TensorProduct.zero_tmul, zero_mul, zero_mul]
  | tmul x y =>
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective y
    rw [enveloping_tmul_smul, MulOpposite.unop_op]
    calc ((x * a * y) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e
        = ((x * a) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * ((y ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e) := by
          rw [← mul_assoc]; simp
      _ = ((x * a) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) *
            (((1 : A) ⊗ₜ[k] MulOpposite.op y) * toEnveloping k A e) := by rw [key]
      _ = (x ⊗ₜ[k] MulOpposite.op y) * ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e) := by
          rw [← mul_assoc, ← mul_assoc]; simp
  | add x y hx hy =>
    have h0 : (x + y) • a = x • a + y • a := add_smul _ _ _
    rw [h0, TensorProduct.add_tmul, add_mul, hx, hy, add_mul]

/-- For a central `e`, the map `a ↦ (a ⊗ 1) * e` from `A` to the enveloping algebra, as a map of
modules over the enveloping algebra. -/
noncomputable def envelopingSection (e : A ⊗[k] A)
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) :
    A →ₗ[A ⊗[k] Aᵐᵒᵖ] A ⊗[k] Aᵐᵒᵖ where
  toFun a := (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e
  map_add' a b := by rw [TensorProduct.add_tmul, add_mul]
  map_smul' t a := smul_tmul_one_mul_toEnveloping he t a

/-- The value of the section attached to a central element. -/
theorem envelopingSection_apply (e : A ⊗[k] A)
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) (a : A) :
    envelopingSection e he a = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e := rfl

/-- If some central element `e` of `A ⊗ A` has product `1`, then `A` is projective as a module
over its enveloping algebra. -/
theorem projective_enveloping_of_central {e : A ⊗[k] A}
    (he : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w))
    (h1 : LinearMap.mul' k A e = 1) : Module.Projective (A ⊗[k] Aᵐᵒᵖ) A := by
  refine Module.Projective.of_split (envelopingSection e he)
    (LinearMap.toSpanSingleton (A ⊗[k] Aᵐᵒᵖ) A 1) ?_
  ext a
  have h2 : ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A e) • (1 : A) =
      (a ⊗ₜ[k] (1 : Aᵐᵒᵖ) : A ⊗[k] Aᵐᵒᵖ) • toEnveloping k A e • (1 : A) := mul_smul _ _ _
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, envelopingSection_apply, h2,
    toEnveloping_smul_one, h1, enveloping_tmul_smul]
  simp

/-- If `A` is projective as a module over its enveloping algebra, then some central element of
`A ⊗ A` has product `1`. -/
theorem exists_central_of_projective_enveloping (h : Module.Projective (A ⊗[k] Aᵐᵒᵖ) A) :
    ∃ e : A ⊗[k] A, (∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) ∧
      LinearMap.mul' k A e = 1 := by
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton (A ⊗[k] Aᵐᵒᵖ) A 1) := by
    intro a
    refine ⟨a ⊗ₜ[k] (1 : Aᵐᵒᵖ), ?_⟩
    rw [LinearMap.toSpanSingleton_apply, enveloping_tmul_smul]
    simp
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (LinearMap.toSpanSingleton (A ⊗[k] Aᵐᵒᵖ) A 1) LinearMap.id hsurj
  refine ⟨(toEnveloping k A).symm (s 1), ?_, ?_⟩
  · rw [central_iff_enveloping]
    intro w
    have h2 : (w ⊗ₜ[k] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[k] MulOpposite.op w : A ⊗[k] Aᵐᵒᵖ) • (1 : A) =
        0 := by
      have h3 : (w ⊗ₜ[k] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[k] MulOpposite.op w : A ⊗[k] Aᵐᵒᵖ) • (1 : A) =
          (w ⊗ₜ[k] (1 : Aᵐᵒᵖ) : A ⊗[k] Aᵐᵒᵖ) • (1 : A) -
            ((1 : A) ⊗ₜ[k] MulOpposite.op w : A ⊗[k] Aᵐᵒᵖ) • (1 : A) := sub_smul _ _ _
      rw [h3, enveloping_tmul_smul, enveloping_tmul_smul]
      simp
    rw [LinearEquiv.apply_symm_apply, ← smul_eq_mul, ← map_smul, h2, map_zero]
  · have h2 := LinearMap.congr_fun hs 1
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.id_apply] at h2
    rw [← toEnveloping_smul_one, LinearEquiv.apply_symm_apply, h2]

/-- Some central element of `A ⊗ A` has product `1` exactly when `A` is projective as a module
over its enveloping algebra `A ⊗ Aᵐᵒᵖ`. -/
theorem exists_central_iff_projective_enveloping :
    (∃ e : A ⊗[k] A, (∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) ∧
      LinearMap.mul' k A e = 1) ↔ Module.Projective (A ⊗[k] Aᵐᵒᵖ) A :=
  ⟨fun ⟨_, he, h1⟩ => projective_enveloping_of_central he h1,
    exists_central_of_projective_enveloping⟩

end CentralTensor

namespace CentralTensor

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Left multiplication by `a ⊗ 1` in the enveloping algebra. -/
theorem tmul_one_mul_toEnveloping (a : A) (s : A ⊗[k] A) :
    (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * toEnveloping k A s = toEnveloping k A ((a ⊗ₜ[k] (1 : A)) * s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

/-- Left multiplication by `1 ⊗ aᵒᵖ` in the enveloping algebra. -/
theorem one_tmul_op_mul_toEnveloping (a : A) (s : A ⊗[k] A) :
    ((1 : A) ⊗ₜ[k] MulOpposite.op a) * toEnveloping k A s =
      toEnveloping k A (s * ((1 : A) ⊗ₜ[k] a)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]

/-- A module structure of the enveloping algebra on `A` with `(a ⊗ bᵒᵖ) • x = a * x * b` is the
standard one. -/
theorem module_enveloping_eq (m : Module (A ⊗[k] Aᵐᵒᵖ) A)
    (h : ∀ a b x : A, (a ⊗ₜ[k] MulOpposite.op b : A ⊗[k] Aᵐᵒᵖ) • x = a * x * b) :
    m = instModuleTensorProductMop k A := by
  refine Module.ext' _ _ fun t x => ?_
  induction t using TensorProduct.induction_on with
  | zero =>
    exact (zero_smul (A ⊗[k] Aᵐᵒᵖ) x).trans
      (letI := instModuleTensorProductMop k A; (zero_smul (A ⊗[k] Aᵐᵒᵖ) x).symm)
  | tmul a b =>
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    exact (h a b x).trans (enveloping_tmul_smul a (MulOpposite.op b) x).symm
  | add t u ht hu =>
    exact (add_smul t u x).trans ((congrArg₂ (· + ·) ht hu).trans
      (letI := instModuleTensorProductMop k A; (add_smul t u x).symm))

/-- The form of `exists_central_iff_projective_enveloping` for an arbitrary module structure of
the enveloping algebra on `A` with `(a ⊗ bᵒᵖ) • x = a * x * b`. -/
theorem exists_central_iff_projective_of_smul [m : Module (A ⊗[k] Aᵐᵒᵖ) A]
    (h : ∀ a b x : A, (a ⊗ₜ[k] MulOpposite.op b : A ⊗[k] Aᵐᵒᵖ) • x = a * x * b) :
    (∃ e : A ⊗[k] A, (∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) ∧
      LinearMap.mul' k A e = 1) ↔ Module.Projective (A ⊗[k] Aᵐᵒᵖ) A := by
  obtain rfl := module_enveloping_eq m h
  exact exists_central_iff_projective_enveloping

/-- The canonical map from the enveloping algebra to the endomorphisms of `A` sends the image of
`t = ∑ xᵢ ⊗ yᵢ` to `a ↦ ∑ xᵢ * a * yᵢ`. -/
theorem mulLeftRight_toEnveloping (t : A ⊗[k] A) (a : A) :
    AlgHom.mulLeftRight k A (toEnveloping k A t) a = sandwich k a t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- A central tensor `e = ∑ xᵢ ⊗ yᵢ` with `∑ xᵢ * yᵢ = 1` is the same as an element `u` of the
enveloping algebra that is killed by all `w ⊗ 1 - 1 ⊗ wᵒᵖ` and acts on `1` as `1`. -/
theorem exists_central_iff_exists_enveloping :
    (∃ e : A ⊗[k] A, (∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)) ∧
      LinearMap.mul' k A e = 1) ↔
    ∃ u : A ⊗[k] Aᵐᵒᵖ,
      (∀ w : A, (w ⊗ₜ[k] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[k] MulOpposite.op w) * u = 0) ∧
        AlgHom.mulLeftRight k A u 1 = 1 := by
  constructor
  · rintro ⟨e, hc, he⟩
    exact ⟨toEnveloping k A e, (central_iff_enveloping e).1 hc, by
      rw [mulLeftRight_toEnveloping, sandwich_one, he]⟩
  · rintro ⟨u, hu, h1⟩
    refine ⟨(toEnveloping k A).symm u, (central_iff_enveloping _).2 ?_, ?_⟩
    · rwa [LinearEquiv.apply_symm_apply]
    · rw [← sandwich_one, ← mulLeftRight_toEnveloping, LinearEquiv.apply_symm_apply, h1]

end CentralTensor

end Frobenius
