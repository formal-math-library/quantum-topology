import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.Module

/-!
# Bilinear maps with the sign rule

A super vector space is a real vector space with an involution `P`, whose eigenvectors are the
homogeneous vectors.  A sign arises if two of them pass each other.

## Main definitions

* `FurtherNotions.signed P Q f`: the bilinear map `(x, y) ↦ ± f x y`.
* `FurtherNotions.signedTensor P Q f g`: the map `(x ⊗ y, x' ⊗ y') ↦ ± f x x' ⊗ g y y'`.
-/

open TensorProduct

noncomputable section

namespace FurtherNotions

variable {V V₁ V₂ V₃ W W₁ W₂ W₃ Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₁]
  [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup W]
  [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂] [AddCommGroup W₃]
  [Module ℝ W₃] [AddCommGroup Z] [Module ℝ Z]

theorem neg_one_pow_add_two_mul (m n : ℕ) : (-1 : ℤ) ^ (m + 2 * n) = (-1) ^ m := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem map_half_add {P : V →ₗ[ℝ] V} (hP : ∀ x, P (P x) = x) (x : V) :
    P ((2⁻¹ : ℝ) • (x + P x)) = (-1 : ℤ) ^ 0 • (2⁻¹ : ℝ) • (x + P x) := by
  rw [pow_zero, one_smul, map_smul, map_add, hP, add_comm]

theorem map_half_sub {P : V →ₗ[ℝ] V} (hP : ∀ x, P (P x) = x) (x : V) :
    P ((2⁻¹ : ℝ) • (x - P x)) = (-1 : ℤ) ^ 1 • (2⁻¹ : ℝ) • (x - P x) := by
  rw [pow_one, neg_one_smul, map_smul, map_sub, hP, ← smul_neg, neg_sub]

/-- A property of vectors that is additive holds for all vectors if it holds for the homogeneous
ones. -/
theorem induction_homogeneous {P : V →ₗ[ℝ] V} (hP : ∀ x, P (P x) = x) {C : V → Prop}
    (hadd : ∀ x y, C x → C y → C (x + y)) (h : ∀ (p : ℕ) x, P x = (-1 : ℤ) ^ p • x → C x) (x : V) :
    C x := by
  have e : x = (2⁻¹ : ℝ) • (x + P x) + (2⁻¹ : ℝ) • (x - P x) := by module
  exact e ▸ hadd _ _ (h 0 _ (map_half_add hP x)) (h 1 _ (map_half_sub hP x))

/-- The same for the vectors of a tensor product. -/
theorem induction_tmul {P : V →ₗ[ℝ] V} {Q : W →ₗ[ℝ] W} (hP : ∀ x, P (P x) = x)
    (hQ : ∀ y, Q (Q y) = y) {C : V ⊗[ℝ] W → Prop} (hadd : ∀ x y, C x → C y → C (x + y))
    (h : ∀ (p q : ℕ) x y, P x = (-1 : ℤ) ^ p • x → Q y = (-1 : ℤ) ^ q • y → C (x ⊗ₜ y))
    (z : V ⊗[ℝ] W) : C z := by
  induction z with
  | zero => exact tmul_zero (R := ℝ) W (0 : V) ▸ h 0 0 0 0 (by simp) (by simp)
  | tmul x y =>
    refine induction_homogeneous hP (C := fun x => C (x ⊗ₜ y)) (fun x x' hx hx' => ?_)
      (fun p x hx => ?_) x
    · exact add_tmul (R := ℝ) x x' y ▸ hadd _ _ hx hx'
    · refine induction_homogeneous hQ (C := fun y => C (x ⊗ₜ y)) (fun y y' hy hy' => ?_)
        (fun q y hy => h p q x y hx hy) y
      exact tmul_add (R := ℝ) x y y' ▸ hadd _ _ hy hy'
  | add x y hx hy => exact hadd x y hx hy

/-- The bilinear map `f` with the sign for exchanging its arguments. -/
def signed (P : V →ₗ[ℝ] V) (Q : W →ₗ[ℝ] W) (f : V →ₗ[ℝ] W →ₗ[ℝ] Z) : V →ₗ[ℝ] W →ₗ[ℝ] Z :=
  (2⁻¹ : ℝ) • (f + f.compl₂ Q + (f - f.compl₂ Q).comp P)

theorem signed_eq (P : V →ₗ[ℝ] V) (Q : W →ₗ[ℝ] W) (f : V →ₗ[ℝ] W →ₗ[ℝ] Z) (x : V) (y : W) :
    signed P Q f x y = f ((2⁻¹ : ℝ) • (x + P x)) y + f ((2⁻¹ : ℝ) • (x - P x)) (Q y) := by
  simp only [signed, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.compl₂_apply, map_smul, map_add, map_sub]
  module

theorem signed_apply {P : V →ₗ[ℝ] V} {Q : W →ₗ[ℝ] W} {x : V} {y : W} {p q : ℕ}
    (hx : P x = (-1 : ℤ) ^ p • x) (hy : Q y = (-1 : ℤ) ^ q • y) (f : V →ₗ[ℝ] W →ₗ[ℝ] Z) :
    signed P Q f x y = (-1 : ℤ) ^ (p * q) • f x y := by
  rw [signed_eq, hx, hy]
  rcases p.even_or_odd with hp | hp
  · rw [(hp.mul_right q).neg_one_pow, hp.neg_one_pow, one_smul, sub_self, smul_zero, map_zero,
      LinearMap.zero_apply, add_zero, one_smul, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  · rw [hp.neg_one_pow, neg_one_smul, add_neg_cancel, smul_zero, map_zero, LinearMap.zero_apply,
      zero_add, sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, map_zsmul, pow_mul,
      hp.neg_one_pow]

/-- Linear maps that commute with a bilinear map and with the involutions commute with the signed
map. -/
theorem map_signed {V' W' Z' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W']
    [Module ℝ W'] [AddCommGroup Z'] [Module ℝ Z'] {P : V →ₗ[ℝ] V} {Q : W →ₗ[ℝ] W}
    {f : V →ₗ[ℝ] W →ₗ[ℝ] Z} {P' : V' →ₗ[ℝ] V'} {Q' : W' →ₗ[ℝ] W'} {f' : V' →ₗ[ℝ] W' →ₗ[ℝ] Z'}
    {a : Z →ₗ[ℝ] Z'} {b : V →ₗ[ℝ] V'} {c : W →ₗ[ℝ] W'} (h : ∀ x y, a (f x y) = f' (b x) (c y))
    (hP : ∀ x, b (P x) = P' (b x)) (hQ : ∀ y, c (Q y) = Q' (c y)) (x : V) (y : W) :
    a (signed P Q f x y) = signed P' Q' f' (b x) (c y) := by
  simp only [signed_eq, map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, h, hP, hQ]

/-- The tensor product of the bilinear maps `f` and `g`, with the sign for exchanging the second
argument of `f` and the first argument of `g`. -/
def signedTensor (P : V₁ →ₗ[ℝ] V₁) (Q : W₂ →ₗ[ℝ] W₂) (f : V₂ →ₗ[ℝ] V₁ →ₗ[ℝ] V)
    (g : W₂ →ₗ[ℝ] W₁ →ₗ[ℝ] W) : V₂ ⊗[ℝ] W₂ →ₗ[ℝ] V₁ ⊗[ℝ] W₁ →ₗ[ℝ] V ⊗[ℝ] W :=
  (2⁻¹ : ℝ) • (map₂ f g + map₂ f (g.comp Q) + map₂ (f.compl₂ P) g - map₂ (f.compl₂ P) (g.comp Q))

variable {P : V₁ →ₗ[ℝ] V₁} {Q : W₂ →ₗ[ℝ] W₂} {f : V₂ →ₗ[ℝ] V₁ →ₗ[ℝ] V}
  {g : W₂ →ₗ[ℝ] W₁ →ₗ[ℝ] W}

theorem signedTensor_tmul {p q : ℕ} {x₁ : V₁} {y₂ : W₂} (hx : P x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : Q y₂ = (-1 : ℤ) ^ q • y₂) (x₂ : V₂) (y₁ : W₁) :
    signedTensor P Q f g (x₂ ⊗ₜ y₂) (x₁ ⊗ₜ y₁) = (-1 : ℤ) ^ (p * q) • f x₂ x₁ ⊗ₜ[ℝ] g y₂ y₁ := by
  simp only [signedTensor, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    map₂_apply_tmul, map_tmul, LinearMap.comp_apply, LinearMap.compl₂_apply, hx, hy]
  rcases p.even_or_odd with hp | hp
  · rw [(hp.mul_right q).neg_one_pow, hp.neg_one_pow, one_smul, one_smul]
    module
  · simp only [pow_mul, hp.neg_one_pow, neg_one_smul, map_neg, neg_tmul, map_zsmul,
      LinearMap.smul_apply, tmul_smul]
    module

theorem signedTensor_tmul_left {y₂ : W₂} (hy : Q y₂ = y₂) (x₂ : V₂) (z : V₁ ⊗[ℝ] W₁) :
    signedTensor P Q f g (x₂ ⊗ₜ y₂) z = map (f x₂) (g y₂) z := by
  simp only [signedTensor, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    map₂_apply_tmul, LinearMap.comp_apply, hy]
  module

theorem signedTensor_tmul_right {x₁ : V₁} (hx : P x₁ = x₁) (z : V₂ ⊗[ℝ] W₂) (y₁ : W₁) :
    signedTensor P Q f g z (x₁ ⊗ₜ y₁) = map (f.flip x₁) (g.flip y₁) z := by
  induction z with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul x₂ y₂ =>
    simp only [signedTensor, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      map₂_apply_tmul, map_tmul, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.flip_apply,
      hx]
    module
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']

/-- A property of the vectors in a product of four spaces that is additive holds for all of them if
it holds for products of vectors of which those in the middle are homogeneous. -/
theorem induction_middle (hP : ∀ x, P (P x) = x) (hQ : ∀ y, Q (Q y) = y)
    {C : (V₂ ⊗[ℝ] V₁) ⊗[ℝ] (W₂ ⊗[ℝ] W₁) → Prop} (hadd : ∀ x y, C x → C y → C (x + y))
    (h : ∀ (p q : ℕ) x₂ x₁ y₂ y₁, P x₁ = (-1 : ℤ) ^ p • x₁ → Q y₂ = (-1 : ℤ) ^ q • y₂ →
      C ((x₂ ⊗ₜ x₁) ⊗ₜ (y₂ ⊗ₜ y₁))) (z : (V₂ ⊗[ℝ] V₁) ⊗[ℝ] (W₂ ⊗[ℝ] W₁)) : C z := by
  have h₀ : C 0 := by
    have := h 0 0 0 0 0 0 (by simp) (by simp)
    rwa [tmul_zero, zero_tmul] at this
  induction z with
  | zero => exact h₀
  | add x y hx hy => exact hadd x y hx hy
  | tmul z w =>
    induction z with
    | zero => rwa [zero_tmul]
    | add x y hx hy => exact add_tmul (R := ℝ) x y w ▸ hadd _ _ hx hy
    | tmul x₂ x₁ =>
      induction w with
      | zero => rwa [tmul_zero]
      | add x y hx hy => exact tmul_add (R := ℝ) (x₂ ⊗ₜ[ℝ] x₁) x y ▸ hadd _ _ hx hy
      | tmul y₂ y₁ =>
        refine induction_homogeneous hP (C := fun x => C ((x₂ ⊗ₜ x) ⊗ₜ (y₂ ⊗ₜ y₁)))
          (fun x x' hx hx' => ?_) (fun p x₁ hx => ?_) x₁
        · rw [tmul_add, add_tmul]
          exact hadd _ _ hx hx'
        refine induction_homogeneous hQ (C := fun y => C ((x₂ ⊗ₜ x₁) ⊗ₜ (y ⊗ₜ y₁)))
          (fun y y' hy hy' => ?_) (fun q y₂ hy => h p q x₂ x₁ y₂ y₁ hx hy) y₂
        rw [add_tmul, tmul_add]
        exact hadd _ _ hy hy'

variable (P Q V₂ W₁) in
/-- The exchange of the factors in the middle of a product of four, with the sign rule. -/
def signedExchange : (V₂ ⊗[ℝ] V₁) ⊗[ℝ] (W₂ ⊗[ℝ] W₁) →ₗ[ℝ] (V₂ ⊗[ℝ] W₂) ⊗[ℝ] (V₁ ⊗[ℝ] W₁) :=
  lift (signedTensor Q P (mk ℝ V₂ W₂) (mk ℝ V₁ W₁))

theorem signedExchange_tmul {p q : ℕ} {x₁ : V₁} {y₂ : W₂} (hx : P x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : Q y₂ = (-1 : ℤ) ^ q • y₂) (x₂ : V₂) (y₁ : W₁) :
    signedExchange V₂ W₁ P Q ((x₂ ⊗ₜ x₁) ⊗ₜ (y₂ ⊗ₜ y₁)) =
      (-1 : ℤ) ^ (q * p) • (x₂ ⊗ₜ[ℝ] y₂) ⊗ₜ[ℝ] (x₁ ⊗ₜ[ℝ] y₁) :=
  signedTensor_tmul hy hx x₂ y₁

theorem lift_signedTensor (hP : ∀ x, P (P x) = x) (hQ : ∀ y, Q (Q y) = y)
    (z : (V₂ ⊗[ℝ] V₁) ⊗[ℝ] (W₂ ⊗[ℝ] W₁)) : lift (signedTensor P Q f g)
      (signedExchange V₂ W₁ P Q z) = map (lift f) (lift g) z := by
  refine induction_middle hP hQ (C := fun z => lift (signedTensor P Q f g)
    (signedExchange V₂ W₁ P Q z) = map (lift f) (lift g) z)
    (fun x y hx hy => by simp only [map_add, hx, hy]) (fun p q x₂ x₁ y₂ y₁ hx hy => ?_) z
  rw [signedExchange_tmul hx hy, map_zsmul, lift.tmul, signedTensor_tmul hx hy, smul_smul,
    mul_comm q, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rfl

theorem surjective_signedExchange (hP : ∀ x, P (P x) = x) (hQ : ∀ y, Q (Q y) = y) :
    Function.Surjective (signedExchange V₂ W₁ P Q) := by
  refine induction_middle hQ hP (fun x y ⟨x', hx⟩ ⟨y', hy⟩ => ⟨x' + y', by rw [map_add, hx, hy]⟩)
    fun p q x₂ y₂ x₁ y₁ hy hx => ⟨(-1 : ℤ) ^ (p * q) • (x₂ ⊗ₜ x₁) ⊗ₜ (y₂ ⊗ₜ y₁), ?_⟩
  rw [map_zsmul, signedExchange_tmul hx hy, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

section Kernel

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  {R : A →ₗ[ℝ] A} {R' : B →ₗ[ℝ] B} {r : V₂ →ₗ[ℝ] A →ₗ[ℝ] V₂} {l : A →ₗ[ℝ] V₁ →ₗ[ℝ] V₁}
  {r' : W₂ →ₗ[ℝ] B →ₗ[ℝ] W₂} {l' : B →ₗ[ℝ] W₁ →ₗ[ℝ] W₁} {e : A} {e' : B}

/-- If the kernels of two products are generated by the ways to move elements of algebras from one
factor to the other, then so is the kernel of their tensor product. -/
theorem ker_signedTensor (hP : ∀ x, P (P x) = x) (hQ : ∀ y, Q (Q y) = y) (hR' : ∀ b, R' (R' b) = b)
    (hR : ∀ a, R (R a) = a)
    (hr' : ∀ (p q : ℕ) y b, Q y = (-1 : ℤ) ^ p • y → R' b = (-1 : ℤ) ^ q • b →
      Q (r' y b) = (-1 : ℤ) ^ (p + q) • r' y b)
    (hl : ∀ (p q : ℕ) a x, R a = (-1 : ℤ) ^ p • a → P x = (-1 : ℤ) ^ q • x →
      P (l a x) = (-1 : ℤ) ^ (p + q) • l a x)
    (he : R e = e) (he' : R' e' = e') (h₂ : ∀ x, r x e = x) (h₁ : ∀ x, l e x = x)
    (h₂' : ∀ y, r' y e' = y) (h₁' : ∀ y, l' e' y = y) (hf : Function.Surjective (lift f))
    (hg : Function.Surjective (lift g))
    (hk : LinearMap.ker (lift f) ≤
      Submodule.span ℝ {z | ∃ x a y, z = r x a ⊗ₜ[ℝ] y - x ⊗ₜ[ℝ] l a y})
    (hk' : LinearMap.ker (lift g) ≤
      Submodule.span ℝ {z | ∃ x a y, z = r' x a ⊗ₜ[ℝ] y - x ⊗ₜ[ℝ] l' a y}) :
    LinearMap.ker (lift (signedTensor P Q f g)) ≤ Submodule.span ℝ {z | ∃ x a y,
      z = signedTensor R Q r r' x a ⊗ₜ[ℝ] y - x ⊗ₜ[ℝ] signedTensor P R' l l' a y} := by
  set C := Submodule.span ℝ {z | ∃ x a y,
      z = signedTensor R Q r r' x a ⊗ₜ[ℝ] y - x ⊗ₜ[ℝ] signedTensor P R' l l' a y}
  have hC x a y : C.mkQ (signedTensor R Q r r' x a ⊗ₜ[ℝ] y) =
      C.mkQ (x ⊗ₜ[ℝ] signedTensor P R' l l' a y) :=
    (Submodule.Quotient.eq C).2 (Submodule.subset_span ⟨x, a, y, rfl⟩)
  let E := C.mkQ.comp (signedExchange V₂ W₁ P Q)
  have hE {p q : ℕ} {x₁ y₂} (hx : P x₁ = (-1 : ℤ) ^ p • x₁) (hy : Q y₂ = (-1 : ℤ) ^ q • y₂) x₂ y₁ :
      E ((x₂ ⊗ₜ x₁) ⊗ₜ (y₂ ⊗ₜ y₁)) = (-1 : ℤ) ^ (q * p) • C.mkQ ((x₂ ⊗ₜ y₂) ⊗ₜ (x₁ ⊗ₜ y₁)) :=
    (congrArg C.mkQ (signedExchange_tmul hx hy x₂ y₁)).trans (map_zsmul _ _ _)
  have h₁ x₂ x₁ y₂ b y₁ : E ((x₂ ⊗ₜ x₁) ⊗ₜ (r' y₂ b ⊗ₜ y₁)) =
      E ((x₂ ⊗ₜ x₁) ⊗ₜ (y₂ ⊗ₜ l' b y₁)) := by
    induction x₁ using induction_homogeneous hP with
    | hadd x x' hx hx' => simp only [tmul_add, add_tmul, map_add, hx, hx']
    | h p x₁ hx₁ =>
    induction y₂ using induction_homogeneous hQ with
    | hadd x x' hx hx' => simp only [tmul_add, add_tmul, map_add, LinearMap.add_apply, hx, hx']
    | h q y₂ hy₂ =>
    induction b using induction_homogeneous hR' with
    | hadd x x' hx hx' => simp only [tmul_add, add_tmul, map_add, LinearMap.add_apply, hx, hx']
    | h c b hb =>
    have h := hC (x₂ ⊗ₜ y₂) (e ⊗ₜ b) (x₁ ⊗ₜ y₁)
    rw [signedTensor_tmul_right he, map_tmul, LinearMap.flip_apply, LinearMap.flip_apply, h₂,
      signedTensor_tmul hx₁ hb, h₁, tmul_smul] at h
    rw [hE hx₁ (hr' _ _ _ _ hy₂ hb), hE hx₁ hy₂, h.trans (map_zsmul C.mkQ _ _), smul_smul,
      ← pow_add, show (q + c) * p + p * c = q * p + 2 * (p * c) by ring, neg_one_pow_add_two_mul]
  have h₂ x₂ a x₁ y₂ y₁ : E ((r x₂ a ⊗ₜ x₁) ⊗ₜ (y₂ ⊗ₜ y₁)) =
      E ((x₂ ⊗ₜ l a x₁) ⊗ₜ (y₂ ⊗ₜ y₁)) := by
    induction x₁ using induction_homogeneous hP with
    | hadd x x' hx hx' => simp only [tmul_add, add_tmul, map_add, hx, hx']
    | h p x₁ hx₁ =>
    induction y₂ using induction_homogeneous hQ with
    | hadd x x' hx hx' => simp only [tmul_add, add_tmul, map_add, hx, hx']
    | h q y₂ hy₂ =>
    induction a using induction_homogeneous hR with
    | hadd x x' hx hx' => simp only [tmul_add, add_tmul, map_add, LinearMap.add_apply, hx, hx']
    | h c a ha =>
    have h := hC (x₂ ⊗ₜ y₂) (a ⊗ₜ e') (x₁ ⊗ₜ y₁)
    rw [signedTensor_tmul_left he', map_tmul, h₁', signedTensor_tmul ha hy₂, h₂', ← smul_tmul'] at h
    rw [hE hx₁ hy₂, hE (hl _ _ _ _ ha hx₁) hy₂, ← (map_zsmul C.mkQ _ _).symm.trans h, smul_smul,
      ← pow_add, show q * (c + p) + c * q = q * p + 2 * (q * c) by ring, neg_one_pow_add_two_mul]
  intro z hz
  obtain ⟨w, rfl⟩ := surjective_signedExchange hP hQ z
  have hw : w ∈ LinearMap.ker (map (lift f) (lift g)) := (lift_signedTensor hP hQ w).symm.trans hz
  rw [map_ker (LinearMap.exact_subtype_ker_map _) hf (LinearMap.exact_subtype_ker_map _) hg] at hw
  refine (Submodule.Quotient.mk_eq_zero C).1 ((sup_le ?_ ?_ : _ ≤ LinearMap.ker E) hw)
  · rw [LinearMap.range_le_ker_iff]
    refine TensorProduct.ext' fun z k => ?_
    have h : k.1 ∈ LinearMap.ker (E.comp (mk ℝ _ _ z)) := by
      refine (hk'.trans (Submodule.span_le.2 ?_)) k.2
      rintro _ ⟨x, b, y, rfl⟩
      refine (map_sub (E.comp (mk ℝ _ _ z)) _ _).trans (sub_eq_zero.2 ?_)
      induction z with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_apply]
      | tmul x₂ x₁ => exact h₁ x₂ x₁ x b y
      | add z z' hz hz' =>
        simp only [map_add, LinearMap.comp_add, LinearMap.add_apply, hz, hz']
    exact h
  · rw [LinearMap.range_le_ker_iff]
    refine TensorProduct.ext' fun k z => ?_
    have h : k.1 ∈ LinearMap.ker (E.comp ((mk ℝ _ _).flip z)) := by
      refine (hk.trans (Submodule.span_le.2 ?_)) k.2
      rintro _ ⟨x, a, y, rfl⟩
      refine (map_sub (E.comp ((mk ℝ _ _).flip z)) _ _).trans (sub_eq_zero.2 ?_)
      induction z with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_apply]
      | tmul y₂ y₁ => exact h₂ x a y y₂ y₁
      | add z z' hz hz' =>
        simp only [map_add, LinearMap.comp_add, LinearMap.add_apply, hz, hz']
    exact h

end Kernel

/-- Linear maps that commute with bilinear maps and involutions commute with their tensor
product. -/
theorem map_signedTensor {V' V₁' V₂' W' W₁' W₂' : Type*} [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup V₁'] [Module ℝ V₁'] [AddCommGroup V₂'] [Module ℝ V₂'] [AddCommGroup W']
    [Module ℝ W'] [AddCommGroup W₁'] [Module ℝ W₁'] [AddCommGroup W₂'] [Module ℝ W₂']
    {P' : V₁' →ₗ[ℝ] V₁'} {Q' : W₂' →ₗ[ℝ] W₂'} {f' : V₂' →ₗ[ℝ] V₁' →ₗ[ℝ] V'}
    {g' : W₂' →ₗ[ℝ] W₁' →ₗ[ℝ] W'} {a : V →ₗ[ℝ] V'} {a₁ : V₁ →ₗ[ℝ] V₁'} {a₂ : V₂ →ₗ[ℝ] V₂'}
    {b : W →ₗ[ℝ] W'} {b₁ : W₁ →ₗ[ℝ] W₁'} {b₂ : W₂ →ₗ[ℝ] W₂'}
    (ha : ∀ x y, a (f x y) = f' (a₂ x) (a₁ y)) (hb : ∀ x y, b (g x y) = g' (b₂ x) (b₁ y))
    (hP : ∀ x, a₁ (P x) = P' (a₁ x)) (hQ : ∀ y, b₂ (Q y) = Q' (b₂ y)) (z : V₂ ⊗[ℝ] W₂)
    (w : V₁ ⊗[ℝ] W₁) : map a b (signedTensor P Q f g z w) =
      signedTensor P' Q' f' g' (map a₂ b₂ z) (map a₁ b₁ w) := by
  induction z with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul x₂ y₂ =>
    induction w with
    | zero => simp only [map_zero]
    | tmul x₁ y₁ =>
      simp only [signedTensor, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        map₂_apply_tmul, map_tmul, LinearMap.comp_apply, LinearMap.compl₂_apply, map_smul, map_add,
        map_sub, ha, hb, hP, hQ]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']

end FurtherNotions

end
