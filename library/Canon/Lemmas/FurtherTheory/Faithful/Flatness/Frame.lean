/-
Symplectic forms and coordinates in a ring with commuting derivations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Coordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symplectic forms and coordinates in a ring with commuting derivations

Locally the functions on a manifold are a ring with commuting derivations `d j`, the derivatives in
the directions of a frame.  A nondegenerate two-form `-dϑ` gives a Poisson bracket, and elements
with independent differentials give another frame of commuting derivations.

## Main definitions

* `FurtherTheory.Faithful.SymplecticFrame`: a nondegenerate two-form `-dϑ`.
* `FurtherTheory.Faithful.SymplecticFrame.poisson`: the Poisson bracket.
* `FurtherTheory.Faithful.dualDerivation`: the frame of a system of coordinates.
* `FurtherTheory.Faithful.KaehlerFrame`: holomorphic coordinates; the form has type `(1, 1)`.

## Main results

* `FurtherTheory.Faithful.SymplecticFrame.poisson_jacobi`: the Jacobi identity.
* `FurtherTheory.Faithful.dualDerivation_comm`: the derivations of a system of coordinates commute.
* `FurtherTheory.Faithful.KaehlerFrame.toHolomorphicCoordinates`: the holomorphic coordinates with
  their bracket.
-/

namespace FurtherTheory.Faithful

open Finset Matrix

variable {𝕜 A κ ι : Type*} [CommRing 𝕜] [CommRing A] [Algebra 𝕜 A] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

variable (𝕜 A κ) in
/-- A nondegenerate two-form `-dϑ` in a frame of commuting derivations. -/
structure SymplecticFrame where
  /-- The derivations of the frame. -/
  d : κ → Derivation 𝕜 A A
  /-- The coefficients of the one-form `ϑ`. -/
  pot : κ → A
  /-- The inverse of the matrix of the two-form. -/
  inv : Matrix κ κ A
  d_comm : ∀ j k f, d j (d k f) = d k (d j f)
  mul_inv : Matrix.of (fun j k => d k (pot j) - d j (pot k)) * inv = 1

namespace SymplecticFrame

variable (S : SymplecticFrame 𝕜 A κ)

/-- The coefficients of the two-form. -/
def form : Matrix κ κ A :=
  Matrix.of fun j k => S.d k (S.pot j) - S.d j (S.pot k)

theorem form_apply (j k : κ) : S.form j k = S.d k (S.pot j) - S.d j (S.pot k) := rfl

theorem form_skew (j k : κ) : S.form j k = -S.form k j := by
  rw [form_apply, form_apply, neg_sub]

theorem form_mul_inv : S.form * S.inv = 1 := S.mul_inv

/-- The two-form is closed. -/
theorem closed (i j k : κ) :
    S.d i (S.form j k) + S.d j (S.form k i) + S.d k (S.form i j) = 0 := by
  simp only [form_apply, map_sub]
  rw [S.d_comm i k, S.d_comm i j, S.d_comm j k]
  ring

theorem inv_mul_form : S.inv * S.form = 1 :=
  mul_eq_one_comm.1 S.form_mul_inv

theorem inv_skew (j k : κ) : S.inv j k = -S.inv k j := by
  have h : S.formᵀ = -S.form := Matrix.ext fun j k => S.form_skew k j
  have h1 := congrArg Matrix.transpose S.form_mul_inv
  rw [Matrix.transpose_mul, Matrix.transpose_one, h, mul_neg, ← neg_mul] at h1
  have h2 : -S.invᵀ = S.inv := by
    rw [← mul_one (-S.invᵀ), ← S.form_mul_inv, ← mul_assoc, h1, one_mul]
  exact (congrFun (congrFun h2 j) k).symm

/-- The Poisson bracket. -/
def poisson : A →ₗ[𝕜] A →ₗ[𝕜] A :=
  LinearMap.mk₂ 𝕜 (fun f h => ∑ i, ∑ j, S.inv i j * S.d i f * S.d j h)
    (fun f f' h => by simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c f h => by
      simp only [Derivation.map_smul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum])
    (fun f h h' => by simp only [map_add, mul_add, Finset.sum_add_distrib])
    (fun c f h => by simp only [Derivation.map_smul, mul_smul_comm, Finset.smul_sum])

theorem poisson_apply (f h : A) : S.poisson f h = ∑ i, ∑ j, S.inv i j * S.d i f * S.d j h := rfl

/-- The Poisson bracket is skew. -/
theorem poisson_swap (f h : A) : S.poisson f h = -S.poisson h f := by
  rw [poisson_apply, poisson_apply, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.inv_skew j i]
  ring

/-- The derivative of the inverse matrix. -/
theorem derivation_inv (δ : Derivation 𝕜 A A) (i j : κ) :
    δ (S.inv i j) = -∑ a, ∑ b, S.inv i a * δ (S.form a b) * S.inv b j := by
  have h : ∀ a, ∑ b, S.form a b * δ (S.inv b j) = -∑ b, δ (S.form a b) * S.inv b j := fun a => by
    have h1 := congrArg δ (congrFun (congrFun S.form_mul_inv a) j)
    rw [Matrix.mul_apply, map_sum, Matrix.one_apply, apply_ite δ, Derivation.map_one_eq_zero,
      map_zero, ite_self] at h1
    rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib, ← h1]
    exact Finset.sum_congr rfl fun b _ => by
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
  have h2 : ∀ b, ∑ a, S.inv i a * S.form a b = if i = b then 1 else 0 := fun b => by
    rw [← Matrix.mul_apply, S.inv_mul_form, Matrix.one_apply]
  calc δ (S.inv i j) = ∑ b, (∑ a, S.inv i a * S.form a b) * δ (S.inv b j) := by simp [h2]
    _ = ∑ a, S.inv i a * ∑ b, S.form a b * δ (S.inv b j) := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by simp only [h, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]

/-- The bracket of the inverse matrix with itself vanishes. -/
theorem inv_cyclic (i j k : κ) :
    ∑ l, (S.inv i l * S.d l (S.inv j k) + S.inv j l * S.d l (S.inv k i) +
      S.inv k l * S.d l (S.inv i j)) = 0 := by
  have h : ∀ i j k, ∑ l, S.inv i l * S.d l (S.inv j k) =
      ∑ l, ∑ a, ∑ b, S.inv i l * S.inv j a * S.inv k b * S.d l (S.form a b) := fun i j k => by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [S.derivation_inv, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [S.inv_skew b k]
    ring
  have hc : ∀ F : κ → κ → κ → A, ∑ l, ∑ a, ∑ b, F l a b = ∑ l, ∑ a, ∑ b, F a b l := fun F =>
    (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm
  have hc' : ∀ F : κ → κ → κ → A, ∑ l, ∑ a, ∑ b, F l a b = ∑ l, ∑ a, ∑ b, F b l a := fun F =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h, h, h,
    hc fun l a b => S.inv j l * S.inv k a * S.inv i b * S.d l (S.form a b),
    hc' fun l a b => S.inv k l * S.inv i a * S.inv j b * S.d l (S.form a b),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  linear_combination S.inv i l * S.inv j a * S.inv k b * S.closed l a b

/-- The Jacobi identity. -/
theorem poisson_jacobi (f h l : A) : S.poisson f (S.poisson h l) =
    S.poisson (S.poisson f h) l + S.poisson h (S.poisson f l) := by
  let a : A → A → A → A := fun f h l => ∑ i, ∑ p, ∑ q,
    S.d i f * S.d p h * S.d q l * ∑ j, S.inv i j * S.d j (S.inv p q)
  let b : A → A → A → A := fun f h l => ∑ i, ∑ j, ∑ p, ∑ q,
    S.d i f * S.inv i j * S.d j (S.d p h) * S.inv p q * S.d q l
  have hb : ∀ f h l, b f h l = b l h f := fun f h l => by
    have h4 : ∀ F : κ → κ → κ → κ → A, ∑ i, ∑ j, ∑ p, ∑ q, F i j p q =
        ∑ i, ∑ j, ∑ p, ∑ q, F q p j i := fun F => by
      calc _ = ∑ j, ∑ i, ∑ q, ∑ p, F i j p q := Finset.sum_comm.trans
            (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm)
        _ = ∑ j, ∑ q, ∑ p, ∑ i, F i j p q := Finset.sum_congr rfl fun j _ =>
            Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_comm)
    simp only [b]
    rw [h4]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [S.inv_skew q p, S.inv_skew j i, S.d_comm p j]
    ring
  have key : ∀ f h l, S.poisson f (S.poisson h l) = a f h l + b f h l - b h l f := fun f h l => by
    rw [hb h l f]
    have hc : b f l h = ∑ i, ∑ j, ∑ p, ∑ q,
        S.d i f * S.inv i j * S.d j (S.d q l) * S.inv q p * S.d p h := by
      simp only [b]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have ha : a f h l = ∑ i, ∑ j, ∑ p, ∑ q,
        S.d i f * S.d p h * S.d q l * (S.inv i j * S.d j (S.inv p q)) := by
      simp only [a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc _ = ∑ p, ∑ j, ∑ q, S.d i f * S.d p h * S.d q l * (S.inv i j * S.d j (S.inv p q)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hc, ha, poisson_apply]
    simp only [b, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, poisson_apply, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [S.inv_skew q p]
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have ha : a f h l + a h l f + a l f h = 0 := by
    have h1 : a h l f = ∑ i, ∑ p, ∑ q,
        S.d i f * S.d p h * S.d q l * ∑ j, S.inv p j * S.d j (S.inv q i) := by
      simp only [a]
      calc _ = ∑ p, ∑ i, ∑ q, S.d p h * S.d q l * S.d i f * ∑ j, S.inv p j * S.d j (S.inv q i) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
            fun p _ => Finset.sum_congr rfl fun q _ => by ring)
    have h2 : a l f h = ∑ i, ∑ p, ∑ q,
        S.d i f * S.d p h * S.d q l * ∑ j, S.inv q j * S.d j (S.inv i p) := by
      simp only [a]
      calc _ = ∑ i, ∑ q, ∑ p, S.d q l * S.d i f * S.d p h * ∑ j, S.inv q j * S.d j (S.inv i p) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl
            fun p _ => Finset.sum_congr rfl fun q _ => by ring)
    rw [h1, h2]
    simp only [a, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero
      fun q _ => ?_
    rw [S.inv_cyclic, mul_zero]
  rw [S.poisson_swap (S.poisson f h), S.poisson_swap f l, map_neg, key, key, key]
  linear_combination ha

end SymplecticFrame

section Dual

variable {d : κ → Derivation 𝕜 A A} {w : ι → A} {L : Matrix ι κ A}

variable (d L) in
/-- The combinations of the derivations of a frame with the coefficients `L`. -/
def dualDerivation (p : ι) : Derivation 𝕜 A A :=
  ∑ j, L p j • d j

omit [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem dualDerivation_apply (p : ι) (f : A) : dualDerivation d L p f = ∑ j, L p j * d j f := by
  rw [dualDerivation, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

variable (hL : L * Matrix.of (fun j q => d j (w q)) = 1)

omit [DecidableEq κ] [Fintype ι] in
include hL in
/-- The derivations are dual to the coordinates. -/
theorem dualDerivation_coord (p q : ι) : dualDerivation d L p (w q) = if p = q then 1 else 0 := by
  rw [dualDerivation_apply, ← Matrix.one_apply, ← hL, Matrix.mul_apply]
  rfl

variable (hL' : Matrix.of (fun j q => d j (w q)) * L = 1)

omit [DecidableEq ι] in
include hL' in
/-- The derivations of the frame in terms of those of the coordinates. -/
theorem sum_mul_dualDerivation (j : κ) (f : A) :
    ∑ p, d j (w p) * dualDerivation d L p f = d j f := by
  have h : ∀ k, ∑ p, d j (w p) * L p k = if j = k then 1 else 0 := fun k => by
    rw [← Matrix.one_apply, ← hL', Matrix.mul_apply]
    rfl
  simp only [dualDerivation_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

variable (hd : ∀ j k f, d j (d k f) = d k (d j f))

include hL hL' hd in
/-- The coefficients of the derivations are closed. -/
theorem dualDerivation_coeff (p q : ι) (k : κ) :
    dualDerivation d L p (L q k) = dualDerivation d L q (L p k) := by
  have h1 : ∀ p q r, ∑ k, dualDerivation d L p (L q k) * d k (w r) =
      -∑ k, ∑ j, L q k * L p j * d j (d k (w r)) := fun p q r => by
    have h2 := congrArg (dualDerivation d L p) (dualDerivation_coord hL q r)
    rw [dualDerivation_apply q, map_sum, apply_ite (dualDerivation d L p),
      Derivation.map_one_eq_zero, map_zero, ite_self] at h2
    rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib, ← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, dualDerivation_apply p (d k (w r)), smul_eq_mul, smul_eq_mul,
      Finset.mul_sum]
    simp only [mul_assoc]
    ring
  have h3 : ∀ r, ∑ k, (dualDerivation d L p (L q k) - dualDerivation d L q (L p k)) * d k (w r) =
      0 := fun r => by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h1, h1, Finset.sum_comm, neg_sub_neg, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hd, mul_comm (L p _)]
  have h4 : ∀ j, ∑ r, d j (w r) * L r k = if j = k then 1 else 0 := fun j => by
    rw [← Matrix.one_apply, ← hL', Matrix.mul_apply]
    rfl
  rw [← sub_eq_zero]
  calc dualDerivation d L p (L q k) - dualDerivation d L q (L p k) =
      ∑ j, (dualDerivation d L p (L q j) - dualDerivation d L q (L p j)) *
        ∑ r, d j (w r) * L r k := by simp [h4]
    _ = ∑ r, (∑ j, (dualDerivation d L p (L q j) - dualDerivation d L q (L p j)) * d j (w r)) *
        L r k := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp only [h3, zero_mul, Finset.sum_const_zero]

include hL hL' hd in
/-- The derivations of a system of coordinates commute. -/
theorem dualDerivation_comm (p q : ι) (f : A) :
    dualDerivation d L p (dualDerivation d L q f) =
      dualDerivation d L q (dualDerivation d L p f) := by
  have h : ∀ p q, dualDerivation d L p (dualDerivation d L q f) =
      ∑ k, dualDerivation d L p (L q k) * d k f + ∑ k, ∑ j, L q k * L p j * d j (d k f) :=
    fun p q => by
      rw [dualDerivation_apply q, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, dualDerivation_apply p (d k f), smul_eq_mul, smul_eq_mul,
        Finset.mul_sum]
      simp only [mul_assoc]
      ring
  rw [h, h]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [dualDerivation_coeff hL hL' hd]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
      rw [hd, mul_comm (L q _)]

include hL hL' hd in
/-- The differential of a one-form in coordinates. -/
theorem dualDerivation_mulVec_sub {ϑ : κ → A} {W : Matrix κ κ A}
    (hW : ∀ j k, d j (ϑ k) - d k (ϑ j) = W j k) (p q : ι) :
    dualDerivation d L p ((L *ᵥ ϑ) q) - dualDerivation d L q ((L *ᵥ ϑ) p) =
      (L * W * Lᵀ) p q := by
  have h : ∀ p q, dualDerivation d L p ((L *ᵥ ϑ) q) =
      ∑ k, dualDerivation d L p (L q k) * ϑ k + ∑ k, ∑ j, L p j * d j (ϑ k) * L q k :=
    fun p q => by
      rw [Matrix.mulVec, dotProduct, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, dualDerivation_apply p (ϑ k), smul_eq_mul, smul_eq_mul,
        Finset.mul_sum, add_comm, mul_comm (ϑ k)]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h, h, Finset.sum_congr rfl fun k _ => by rw [dualDerivation_coeff hL hL' hd p q k],
    add_sub_add_left_eq_sub, Finset.sum_comm (f := fun k j => L q j * _ * _),
    ← Finset.sum_sub_distrib]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, ← hW]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end Dual

namespace SymplecticFrame

variable (S : SymplecticFrame 𝕜 A κ) {w : ι → A} {L : Matrix ι κ A}

omit [DecidableEq ι] in
/-- The Poisson bracket in coordinates. -/
theorem poisson_eq_sum (hL' : Matrix.of (fun j q => S.d j (w q)) * L = 1) (f h : A) :
    S.poisson f h = ∑ p, S.poisson f (w p) * dualDerivation S.d L p h := by
  simp only [poisson_apply, Finset.sum_mul]
  calc _ = ∑ i, ∑ j, ∑ p, S.inv i j * S.d i f * S.d j (w p) * dualDerivation S.d L p h :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [← sum_mul_dualDerivation hL' j h, Finset.mul_sum]
          simp only [mul_assoc]
    _ = ∑ i, ∑ p, ∑ j, S.inv i j * S.d i f * S.d j (w p) * dualDerivation S.d L p h :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Two functions whose differentials are eigenvectors of an endomorphism that preserves the form
have bracket zero, if the product of the eigenvalues is `-1`. -/
theorem poisson_eq_zero [Invertible (2 : 𝕜)] {J : Matrix κ κ A} (hJ : J * S.form * Jᵀ = S.form)
    {f h : A} {r s : 𝕜} (hrs : r * s = -1) (hf : ∀ j, ∑ k, J j k * S.d k f = r • S.d j f)
    (hh : ∀ j, ∑ k, J j k * S.d k h = s • S.d j h) : S.poisson f h = 0 := by
  have h1 : Jᵀ * S.inv * J = S.inv := by
    have h2 : J * (S.form * Jᵀ * S.inv) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, S.form_mul_inv]
    have h3 := mul_eq_one_comm.1 h2
    calc Jᵀ * S.inv * J = S.inv * S.form * (Jᵀ * S.inv * J) := by rw [S.inv_mul_form, one_mul]
      _ = S.inv * (S.form * Jᵀ * S.inv * J) := by simp only [Matrix.mul_assoc]
      _ = S.inv := by rw [h3, mul_one]
  have h2 : ∀ f h, S.poisson f h = (fun j => S.d j f) ⬝ᵥ S.inv *ᵥ fun j => S.d j h :=
    fun f h => by
      simp only [poisson_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hf' : J *ᵥ (fun j => S.d j f) = r • fun j => S.d j f := funext hf
  have hh' : J *ᵥ (fun j => S.d j h) = s • fun j => S.d j h := funext hh
  have h3 : S.poisson f h = -S.poisson f h := by
    conv_lhs => rw [h2, ← h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh',
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hf', smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_smul, hrs, ← h2, neg_one_smul]
  have h4 : (2 : 𝕜) • S.poisson f h = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h3
  rw [← one_smul 𝕜 (S.poisson f h), ← invOf_mul_self (2 : 𝕜), mul_smul, h4, smul_zero]

end SymplecticFrame

variable (𝕜 A κ ι) in
/-- Coordinates `z` with conjugates `zbar`, holomorphic for a family of complex structures for which
a symplectic form has type `(1, 1)`. -/
structure KaehlerFrame extends SymplecticFrame 𝕜 A κ where
  /-- The holomorphic coordinates. -/
  z : ι → A
  /-- The conjugate coordinates. -/
  zbar : ι → A
  /-- The coefficients of the coordinate derivations. -/
  dual : Matrix (ι ⊕ ι) κ A
  dual_mul : dual * Matrix.of (fun j q => d j (Sum.elim z zbar q)) = 1
  mul_dual : Matrix.of (fun j q => d j (Sum.elim z zbar q)) * dual = 1
  poisson_z : ∀ a b, toSymplecticFrame.poisson (z a) (z b) = 0
  poisson_zbar : ∀ a b, toSymplecticFrame.poisson (zbar a) (zbar b) = 0

namespace KaehlerFrame

variable (K : KaehlerFrame 𝕜 A κ ι)

/-- The derivations of the coordinates and of their conjugates. -/
abbrev del : ι ⊕ ι → Derivation 𝕜 A A :=
  dualDerivation K.d K.dual

/-- The holomorphic coordinates with their bracket. -/
def toHolomorphicCoordinates : HolomorphicCoordinates 𝕜 A ι where
  bracket := K.poisson
  z := K.z
  del a := K.del (Sum.inl a)
  delbar a := K.del (Sum.inr a)
  jacobi := K.poisson_jacobi
  del_z a b := by simpa using dualDerivation_coord K.dual_mul (Sum.inl a) (Sum.inl b)
  delbar_z a b := by simpa using dualDerivation_coord K.dual_mul (Sum.inr a) (Sum.inl b)
  del_comm _ _ f := dualDerivation_comm K.dual_mul K.mul_dual K.d_comm _ _ f
  delbar_del _ _ f := dualDerivation_comm K.dual_mul K.mul_dual K.d_comm _ _ f
  bracket_eq f h := by
    have h1 : ∀ f a, K.poisson f (K.zbar a) =
        -∑ b, K.poisson (K.zbar a) (K.z b) * K.del (Sum.inl b) f := fun f a => by
      rw [K.poisson_swap, K.poisson_eq_sum K.mul_dual, Fintype.sum_sum_type]
      simp [K.poisson_zbar]
    have h2 : ∀ b, K.poisson h (K.z b) =
        ∑ a, K.poisson (K.zbar a) (K.z b) * K.del (Sum.inr a) h := fun b => by
      rw [K.poisson_swap, K.poisson_eq_sum K.mul_dual, Fintype.sum_sum_type]
      simp [K.poisson_z, K.poisson_swap (K.z b)]
    rw [K.poisson_eq_sum K.mul_dual, Fintype.sum_sum_type, Finset.sum_sub_distrib, sub_eq_add_neg]
    congr 1
    simp only [Sum.elim_inr, h1, h2, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
  bracket_z f hf a := by
    rw [K.poisson_swap, K.poisson_eq_sum K.mul_dual, Fintype.sum_sum_type]
    simp [K.poisson_z, hf]

/-- The coefficients of the form in the coordinates. -/
def coeff : Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
  K.dual * K.form * K.dualᵀ

/-- The brackets of the coordinates. -/
def brackets : Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
  Matrix.of fun p q => K.poisson (Sum.elim K.z K.zbar p) (Sum.elim K.z K.zbar q)

/-- The matrix of the brackets of the coordinates is inverse to that of the form. -/
theorem coeff_mul_brackets : K.coeff * K.brackets = 1 := by
  set M : Matrix κ (ι ⊕ ι) A := Matrix.of (fun j q => K.d j (Sum.elim K.z K.zbar q)) with hM
  have h : K.brackets = Mᵀ * K.inv * M := by
    ext p q
    simp only [brackets, Matrix.of_apply, SymplecticFrame.poisson_apply, Matrix.mul_apply,
      Matrix.transpose_apply, hM, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h1 : K.dualᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, K.mul_dual, Matrix.transpose_one]
  calc _ = K.dual * K.form * (K.dualᵀ * Mᵀ) * K.inv * M := by
        rw [h, coeff]
        simp only [Matrix.mul_assoc]
    _ = K.dual * (K.form * K.inv) * M := by
        rw [h1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [K.form_mul_inv, Matrix.mul_one, K.dual_mul]

theorem brackets_mul_coeff : K.brackets * K.coeff = 1 :=
  mul_eq_one_comm.1 K.coeff_mul_brackets

/-- The mixed coefficients of the form are inverse to the brackets. -/
theorem sum_poisson_mul_coeff (a b : ι) :
    ∑ e, K.poisson (K.zbar a) (K.z e) * K.coeff (Sum.inl e) (Sum.inr b) =
      if a = b then 1 else 0 := by
  have h := congrFun (congrFun K.brackets_mul_coeff (Sum.inr a)) (Sum.inr b)
  rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
  simpa [brackets, K.poisson_zbar, Matrix.one_apply] using h

/-- The form has type `(1, 1)`. -/
theorem coeff_inl_inl (a b : ι) : K.coeff (Sum.inl a) (Sum.inl b) = 0 := by
  have h1 : ∀ c, ∑ e, K.coeff (Sum.inl a) (Sum.inl e) * K.poisson (K.z e) (K.zbar c) = 0 :=
    fun c => by
      have h := congrFun (congrFun K.coeff_mul_brackets (Sum.inl a)) (Sum.inr c)
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
      simpa [brackets, K.poisson_zbar] using h
  have h2 : ∀ e, ∑ c, K.poisson (K.z e) (K.zbar c) * K.coeff (Sum.inr c) (Sum.inl b) =
      if e = b then 1 else 0 := fun e => by
    have h := congrFun (congrFun K.brackets_mul_coeff (Sum.inl e)) (Sum.inl b)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    simpa [brackets, K.poisson_z, Matrix.one_apply] using h
  calc K.coeff (Sum.inl a) (Sum.inl b) = ∑ e, K.coeff (Sum.inl a) (Sum.inl e) *
        ∑ c, K.poisson (K.z e) (K.zbar c) * K.coeff (Sum.inr c) (Sum.inl b) := by simp [h2]
    _ = ∑ c, (∑ e, K.coeff (Sum.inl a) (Sum.inl e) * K.poisson (K.z e) (K.zbar c)) *
        K.coeff (Sum.inr c) (Sum.inl b) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [h1]

section Variation

variable {σ : Derivation 𝕜 A A} (hd : ∀ j f, σ (K.d j f) = K.d j (σ f))
  (hi : ∀ i j, σ (K.inv i j) = 0)

include hd hi in
/-- A derivation for which the form is constant preserves the bracket. -/
theorem apply_poisson (f h : A) :
    σ (K.poisson f h) = K.poisson (σ f) h + K.poisson f (σ h) := by
  simp only [SymplecticFrame.poisson_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.leibniz, smul_eq_mul, hi, hd]
  ring

include hd hi in
/-- The variation of the complex structure in terms of the brackets. -/
theorem sum_coeff_mul_variation (c b : ι) :
    ∑ e, K.coeff (Sum.inl e) (Sum.inr c) * K.poisson (σ (K.z e)) (K.z b) =
      K.del (Sum.inr c) (σ (K.z b)) := by
  have h1 : ∀ e, K.poisson (σ (K.z e)) (K.z b) =
      ∑ a, K.poisson (K.zbar a) (K.z e) * K.del (Sum.inr a) (σ (K.z b)) := fun e => by
    have h := HolomorphicCoordinates.bracket_variation_symm (Z := K.toHolomorphicCoordinates)
      (K.apply_poisson hd hi) e b
    refine h.trans ((K.poisson_swap (σ (K.z b)) (K.z e)).trans ?_)
    rw [K.poisson_eq_sum K.mul_dual, Fintype.sum_sum_type]
    simp [K.poisson_z, K.poisson_swap (K.z e)]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ a, (∑ e, K.poisson (K.zbar a) (K.z e) * K.coeff (Sum.inl e) (Sum.inr c)) *
        K.del (Sum.inr a) (σ (K.z b)) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
    _ = _ := by simp [sum_poisson_mul_coeff]

end Variation

end KaehlerFrame

end FurtherTheory.Faithful
