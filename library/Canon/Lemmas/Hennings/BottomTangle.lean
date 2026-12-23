/-
The value of the Hennings invariant on presentations with a diagonal linking matrix.
-/
import Canon.Hennings.BottomTangle
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.Hopf.UniversalInvariantOne
import Canon.Lemmas.Inertia.Basic


/-!
# The Hennings invariant on bottom tangles with zero linking matrix

When the bottom tangle has zero linking matrix, the linking matrix of the framed link is the
diagonal matrix of the framings, and the normalisation of `Hennings.surgeryValue` counts the
positive and the negative framings.

## Main results

* `Hennings.surgeryValue_of_linkingMatrix_eq_zero`: the value in that case.
* `Hennings.surgeryValue_one_one`: with `R = 1 ⊗ 1`, `v = 1` and `λ(1) = 1` the value is `1`.
* `Hennings.piTensorForm_ite_normalised`: evaluating the tensor factors by the normalised forms
  `λ(u)⁻¹ λ(u ·)` and `λ(v)⁻¹ λ(v ·)` is evaluating by `λ` after multiplying by `u` or `v`.
-/

open TensorProduct

namespace Hennings

variable {k : Type*} {A : Type*}

section Ring

variable [CommRing k] [Ring A] [HopfAlgebra k A]

/-- `v ^ (-1) = v⁻¹`. -/
theorem zpowInverse_neg_one (v : A) : zpowInverse v (-1) = Ring.inverse v := by
  show Ring.inverse v ^ (0 + 1) = Ring.inverse v
  rw [zero_add, pow_one]

/-- `v ^ 1 = v`. -/
theorem zpowInverse_one (v : A) : zpowInverse v 1 = v := by
  show v ^ 1 = v
  rw [pow_one]

/-- `v ^ 0 = 1`. -/
theorem zpowInverse_zero (v : A) : zpowInverse v 0 = 1 := by
  show v ^ 0 = 1
  rw [pow_zero]

/-- The power of `v` attached to a sign `ε`: `v ^ (-ε)` is `v⁻¹` for `ε = 1` and `v` for
`ε = -1`. -/
theorem zpowInverse_neg_units (v : A) (ε : ℤˣ) :
    zpowInverse v (-(ε : ℤ)) = if ε = 1 then Ring.inverse v else v := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [zpowInverse_neg_one]
  · simp [zpowInverse_one]

/-- The value of the Hennings invariant when the linking matrix of the framed link is diagonal:
the tangle has zero linking matrix and the framings are `f`. -/
theorem surgeryValue_of_linkingMatrix_eq_zero (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k)
    {w : List (List Diagram.Elementary)} {n : ℕ}
    (hw : Diagram.Sliced.bottomLinkingMatrix w n = 0) (f : Fin n → ℤ) :
    surgeryValue k R v lam w f =
      Ring.inverse (lam (Ring.inverse v) ^ Fintype.card {i // 0 < f i}) *
        Ring.inverse (lam v ^ Fintype.card {i // f i < 0}) *
        Hopf.piTensorForm k (fun _ : Fin n => lam)
          (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
            Hopf.universalInvariant k R v w n) := by
  unfold surgeryValue
  have hB : (Diagram.Sliced.bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun i => (f i : ℝ) := by
    rw [hw, zero_add, Matrix.diagonal_map (by simp)]
  rw [hB, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  simp only [Int.cast_pos, Int.cast_lt_zero]

/-- The value of the Hennings invariant on the empty bottom tangle, the presentation of the
3-sphere by the link without components, is `1`. -/
theorem surgeryValue_nil (R : A ⊗[k] A) (v : A) (lam : A →ₗ[k] k) (f : Fin 0 → ℤ) :
    surgeryValue k R v lam [] f = 1 := by
  have h : Hopf.universalInvariant k R v [] 0 = 1 := Hopf.universalInvariant_nil R v
  rw [surgeryValue_of_linkingMatrix_eq_zero R v lam (Subsingleton.elim _ _), h, mul_one,
    Hopf.piTensorForm_tprod]
  simp

/-- With `R = 1 ⊗ 1`, `v = 1` and a form with `λ(1) = 1` the formula has the value `1` on every
bottom tangle with any framings. -/
theorem surgeryValue_one_one {n : ℕ} {w : List (List Diagram.Elementary)}
    (hw : Diagram.Sliced.IsBottomTangle w n) {lam : A →ₗ[k] k} (h1 : lam 1 = 1) (f : Fin n → ℤ) :
    surgeryValue k (1 : A ⊗[k] A) 1 lam w f = 1 := by
  have hz : ∀ m : ℤ, zpowInverse (1 : A) m = 1 := fun m => by
    cases m <;> simp [zpowInverse, Ring.inverse_one]
  simp [surgeryValue, Hopf.universalInvariant_one_one hw, hz, h1, Ring.inverse_one,
    Hopf.piTensorForm, PiTensorProduct.one_def]

end Ring

section Field

variable [Field k] [Ring A] [HopfAlgebra k A]

/-- Evaluating each tensor factor by one of the two normalised forms `λ(u)⁻¹ λ(u ·)` and
`λ(v)⁻¹ λ(v ·)`, chosen by a sign, is evaluating by `λ` after multiplying the factors by `u` or
`v`, up to the product of the normalisations. -/
theorem piTensorForm_ite_normalised (lam : A →ₗ[k] k) (u v : A) {n : ℕ} (ε : Fin n → ℤˣ)
    (x : PiTensorProduct k fun _ : Fin n => A) :
    Hopf.piTensorForm k
        (fun i => if ε i = 1 then (lam u)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k u)
          else (lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k v)) x =
      (lam u)⁻¹ ^ Fintype.card {i // ε i = 1} * (lam v)⁻¹ ^ Fintype.card {i // ¬ ε i = 1} *
        Hopf.piTensorForm k (fun _ : Fin n => lam)
          (PiTensorProduct.tprod k (fun i => if ε i = 1 then u else v) * x) := by
  have h : Hopf.piTensorForm k
        (fun i => if ε i = 1 then (lam u)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k u)
          else (lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k v)) =
      ((lam u)⁻¹ ^ Fintype.card {i // ε i = 1} * (lam v)⁻¹ ^ Fintype.card {i // ¬ ε i = 1}) •
        (Hopf.piTensorForm k (fun _ : Fin n => lam) ∘ₗ
          LinearMap.mulLeft k (PiTensorProduct.tprod k (fun i => if ε i = 1 then u else v))) := by
    apply PiTensorProduct.ext
    ext y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, PiTensorProduct.tprod_mul_tprod, Hopf.piTensorForm_tprod,
      smul_eq_mul]
    have h1 : ∀ i : Fin n,
        (if ε i = 1 then (lam u)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k u)
          else (lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k v)) (y i) =
        (if ε i = 1 then (lam u)⁻¹ else (lam v)⁻¹) *
          lam (((fun i => if ε i = 1 then u else v) * y) i) := by
      intro i
      by_cases hi : ε i = 1 <;> simp [hi]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const, Fintype.card_subtype, Fintype.card_subtype]
  rw [h]
  rfl

end Field

end Hennings
