import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Ideal.Span

/-!
# Formal second order operators on a polynomial ring

Let `P = R[X_x : x ∈ σ]` be a polynomial ring in any set of indeterminates. A second order
differential operator without constant term on `P` is determined by its values `ω x` on the
indeterminates and by a matrix `γ x y` of polynomials: it is

`Ω p = Σ_x ω x * ∂_x p + Σ_{x, y} γ x y * ∂_y ∂_x p`.

This file constructs `Ω` for arbitrary `ω` and `γ`, with no finiteness assumption on `σ`, proves
its product rule, and gives a criterion, to be checked on generators only, for an ideal of `P`
to be stable under `Ω`.

## Main definitions

* `FormalOmega.gradient`: the universal derivation `p ↦ Σ_x ∂_x p • e_x` into the free module
  on the indeterminates.
* `FormalOmega.contraction γ v g`: the sum `Σ_x v_x * C_x g`, where `C_x` is the derivation of `P`
  with `C_x (X y) = γ x y`.
* `FormalOmega.secondOrder ω γ`: the operator `Ω`.

## Main results

* `FormalOmega.secondOrder_mul`: `Ω (p * q) = Ω p * q + p * Ω q + ⟨∇p, q⟩ + ⟨∇q, p⟩`, where
  `⟨v, g⟩` is the contraction.
* `FormalOmega.secondOrder_mem_span`: an ideal spanned by a set `S` is stable under `Ω` as soon
  as, for every `r` in `S`, the polynomials `Ω r`, `C_x r` and `⟨∇r, X y⟩` lie in it.
-/

namespace FormalOmega

open MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*}

/-- The universal derivation of the polynomial ring: it sends `p` to the finitely supported
family of its partial derivatives, `X x` going to the basis vector at `x`. -/
noncomputable def gradient :
    Derivation R (MvPolynomial σ R) (σ →₀ MvPolynomial σ R) :=
  mkDerivation R fun x => Finsupp.single x 1

/-- The gradient of an indeterminate is the corresponding basis vector. -/
@[simp]
theorem gradient_X (x : σ) :
    gradient (X x : MvPolynomial σ R) = Finsupp.single x 1 :=
  mkDerivation_X _ _ x

/-- The gradient of a constant vanishes. -/
@[simp]
theorem gradient_C (a : R) : gradient (C a : MvPolynomial σ R) = 0 :=
  mkDerivationₗ_C _ a

/-- The gradient of a product. -/
theorem gradient_mul (p q : MvPolynomial σ R) :
    gradient (p * q) = p • gradient q + q • gradient p :=
  Derivation.leibniz _ p q

variable (ω : σ → MvPolynomial σ R) (γ : σ → σ → MvPolynomial σ R)

/-- The contraction of a finitely supported family `v` of polynomials with a polynomial `g`
along the matrix `γ`: the sum of the `v x * C_x g`, where `C_x` is the derivation of the
polynomial ring sending each indeterminate `X y` to `γ x y`. -/
noncomputable def contraction (v : σ →₀ MvPolynomial σ R) (g : MvPolynomial σ R) :
    MvPolynomial σ R :=
  v.sum fun x c => c * mkDerivation R (γ x) g

/-- The contraction of a basis vector. -/
@[simp]
theorem contraction_single (x : σ) (c g : MvPolynomial σ R) :
    contraction γ (Finsupp.single x c) g = c * mkDerivation R (γ x) g := by
  rw [contraction, Finsupp.sum_single_index]
  rw [zero_mul]

/-- The contraction vanishes on the zero family. -/
@[simp]
theorem contraction_zero_left (g : MvPolynomial σ R) : contraction γ 0 g = 0 := by
  rw [contraction, Finsupp.sum_zero_index]

/-- The contraction is additive in the family. -/
theorem contraction_add_left (v w : σ →₀ MvPolynomial σ R) (g : MvPolynomial σ R) :
    contraction γ (v + w) g = contraction γ v g + contraction γ w g := by
  classical
  rw [contraction, Finsupp.sum_add_index']
  · rfl
  · intro x
    rw [zero_mul]
  · intro x c c'
    rw [add_mul]

/-- The contraction is linear over the polynomial ring in the family. -/
theorem contraction_smul_left (f : MvPolynomial σ R) (v : σ →₀ MvPolynomial σ R)
    (g : MvPolynomial σ R) : contraction γ (f • v) g = f * contraction γ v g := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [smul_zero, contraction_zero_left, mul_zero]
  | add v w hv hw => rw [smul_add, contraction_add_left, hv, hw, contraction_add_left, mul_add]
  | single x c =>
    rw [Finsupp.smul_single, contraction_single, contraction_single, smul_eq_mul, mul_assoc]

/-- The contraction is additive in the polynomial. -/
theorem contraction_add_right (v : σ →₀ MvPolynomial σ R) (g h : MvPolynomial σ R) :
    contraction γ v (g + h) = contraction γ v g + contraction γ v h := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [contraction_add_left, hv, hw, contraction_add_left, contraction_add_left]
    ring
  | single x c =>
    rw [contraction_single, contraction_single, contraction_single, map_add, mul_add]

/-- The contraction is a derivation in the polynomial. -/
theorem contraction_mul_right (v : σ →₀ MvPolynomial σ R) (g h : MvPolynomial σ R) :
    contraction γ v (g * h) = g * contraction γ v h + h * contraction γ v g := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [contraction_add_left, hv, hw, contraction_add_left, contraction_add_left]
    ring
  | single x c =>
    rw [contraction_single, contraction_single, contraction_single, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring

/-- The contraction with a constant polynomial vanishes. -/
@[simp]
theorem contraction_C_right (v : σ →₀ MvPolynomial σ R) (a : R) :
    contraction γ v (C a) = 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [contraction_add_left, hv, hw, add_zero]
  | single x c =>
    rw [contraction_single]
    show c * mkDerivationₗ R (γ x) (C a) = 0
    rw [mkDerivationₗ_C, mul_zero]

/-- If every derivation `C_x` sends `g` into an ideal, so does the contraction of any family
with `g`. -/
theorem contraction_mem_of_forall {I : Ideal (MvPolynomial σ R)} (v : σ →₀ MvPolynomial σ R)
    {g : MvPolynomial σ R} (hg : ∀ x, mkDerivation R (γ x) g ∈ I) : contraction γ v g ∈ I := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [contraction_zero_left]; exact I.zero_mem
  | add v w hv hw => rw [contraction_add_left]; exact I.add_mem hv hw
  | single x c => rw [contraction_single]; exact I.mul_mem_left _ (hg x)

/-- If the contraction of a family `v` with every indeterminate lies in an ideal, so does its
contraction with every polynomial. -/
theorem contraction_mem_of_forall_X {I : Ideal (MvPolynomial σ R)} (v : σ →₀ MvPolynomial σ R)
    (hv : ∀ y, contraction γ v (X y) ∈ I) (g : MvPolynomial σ R) : contraction γ v g ∈ I := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [contraction_C_right]; exact I.zero_mem
  | add p q hp hq => rw [contraction_add_right]; exact I.add_mem hp hq
  | mul_X p y hp =>
    rw [contraction_mul_right]
    exact I.add_mem (I.mul_mem_left _ (hv y)) (I.mul_mem_left _ hp)

/-- The second order part of the operator: `p ↦ Σ_x C_x (∂_x p)`, where `C_x` is the derivation
sending each `X y` to `γ x y`. -/
noncomputable def hessianPart : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (Finsupp.lsum ℕ fun x => (mkDerivation R (γ x)).toLinearMap) ∘ₗ
    (gradient (R := R) (σ := σ)).toLinearMap

/-- The formal second order operator with first order coefficients `ω` and second order
coefficients `γ`: it is `p ↦ Σ_x ω x * ∂_x p + Σ_{x, y} γ x y * ∂_y ∂_x p`. -/
noncomputable def secondOrder : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (mkDerivation R ω).toLinearMap + hessianPart γ

/-- The sum over a family of the derivations `C_x`, applied to a multiple of the family. -/
theorem lsum_smul (f : MvPolynomial σ R) (v : σ →₀ MvPolynomial σ R) :
    Finsupp.lsum ℕ (fun x => (mkDerivation R (γ x)).toLinearMap) (f • v)
      = f * Finsupp.lsum ℕ (fun x => (mkDerivation R (γ x)).toLinearMap) v
        + contraction γ v f := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [smul_add, map_add, hv, hw, map_add, contraction_add_left]
    ring
  | single x c =>
    rw [Finsupp.smul_single, Finsupp.lsum_single, Finsupp.lsum_single, contraction_single,
      smul_eq_mul]
    show mkDerivation R (γ x) (f * c) = f * mkDerivation R (γ x) c + c * mkDerivation R (γ x) f
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The second order part applied to a product. -/
theorem hessianPart_mul (p q : MvPolynomial σ R) :
    hessianPart γ (p * q) = hessianPart γ p * q + p * hessianPart γ q
      + contraction γ (gradient p) q + contraction γ (gradient q) p := by
  show Finsupp.lsum ℕ _ (gradient (p * q)) = Finsupp.lsum ℕ _ (gradient p) * q
    + p * Finsupp.lsum ℕ _ (gradient q) + _ + _
  rw [gradient_mul, map_add, lsum_smul, lsum_smul]
  ring

/-- **Product rule** for the formal second order operator. -/
theorem secondOrder_mul (p q : MvPolynomial σ R) :
    secondOrder ω γ (p * q) = secondOrder ω γ p * q + p * secondOrder ω γ q
      + contraction γ (gradient p) q + contraction γ (gradient q) p := by
  show mkDerivation R ω (p * q) + hessianPart γ (p * q)
    = (mkDerivation R ω p + hessianPart γ p) * q + p * (mkDerivation R ω q + hessianPart γ q)
      + _ + _
  rw [hessianPart_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The second order part kills the indeterminates. -/
@[simp]
theorem hessianPart_X (x : σ) : hessianPart γ (X x) = 0 := by
  show Finsupp.lsum ℕ _ (gradient (X x : MvPolynomial σ R)) = 0
  rw [gradient_X, Finsupp.lsum_single]
  exact (mkDerivation R (γ x)).map_one_eq_zero

/-- The operator sends the indeterminate `X x` to `ω x`. -/
@[simp]
theorem secondOrder_X (x : σ) : secondOrder ω γ (X x) = ω x := by
  show mkDerivation R ω (X x) + hessianPart γ (X x) = ω x
  rw [hessianPart_X, add_zero, mkDerivation_X]

/-- The operator kills the constants. -/
@[simp]
theorem secondOrder_C (a : R) : secondOrder ω γ (C a) = 0 := by
  show mkDerivationₗ R ω (C a) + Finsupp.lsum ℕ _ (gradient (C a : MvPolynomial σ R)) = 0
  rw [gradient_C, map_zero, mkDerivationₗ_C, add_zero]

/-- The operator on a product of two indeterminates. -/
theorem secondOrder_X_mul_X (x y : σ) :
    secondOrder ω γ (X x * X y) = ω x * X y + X x * ω y + γ x y + γ y x := by
  rw [secondOrder_mul, secondOrder_X, secondOrder_X, gradient_X, gradient_X, contraction_single,
    contraction_single, mkDerivation_X, mkDerivation_X, one_mul, one_mul]

/-- **Stability criterion.** Let `S` be a set of polynomials such that, for every `r` in `S`,
the ideal spanned by `S` contains `Ω r`, the polynomials `C_x r` for the derivations `C_x`
with `C_x (X y) = γ x y`, and the contractions of the gradient of `r` with the indeterminates.
Then the ideal spanned by `S` is stable under `Ω`. -/
theorem secondOrder_mem_span {S : Set (MvPolynomial σ R)}
    (h1 : ∀ r ∈ S, secondOrder ω γ r ∈ Ideal.span S)
    (h2 : ∀ r ∈ S, ∀ x, mkDerivation R (γ x) r ∈ Ideal.span S)
    (h3 : ∀ r ∈ S, ∀ y, contraction γ (gradient r) (X y) ∈ Ideal.span S)
    {p : MvPolynomial σ R} (hp : p ∈ Ideal.span S) : secondOrder ω γ p ∈ Ideal.span S := by
  have key : secondOrder ω γ p ∈ Ideal.span S ∧ (∀ x, mkDerivation R (γ x) p ∈ Ideal.span S) ∧
      ∀ g, contraction γ (gradient p) g ∈ Ideal.span S := by
    induction hp using Submodule.span_induction with
    | mem r hr =>
      exact ⟨h1 r hr, h2 r hr, contraction_mem_of_forall_X γ _ (h3 r hr)⟩
    | zero =>
      refine ⟨?_, fun x => ?_, fun g => ?_⟩
      · rw [map_zero]; exact Ideal.zero_mem _
      · rw [map_zero]; exact Ideal.zero_mem _
      · rw [map_zero, contraction_zero_left]; exact Ideal.zero_mem _
    | add a b ha hb iha ihb =>
      refine ⟨?_, fun x => ?_, fun g => ?_⟩
      · rw [map_add]; exact Ideal.add_mem _ iha.1 ihb.1
      · rw [map_add]; exact Ideal.add_mem _ (iha.2.1 x) (ihb.2.1 x)
      · rw [map_add, contraction_add_left]; exact Ideal.add_mem _ (iha.2.2 g) (ihb.2.2 g)
    | smul a b hb ih =>
      refine ⟨?_, fun x => ?_, fun g => ?_⟩
      · rw [smul_eq_mul, secondOrder_mul]
        refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
        · exact Ideal.mul_mem_left _ _ hb
        · exact Ideal.mul_mem_left _ _ ih.1
        · exact contraction_mem_of_forall γ _ ih.2.1
        · exact ih.2.2 a
      · rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih.2.1 x)) (Ideal.mul_mem_right _ _ hb)
      · rw [smul_eq_mul, gradient_mul, contraction_add_left, contraction_smul_left,
          contraction_smul_left]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih.2.2 g)) (Ideal.mul_mem_right _ _ hb)
  exact key.1

/-- Under the hypotheses of the stability criterion, the ideal is stable under every power of
the operator. -/
theorem secondOrder_pow_mem_span {S : Set (MvPolynomial σ R)}
    (h1 : ∀ r ∈ S, secondOrder ω γ r ∈ Ideal.span S)
    (h2 : ∀ r ∈ S, ∀ x, mkDerivation R (γ x) r ∈ Ideal.span S)
    (h3 : ∀ r ∈ S, ∀ y, contraction γ (gradient r) (X y) ∈ Ideal.span S) (n : ℕ)
    {p : MvPolynomial σ R} (hp : p ∈ Ideal.span S) :
    (secondOrder ω γ ^ n) p ∈ Ideal.span S := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact secondOrder_mem_span ω γ h1 h2 h3 ih

end FormalOmega
