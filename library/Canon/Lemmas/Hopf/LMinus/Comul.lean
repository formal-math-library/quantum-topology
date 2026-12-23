/-
The braided comultiplication on the contractions of the monodromy of a quasitriangular Hopf
algebra.
-/
import Canon.Hopf.Adjoint
import Canon.Hopf.FDRep
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.Drinfeld

/-!
# The braided comultiplication on the contractions of the monodromy

Let `A` be a Hopf algebra over a field `k` with antipode `S`, adjoint action `▷` and a universal
R-matrix `R = ∑ aᵢ ⊗ bᵢ`, and let `Q = R₂₁ R = ∑ pₘ ⊗ qₘ` be its monodromy. The comultiplication
of the braided Hopf algebra `U` on `A` is `∇x = ∑ (bᵢ ▷ x₂) ⊗ aᵢ x₁`. This file proves that the
contraction `f ↦ (f ⊗ id)(Q) = ∑ f(pₘ) qₘ` of the first leg of `Q` against linear forms carries
the splittings of a linear form along the product of `A` to `∇`:

if `f(x y) = ∑ᵢ gᵢ(x) hᵢ(y)` for all `x` and `y`, then
`∇ (f ⊗ id)(Q) = ∑ᵢ (gᵢ ⊗ id)(Q) ⊗ (hᵢ ⊗ id)(Q)`.

For the coefficient `f(x) = w (T x • v)` of a finite-dimensional module `V`, where `T` is a linear
map that reverses products (an inverse of the antipode is one), and for a basis `e` of `V` with
coordinates `eⁱ`, this reads `∇ l(v ⊗ w) = ∑ᵢ l(v ⊗ eⁱ) ⊗ l(eᵢ ⊗ w)`, where `l(v ⊗ w)` is the
contraction against the coefficient; so the span of the elements `l(v ⊗ w)` is stable under `∇`.

This file does not import `Canon.Hopf.LMinus`. The map `∇` is written out: it is the flip `τ` of
`A ⊗ A` after `x ↦ ∑ aᵢ x₁ ⊗ (bᵢ ▷ x₂)`, which is the map `Hopf.dualBraidedComul R` of that
file; and for `T` the inverse of the antipode the elements `l(v ⊗ w)` are its elements
`Hopf.lMinusElement hR V v w`. Both hold by unfolding the definitions.

The proof is a computation in `A ⊗ A ⊗ A`.

* `Hopf.map_mul'_lift_adjoint_tensorTensorTensorComm_tmul`,
  `Hopf.IsUniversalRMatrix.map_mul'_lift_adjoint_tensorTensorTensorComm_tmul_eq_sum`: by the
  hexagon `(id ⊗ Δ)(R) = R₁₃ R₁₂`, `τ(∇x) = ∑ (aᵢ ⊗ 1) R Δ(x) (1 ⊗ S bᵢ)`.
* `Hopf.IsUniversalRMatrix.leg23_mul_comulSnd_monodromy`: `R₂₃ (id ⊗ Δ)(Q) = Q₁₃ R₂₃ Q₁₂`, by
  both hexagons and because `Q` commutes with every coproduct.
* `Hopf.IsUniversalRMatrix.assoc_symm_lTensor_braidedComul_monodromy`:
  `(id ⊗ τ∇)(Q) = Q₁₃ Q₁₂`, that is, `(id ⊗ ∇)(Q) = ∑ pₘ pₙ ⊗ qₘ ⊗ qₙ`; what is left between
  `Q₁₃` and `Q₁₂` is `∑ 1 ⊗ aᵢ aⱼ ⊗ bⱼ S(bᵢ) = 1`, by the hexagon and the antipode axiom.
* `Hopf.IsUniversalRMatrix.braidedComul_lid_rTensor_monodromy`: the displayed formula.
* `Hopf.IsUniversalRMatrix.braidedComul_lid_coeff_rTensor_monodromy`: the formula for the
  coefficients of a finite-dimensional module.
* `Hopf.IsUniversalRMatrix.braidedComul_mem_range_map_subtype_span`: `∇` sends the span `u` of
  the elements `l(v ⊗ w)` into `u ⊗ u`.
-/

namespace Hopf

universe u v

open TensorProduct HopfAlgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-! ### The flip of `∇x` -/

/-- `(a ⊗ B) (l ⊗ r ⊗ 1)`, with its third leg sent through the antipode and multiplied to the
right of the second, is `a l ⊗ ∑ B' r S(B'')`. -/
private theorem mulAntipodeSnd_assoc_symm_tmul_mul (a l r : A) (B : A ⊗[k] A) :
    mulAntipodeSnd k A ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] B) *
      ((l ⊗ₜ[k] r) ⊗ₜ[k] (1 : A))) = (a * l) ⊗ₜ[k] adjointAux k r B := by
  induction B using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]

/-- For two-tensors `R = ∑ R' ⊗ R''` and `X = ∑ X' ⊗ X''`, the tensor `∑ R' X' ⊗ (R'' ▷ X'')`
is obtained from `(id ⊗ Δ)(R) = ∑ R' ⊗ R''₁ ⊗ R''₂` by multiplying it on the right by `X ⊗ 1`,
and then the second leg on the right by the antipode of the third. For `X = Δ(x)` the tensor is
the flip of `∇x = ∑ (R'' ▷ x₂) ⊗ R' x₁`. -/
theorem map_mul'_lift_adjoint_tensorTensorTensorComm_tmul (R X : A ⊗[k] A) :
    TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k))
        (TensorProduct.tensorTensorTensorComm k A A A A (R ⊗ₜ[k] X)) =
      mulAntipodeSnd k A (comulSnd k A R * leg12 k X) := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul l r =>
      rw [comulSnd_apply, LinearMap.lTensor_tmul, leg12_tmul,
        mulAntipodeSnd_assoc_symm_tmul_mul]
      simp [adjoint_apply]
    | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
  | add R₁ R₂ h₁ h₂ => simp only [add_tmul, map_add, add_mul, h₁, h₂]

/-- For a universal R-matrix `R = ∑ aᵢ ⊗ bᵢ` and a two-tensor `X = ∑ X' ⊗ X''`, the tensor
`∑ aᵢ X' ⊗ (bᵢ ▷ X'')` is `∑ (aᵢ ⊗ 1) R X (1 ⊗ S bᵢ)`. For `X = Δ(x)` it is the flip of
`∇x = ∑ (bᵢ ▷ x₂) ⊗ aᵢ x₁`. -/
theorem IsUniversalRMatrix.map_mul'_lift_adjoint_tensorTensorTensorComm_tmul_eq_sum {ι : Type*}
    (hR : IsUniversalRMatrix k R) (s : Finset ι) (a b : ι → A)
    (h : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) (X : A ⊗[k] A) :
    TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k))
        (TensorProduct.tensorTensorTensorComm k A A A A (R ⊗ₜ[k] X)) =
      ∑ i ∈ s, (a i ⊗ₜ[k] (1 : A)) * (R * X) * ((1 : A) ⊗ₜ[k] antipode k (b i)) := by
  rw [map_mul'_lift_adjoint_tensorTensorTensorComm_tmul, comulSnd_apply, hR.comul_snd, mul_assoc,
    ← map_mul]
  generalize R * X = Y
  conv_lhs => rw [h]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-! ### Three legs -/

/-- `p ⊗ (c ⊗ 1) R' D (1 ⊗ e)`, read in `(A ⊗ A) ⊗ A`, is
`(1 ⊗ c ⊗ 1) R'₂₃ (p ⊗ D) (1 ⊗ 1 ⊗ e)`. -/
private theorem assoc_symm_tmul_mul_mul (p c e : A) (R' D : A ⊗[k] A) :
    (TensorProduct.assoc k A A A).symm
        (p ⊗ₜ[k] ((c ⊗ₜ[k] (1 : A)) * (R' * D) * ((1 : A) ⊗ₜ[k] e))) =
      (((1 : A) ⊗ₜ[k] c) ⊗ₜ[k] (1 : A)) *
        (leg23 k R' * (TensorProduct.assoc k A A A).symm (p ⊗ₜ[k] D)) *
        (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] e) := by
  induction R' using TensorProduct.induction_on with
  | zero => simp
  | tmul a' b' =>
    induction D using TensorProduct.induction_on with
    | zero => simp
    | tmul d' d'' => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [tmul_add, map_add, mul_add, add_mul, hx, hy]
  | add x y hx hy => simp only [tmul_add, map_add, mul_add, add_mul, hx, hy]

/-- For a universal R-matrix `R = ∑ aᵢ ⊗ bᵢ` and a two-tensor `X`, the flip of
`∇x = ∑ (bᵢ ▷ x₂) ⊗ aᵢ x₁` applied to the second leg of `X` is
`∑ (1 ⊗ aᵢ ⊗ 1) R₂₃ (id ⊗ Δ)(X) (1 ⊗ 1 ⊗ S bᵢ)`. -/
private theorem IsUniversalRMatrix.assoc_symm_lTensor_braidedComul {ι : Type*}
    (hR : IsUniversalRMatrix k R) (s : Finset ι) (a b : ι → A)
    (h : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) (X : A ⊗[k] A) :
    (TensorProduct.assoc k A A A).symm
        ((TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k)) ∘ₗ
          (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
          TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) R ∘ₗ Coalgebra.comul).lTensor A X) =
      ∑ i ∈ s, (((1 : A) ⊗ₜ[k] a i) ⊗ₜ[k] (1 : A)) * (leg23 k R * comulSnd k A X) *
        (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] antipode k (b i)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply,
      hR.map_mul'_lift_adjoint_tensorTensorTensorComm_tmul_eq_sum s a b h, tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comulSnd_apply, LinearMap.lTensor_tmul, assoc_symm_tmul_mul_mul]
  | add x y hx hy =>
    simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, hx, hy]

/-- `X₁₃` commutes with `1 ⊗ a ⊗ 1`. -/
private theorem leg13_mul_tmul_comm (X : A ⊗[k] A) (a : A) :
    leg13 k X * (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) =
      (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) * leg13 k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- `X₁₂` commutes with `1 ⊗ 1 ⊗ e`. -/
private theorem leg12_mul_tmul_comm (X : A ⊗[k] A) (e : A) :
    leg12 k X * (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] e) =
      (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] e) * leg12 k X := by
  simp [leg12_apply, Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.one_def]

/-- `a ⊗ B`, read in `(A ⊗ A) ⊗ A` with its first two legs exchanged, is `B₁₃ (1 ⊗ a ⊗ 1)`. -/
private theorem swapFst_assoc_symm_tmul (a : A) (B : A ⊗[k] A) :
    swapFst k A ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] B)) =
      leg13 k B * (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) := by
  induction B using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]

/-- A two-tensor `X` that commutes with all coproducts commutes, as `X₁₃`, with
`∑ W''₁ ⊗ W' ⊗ W''₂`, which is `(id ⊗ Δ)(W)` with its first two legs exchanged. -/
private theorem leg13_mul_swapFst_comulSnd_comm {X : A ⊗[k] A}
    (hX : ∀ y : A, X * Coalgebra.comul (R := k) y = Coalgebra.comul (R := k) y * X)
    (W : A ⊗[k] A) :
    leg13 k X * swapFst k A (comulSnd k A W) = swapFst k A (comulSnd k A W) * leg13 k X := by
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [comulSnd_apply, LinearMap.lTensor_tmul, swapFst_assoc_symm_tmul, ← mul_assoc, ← map_mul,
      hX, map_mul, mul_assoc, leg13_mul_tmul_comm, mul_assoc]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- `R₂₃ (id ⊗ Δ)(Q) = Q₁₃ R₂₃ Q₁₂` for the monodromy `Q = R₂₁ R` of a universal R-matrix `R`:
by the hexagons `(id ⊗ Δ)(Q) = R₂₁ R₃₁ R₁₃ R₁₂`, and `Q₁₃ = R₃₁ R₁₃` commutes with
`R₂₃ R₂₁ = ∑ b₁ ⊗ a ⊗ b₂`, since `Q` commutes with every coproduct. -/
theorem IsUniversalRMatrix.leg23_mul_comulSnd_monodromy (hR : IsUniversalRMatrix k R) :
    leg23 k R * comulSnd k A (TensorProduct.comm k A A R * R) =
      leg13 k (TensorProduct.comm k A A R * R) * leg23 k R *
        leg12 k (TensorProduct.comm k A A R * R) := by
  have h1 : comulSnd k A (TensorProduct.comm k A A R) =
      leg12 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R) := by
    rw [← rotRight_comulFst, comulFst_apply, hR.comul_fst, map_mul, rotRight_leg13,
      rotRight_leg23]
  have h2 : comulSnd k A R = leg13 k R * leg12 k R := by
    rw [comulSnd_apply, hR.comul_snd]
  have h3 : swapFst k A (comulSnd k A R) =
      leg23 k R * leg12 k (TensorProduct.comm k A A R) := by
    rw [h2, map_mul, swapFst_leg13]
    rfl
  have h4 := leg13_mul_swapFst_comulSnd_comm (fun y => hR.comm_mul_mul_comul y) R
  rw [h3] at h4
  calc leg23 k R * comulSnd k A (TensorProduct.comm k A A R * R)
      = leg23 k R * leg12 k (TensorProduct.comm k A A R) *
          leg13 k (TensorProduct.comm k A A R * R) * leg12 k R := by
        rw [map_mul, h1, h2, map_mul]
        simp only [mul_assoc]
    _ = leg13 k (TensorProduct.comm k A A R * R) * leg23 k R *
          leg12 k (TensorProduct.comm k A A R * R) := by
        rw [← h4, map_mul (leg12 k)]
        simp only [mul_assoc]

/-- `∑ (1 ⊗ aᵢ ⊗ 1) R₂₃ (1 ⊗ 1 ⊗ S bᵢ) = 1` for a universal R-matrix `R = ∑ aᵢ ⊗ bᵢ`: the sum
is `∑ 1 ⊗ aᵢ aⱼ ⊗ bⱼ S(bᵢ)`, and `∑ aᵢ aⱼ ⊗ bⱼ S(bᵢ) = 1 ⊗ 1` by the hexagon
`(id ⊗ Δ)(R) = R₁₃ R₁₂` and the antipode axiom. -/
private theorem IsUniversalRMatrix.sum_mul_leg23_mul_eq_one {ι : Type*}
    (hR : IsUniversalRMatrix k R) (s : Finset ι) (a b : ι → A)
    (h : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    ∑ i ∈ s, (((1 : A) ⊗ₜ[k] a i) ⊗ₜ[k] (1 : A)) * leg23 k R *
      (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] antipode k (b i)) = 1 := by
  have h1 : mulAntipodeSnd k A (leg13 k R * leg12 k R) = 1 := by
    rw [← hR.comul_snd, mulAntipodeSnd_assoc_symm_lTensor_comul, hR.counitRight_eq_one,
      Algebra.TensorProduct.one_def]
  have h2 : ∀ (X : A ⊗[k] A) (i : ι),
      (((1 : A) ⊗ₜ[k] a i) ⊗ₜ[k] (1 : A)) * leg23 k X *
        (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] antipode k (b i)) =
      leg23 k (mulAntipodeSnd k A (leg13 k (a i ⊗ₜ[k] b i) * leg12 k X)) := by
    intro X i
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  simp only [h2]
  rw [← map_sum, ← map_sum, ← Finset.sum_mul, ← map_sum, ← h, h1, map_one]

/-- `(id ⊗ τ∇)(Q) = Q₁₃ Q₁₂` for the monodromy `Q = R₂₁ R = ∑ pₘ ⊗ qₘ` of a universal R-matrix
`R = ∑ aᵢ ⊗ bᵢ`, where `τ∇` is the map `x ↦ ∑ aᵢ x₁ ⊗ (bᵢ ▷ x₂)`: in other words
`(id ⊗ ∇)(Q) = ∑ pₘ pₙ ⊗ qₘ ⊗ qₙ` for `∇x = ∑ (bᵢ ▷ x₂) ⊗ aᵢ x₁`. -/
theorem IsUniversalRMatrix.assoc_symm_lTensor_braidedComul_monodromy
    (hR : IsUniversalRMatrix k R) :
    (TensorProduct.assoc k A A A).symm
        ((TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k)) ∘ₗ
          (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
          TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) R ∘ₗ Coalgebra.comul).lTensor A
            (TensorProduct.comm k A A R * R)) =
      leg13 k (TensorProduct.comm k A A R * R) * leg12 k (TensorProduct.comm k A A R * R) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  rw [hR.assoc_symm_lTensor_braidedComul s Prod.fst Prod.snd hs,
    hR.leg23_mul_comulSnd_monodromy]
  have h : ∀ i ∈ s, (((1 : A) ⊗ₜ[k] i.1) ⊗ₜ[k] (1 : A)) *
        (leg13 k (TensorProduct.comm k A A R * R) * leg23 k R *
          leg12 k (TensorProduct.comm k A A R * R)) *
        (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] antipode k i.2) =
      leg13 k (TensorProduct.comm k A A R * R) *
        ((((1 : A) ⊗ₜ[k] i.1) ⊗ₜ[k] (1 : A)) * leg23 k R *
          (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] antipode k i.2)) *
        leg12 k (TensorProduct.comm k A A R * R) := by
    intro i _
    calc _ = ((((1 : A) ⊗ₜ[k] i.1) ⊗ₜ[k] (1 : A)) *
            leg13 k (TensorProduct.comm k A A R * R)) * leg23 k R *
          (leg12 k (TensorProduct.comm k A A R * R) *
            (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] antipode k i.2)) := by simp only [mul_assoc]
      _ = _ := by
        rw [← leg13_mul_tmul_comm, leg12_mul_tmul_comm]
        simp only [mul_assoc]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← Finset.mul_sum,
    hR.sum_mul_leg23_mul_eq_one s Prod.fst Prod.snd hs, mul_one]

/-! ### Contraction of the first leg -/

/-- Contracting the first leg of `p ⊗ Z`, read in `(A ⊗ A) ⊗ A`, against `φ` gives `φ(p) Z`. -/
private theorem rTensor_lid_rTensor_assoc_symm_tmul (φ : Module.Dual k A) (p : A)
    (Z : A ⊗[k] A) :
    (TensorProduct.lid k A ∘ₗ φ.rTensor A).rTensor A
        ((TensorProduct.assoc k A A A).symm (p ⊗ₜ[k] Z)) = φ p • Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [smul_tmul']
  | add x y hx hy => simp only [tmul_add, map_add, smul_add, hx, hy]

/-- A linear map `g : A → A ⊗ A` applied to the contraction of the first leg of a two-tensor is
the contraction of the first leg after `g` is applied to the second leg. -/
private theorem apply_lid_rTensor_eq_rTensor (φ : Module.Dual k A) (g : A →ₗ[k] A ⊗[k] A)
    (Q : A ⊗[k] A) :
    g (TensorProduct.lid k A (φ.rTensor A Q)) =
      (TensorProduct.lid k A ∘ₗ φ.rTensor A).rTensor A
        ((TensorProduct.assoc k A A A).symm (g.lTensor A Q)) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [rTensor_lid_rTensor_assoc_symm_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Contracting the first leg of `X₁₃ Y₁₂` against a linear form `f` with
`f(x y) = ∑ᵢ gᵢ(x) hᵢ(y)`, and flipping the two legs that are left, gives
`∑ᵢ (gᵢ ⊗ id)(X) ⊗ (hᵢ ⊗ id)(Y)`. -/
private theorem comm_rTensor_lid_rTensor_leg13_mul_leg12 {ι : Type*} (s : Finset ι)
    (f : Module.Dual k A) (g h : ι → Module.Dual k A)
    (hf : ∀ x y, f (x * y) = ∑ i ∈ s, g i x * h i y) (X Y : A ⊗[k] A) :
    TensorProduct.comm k A A
        ((TensorProduct.lid k A ∘ₗ f.rTensor A).rTensor A (leg13 k X * leg12 k Y)) =
      ∑ i ∈ s, TensorProduct.lid k A ((g i).rTensor A X) ⊗ₜ[k]
        TensorProduct.lid k A ((h i).rTensor A Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul p' q' =>
      simp only [leg13_tmul, leg12_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, TensorProduct.comm_tmul]
      rw [hf, Finset.sum_smul, tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tmul_smul, smul_tmul_smul]
    | add x y hx hy => simp only [map_add, mul_add, tmul_add, Finset.sum_add_distrib, hx, hy]
  | add x y hx hy => simp only [map_add, add_mul, add_tmul, Finset.sum_add_distrib, hx, hy]

/-! ### The comultiplication on the contractions of the monodromy -/

/-- The contraction of the first leg of the monodromy `Q = R₂₁ R` of a universal R-matrix carries
the splittings of a linear form along the product to the comultiplication
`∇x = ∑ (R'' ▷ x₂) ⊗ R' x₁`: if `f(x y) = ∑ᵢ gᵢ(x) hᵢ(y)` for all `x` and `y`, then
`∇ (f ⊗ id)(Q) = ∑ᵢ (gᵢ ⊗ id)(Q) ⊗ (hᵢ ⊗ id)(Q)`. -/
theorem IsUniversalRMatrix.braidedComul_lid_rTensor_monodromy (hR : IsUniversalRMatrix k R)
    {ι : Type*} (s : Finset ι) (f : Module.Dual k A) (g h : ι → Module.Dual k A)
    (hf : ∀ x y, f (x * y) = ∑ i ∈ s, g i x * h i y) :
    ((TensorProduct.comm k A A).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
        TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) R ∘ₗ Coalgebra.comul)
        (TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A R * R))) =
      ∑ i ∈ s, TensorProduct.lid k A ((g i).rTensor A (TensorProduct.comm k A A R * R)) ⊗ₜ[k]
        TensorProduct.lid k A ((h i).rTensor A (TensorProduct.comm k A A R * R)) := by
  have key := apply_lid_rTensor_eq_rTensor f
    (TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
      TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) R ∘ₗ Coalgebra.comul)
    (TensorProduct.comm k A A R * R)
  rw [hR.assoc_symm_lTensor_braidedComul_monodromy] at key
  rw [← comm_rTensor_lid_rTensor_leg13_mul_leg12 s f g h hf, ← key, LinearMap.comp_apply,
    LinearEquiv.coe_coe]

/-- The comultiplication `∇x = ∑ (R'' ▷ x₂) ⊗ R' x₁` on the contractions `l(v ⊗ w)` of the
first leg of the monodromy `Q = R₂₁ R` of a universal R-matrix against the coefficients
`x ↦ w (T x • v)` of a finite-dimensional module `V`, where `T` reverses products: for a basis
`e` of `V` with coordinates `eⁱ`, `∇ l(v ⊗ w) = ∑ᵢ l(v ⊗ eⁱ) ⊗ l(eᵢ ⊗ w)`. -/
theorem IsUniversalRMatrix.braidedComul_lid_coeff_rTensor_monodromy
    (hR : IsUniversalRMatrix k R) {T : A →ₗ[k] A} (hT : ∀ x y, T (x * y) = T y * T x)
    (V : FDRep k A) {ι : Type*} [Fintype ι] (e : Module.Basis ι k V.V) (v : V.V)
    (w : Module.Dual k V.V) :
    ((TensorProduct.comm k A A).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
        TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) R ∘ₗ Coalgebra.comul)
        (TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
          (TensorProduct.comm k A A R * R))) =
      ∑ i, TensorProduct.lid k A
          ((e.coord i ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
            (TensorProduct.comm k A A R * R)) ⊗ₜ[k]
        TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ (e i) ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
          (TensorProduct.comm k A A R * R)) := by
  refine hR.braidedComul_lid_rTensor_monodromy Finset.univ _ _ _ fun x y => ?_
  change w (V.ρ (T (x * y)) v) = ∑ i, e.coord i (V.ρ (T x) v) * w (V.ρ (T y) (e i))
  rw [hT, map_mul, Module.End.mul_apply]
  have key := congrArg (fun z => w (V.ρ (T y) z)) (e.sum_repr (V.ρ (T x) v))
  simp only [map_sum, map_smul, smul_eq_mul] at key
  exact key.symm

/-- The span `u` of the contractions `l(v ⊗ w)` of the first leg of the monodromy `Q = R₂₁ R` of
a universal R-matrix against the coefficients `x ↦ w (T x • v)` of the finite-dimensional
modules, where `T` reverses products, is stable under the comultiplication
`∇x = ∑ (R'' ▷ x₂) ⊗ R' x₁`: it sends `u` into the image of `u ⊗ u` in `A ⊗ A`. -/
theorem IsUniversalRMatrix.braidedComul_mem_range_map_subtype_span
    (hR : IsUniversalRMatrix k R) {T : A →ₗ[k] A} (hT : ∀ x y, T (x * y) = T y * T x) {x : A}
    (hx : x ∈ Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
      TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
        (TensorProduct.comm k A A R * R)) = a}) :
    ((TensorProduct.comm k A A).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
        TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) R ∘ₗ Coalgebra.comul) x ∈
      LinearMap.range (TensorProduct.map
      (Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
        TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
          (TensorProduct.comm k A A R * R)) = a}).subtype
      (Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
        TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
          (TensorProduct.comm k A A R * R)) = a}).subtype) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨V, v, w, rfl⟩ := hy
    rw [hR.braidedComul_lid_coeff_rTensor_monodromy hT V (Module.finBasis k V.V)]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact ⟨⟨_, Submodule.subset_span ⟨V, v, _, rfl⟩⟩ ⊗ₜ[k]
      ⟨_, Submodule.subset_span ⟨V, _, w, rfl⟩⟩, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

end Hopf
