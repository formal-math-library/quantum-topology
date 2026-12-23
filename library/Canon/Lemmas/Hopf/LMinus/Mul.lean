/-
The subspace spanned by the contractions of the monodromy of a quasitriangular Hopf algebra
against the coefficients of its finite-dimensional modules is closed under the product.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.DoubleProduct

/-!
# Contractions of the monodromy are closed under the product

Let `A` be a Hopf algebra over `k` with antipode `S`, a universal R-matrix `R = ∑ aᵢ ⊗ bᵢ` and
monodromy `Q = R₂₁ R`. A linear form `f` on `A` gives the element `l(f) = (f ⊗ id)(Q)` of `A`,
the contraction of the first leg of `Q` against `f`. These elements multiply by a braided
convolution of the forms,

`l(f) l(g) = l(h)`, where `h(x) = ∑ f (aᵢ x₁ aⱼ) g (S(bⱼ) bᵢ x₂)` for `Δ x = ∑ x₁ ⊗ x₂`.

This follows from the identity `Q₁₃ R₁₂ Q₂₃ = R₁₂ (Δ ⊗ id)(Q)` in `A ⊗ A ⊗ A`, a consequence
of the two hexagon identities and the Yang–Baxter equation, together with
`∑ aᵢ aⱼ ⊗ S(bⱼ) bᵢ = 1 ⊗ 1`.

Over a field, let `T` be an inverse of the antipode. The coefficients `x ↦ w (T x • v)` of the
finite-dimensional modules `V` of `A`, for `v` in `V` and `w` a linear form on `V`, are closed
under translations on both sides and under convolution, the convolution of two coefficients
being a coefficient of the tensor product of the two modules. Hence the span of the elements
`l(c)`, for `c` a coefficient, is closed under the product. With `T = S⁻¹` this span is the
subspace `u` spanned by the elements `l_V⁻(v ⊗ w)`.

## Main definitions

* `Hopf.antipodeInsert`: the bilinear map `(∑ a ⊗ b, t₁ ⊗ t₂) ↦ ∑ t₁ a ⊗ S(b) t₂`.
* `Hopf.braidedConv`: the braided convolution of two linear forms along two two-tensors.

## Main results

* `Hopf.IsUniversalRMatrix.leg13_mul_leg12_mul_leg23`: `Q₁₃ R₁₂ Q₂₃ = R₁₂ (Δ ⊗ id)(Q)`.
* `Hopf.IsUniversalRMatrix.lid_rTensor_mul_lid_rTensor`: `l(f) l(g) = l(h)`.
* `Hopf.FDRep.coeff_comp_mulLeft`, `Hopf.FDRep.coeff_comp_mulRight`,
  `Hopf.FDRep.dualDistrib_coeff_comp_comul`: translates and convolutions of coefficients.
* `Hopf.mul_mem_span_lid_rTensor_comm_mul`: the span of the contractions of the monodromy
  against the coefficients is closed under the product.
-/

namespace Hopf

universe u v

open TensorProduct HopfAlgebra Coalgebra

section Tensor

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

variable (k) in
/-- The bilinear map that sends a two-tensor `W = ∑ a ⊗ b` and a two-tensor `t₁ ⊗ t₂` to
`∑ t₁ a ⊗ S(b) t₂`. -/
noncomputable def antipodeInsert : A ⊗[k] A →ₗ[k] A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  (((LinearMap.mul k ((A ⊗[k] A) ⊗[k] A)).compl₁₂ (leg13 k).toLinearMap
    (leg12 k).toLinearMap).compr₂ (antipodeMulSnd k A)).flip

/-- The insertion in terms of the legs: `(id ⊗ μ (S ⊗ id))(t₁₃ W₁₂)`. -/
theorem antipodeInsert_apply (W t : A ⊗[k] A) :
    antipodeInsert k W t = antipodeMulSnd k A (leg13 k t * leg12 k W) := rfl

/-- The insertion on pure tensors. -/
@[simp] theorem antipodeInsert_tmul_tmul (a b t₁ t₂ : A) :
    antipodeInsert k (a ⊗ₜ[k] b) (t₁ ⊗ₜ[k] t₂) = (t₁ * a) ⊗ₜ[k] (antipode k b * t₂) := by
  simp [antipodeInsert_apply]

/-- The insertion of a two-tensor commutes with multiplication on the left in the first factor
and on the right in the second factor. -/
theorem antipodeInsert_mul_mul (W Z : A ⊗[k] A) (p p' : A) :
    antipodeInsert k W ((p ⊗ₜ[k] (1 : A)) * Z * ((1 : A) ⊗ₜ[k] p')) =
      (p ⊗ₜ[k] (1 : A)) * antipodeInsert k W Z * ((1 : A) ⊗ₜ[k] p') := by
  induction W using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add, add_mul]
  | tmul a b =>
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]
    | tmul z z' => simp [mul_assoc]

/-- For a universal R-matrix `R = ∑ a ⊗ b` the insertion of `R` into `R` is `1`:
`∑ aᵢ aⱼ ⊗ S(bⱼ) bᵢ = 1 ⊗ 1`. -/
theorem IsUniversalRMatrix.antipodeInsert_self {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    antipodeInsert k R R = 1 := by
  rw [antipodeInsert_apply, hR.antipodeMulSnd_leg13_mul_leg12]

/-! ### The monodromy and the coproduct -/

/-- `X₂₃` is the image of `1 ⊗ X` under the associator. -/
theorem leg23_eq_assoc_symm (X : A ⊗[k] A) :
    leg23 k X = (Algebra.TensorProduct.assoc k k k A A A).symm ((1 : A) ⊗ₜ[k] X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul a b => rfl

/-- If `Q` commutes with the coproduct of every element, then `Q₂₃` commutes with
`(id ⊗ Δ)(X)` for every two-tensor `X`. -/
theorem leg23_mul_comulSnd {Q : A ⊗[k] A}
    (hQ : ∀ x : A, Q * comul (R := k) x = comul (R := k) x * Q) (X : A ⊗[k] A) :
    leg23 k Q * comulSnd k A X = comulSnd k A X * leg23 k Q := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b =>
    rw [leg23_eq_assoc_symm]
    change (Algebra.TensorProduct.assoc k k k A A A).symm ((1 : A) ⊗ₜ[k] Q) *
        (Algebra.TensorProduct.assoc k k k A A A).symm (a ⊗ₜ[k] comul (R := k) b) =
      (Algebra.TensorProduct.assoc k k k A A A).symm (a ⊗ₜ[k] comul (R := k) b) *
        (Algebra.TensorProduct.assoc k k k A A A).symm ((1 : A) ⊗ₜ[k] Q)
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hQ, one_mul, mul_one]

/-- For a universal R-matrix `R` with monodromy `Q = R₂₁ R`:
`Q₁₃ R₁₂ Q₂₃ = R₁₂ (Δ ⊗ id)(Q)`. -/
theorem IsUniversalRMatrix.leg13_mul_leg12_mul_leg23 {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    leg13 k (TensorProduct.comm k A A R * R) * leg12 k R *
        leg23 k (TensorProduct.comm k A A R * R) =
      leg12 k R * comulFst k A (TensorProduct.comm k A A R * R) := by
  have h1 : comulFst k A R = leg13 k R * leg23 k R := by rw [comulFst_apply, hR.comul_fst]
  have h2 : comulSnd k A R = leg13 k R * leg12 k R := by rw [comulSnd_apply, hR.comul_snd]
  have h3 : comulFst k A (TensorProduct.comm k A A R) =
      leg23 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R) := by
    rw [← rotLeft_comulSnd, h2, map_mul, rotLeft_leg13, rotLeft_leg12]
  have h4 := hR.leg12_mul_rTensor_comul (TensorProduct.comm k A A R * R)
  rw [← comulFst_apply] at h4
  have h6 := leg23_mul_comulSnd (fun x => by rw [hR.comm_mul_mul_comul]) R
  rw [h2, map_mul] at h6
  have h6' : leg13 k R * (leg12 k R * (leg23 k (TensorProduct.comm k A A R) * leg23 k R)) =
      leg23 k (TensorProduct.comm k A A R) * (leg23 k R * (leg13 k R * leg12 k R)) := by
    simpa only [mul_assoc] using h6.symm
  rw [h4, map_mul (comulFst k A), h3, h1]
  simp only [map_mul, swapFst_leg13, swapFst_leg23, mul_assoc, h6']

/-! ### Contraction of the first legs -/

/-- Contraction of the first two legs of `X₁₃ Y₂₃` against `f ⊗ g` is the product of the
contractions of the first legs of `X` against `f` and of `Y` against `g`. -/
theorem lid_rTensor_dualDistrib_leg13_mul_leg23 (f g : Module.Dual k A) (X Y : A ⊗[k] A) :
    TensorProduct.lid k A
        ((dualDistrib k A A (f ⊗ₜ[k] g)).rTensor A (leg13 k X * leg23 k Y)) =
      TensorProduct.lid k A (f.rTensor A X) * TensorProduct.lid k A (g.rTensor A Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul p q =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul p' q' =>
      simp only [leg13_tmul, leg23_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        LinearMap.rTensor_tmul, dualDistrib_apply, TensorProduct.lid_tmul, smul_mul_smul_comm]

/-- Contraction of the first two legs of `X₁₃ Z₁₂ Y₂₃` against a linear form composed with the
insertion of `W` is contraction of `X₁₃ Z'₁₂ Y₂₃` against the form, for `Z'` the insertion of
`W` into `Z`. -/
theorem lid_rTensor_comp_antipodeInsert (ψ : Module.Dual k (A ⊗[k] A)) (W Z X Y : A ⊗[k] A) :
    TensorProduct.lid k A
        ((ψ ∘ₗ antipodeInsert k W).rTensor A (leg13 k X * leg12 k Z * leg23 k Y)) =
      TensorProduct.lid k A
        (ψ.rTensor A (leg13 k X * leg12 k (antipodeInsert k W Z) * leg23 k Y)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul p q =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul p' q' =>
      have h : ∀ T : A ⊗[k] A, leg13 k (p ⊗ₜ[k] q) * leg12 k T * leg23 k (p' ⊗ₜ[k] q') =
          ((p ⊗ₜ[k] (1 : A)) * T * ((1 : A) ⊗ₜ[k] p')) ⊗ₜ[k] (q * q') := by
        intro T
        simp [leg12_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [h, h, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        antipodeInsert_mul_mul]

/-- Contraction of the first two legs of `Z₁₂ T` against a linear form is contraction of `T`
against the form composed with left multiplication by `Z`. -/
theorem lid_rTensor_leg12_mul (ψ : Module.Dual k (A ⊗[k] A)) (Z : A ⊗[k] A)
    (T : (A ⊗[k] A) ⊗[k] A) :
    TensorProduct.lid k A (ψ.rTensor A (leg12 k Z * T)) =
      TensorProduct.lid k A ((ψ ∘ₗ LinearMap.mul k (A ⊗[k] A) Z).rTensor A T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul t c => simp [leg12_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Contraction of the first two legs of `(Δ ⊗ id)(X)` against a linear form is contraction of
the first leg of `X` against the form composed with the coproduct. -/
theorem lid_rTensor_comulFst (ψ : Module.Dual k (A ⊗[k] A)) (X : A ⊗[k] A) :
    TensorProduct.lid k A (ψ.rTensor A (comulFst k A X)) =
      TensorProduct.lid k A ((ψ ∘ₗ comul).rTensor A X) := by
  rw [comulFst_apply, LinearMap.rTensor_comp]
  rfl

/-! ### The product of two contractions of the monodromy -/

variable (k) in
/-- The braided convolution of two linear forms `f` and `g` on `A` along two two-tensors
`W = ∑ a ⊗ b` and `Z = ∑ c ⊗ d`: the linear form `x ↦ ∑ f (c x₁ a) g (S(b) d x₂)`, where
`Δ x = ∑ x₁ ⊗ x₂`. -/
noncomputable def braidedConv (W Z : A ⊗[k] A) (f g : Module.Dual k A) : Module.Dual k A :=
  dualDistrib k A A (f ⊗ₜ[k] g) ∘ₗ antipodeInsert k W ∘ₗ LinearMap.mul k (A ⊗[k] A) Z ∘ₗ comul

/-- For a universal R-matrix `R` with monodromy `Q = R₂₁ R`, the contractions `(f ⊗ id)(Q)` of
the first leg of `Q` against linear forms multiply by the braided convolution of the forms
along `R` and `R`. -/
theorem IsUniversalRMatrix.lid_rTensor_mul_lid_rTensor {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (f g : Module.Dual k A) :
    TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A R * R)) *
        TensorProduct.lid k A (g.rTensor A (TensorProduct.comm k A A R * R)) =
      TensorProduct.lid k A
        ((braidedConv k R R f g).rTensor A (TensorProduct.comm k A A R * R)) := by
  rw [← lid_rTensor_dualDistrib_leg13_mul_leg23]
  have h := lid_rTensor_comp_antipodeInsert (dualDistrib k A A (f ⊗ₜ[k] g)) R R
    (TensorProduct.comm k A A R * R) (TensorProduct.comm k A A R * R)
  rw [hR.antipodeInsert_self, map_one, mul_one, hR.leg13_mul_leg12_mul_leg23,
    lid_rTensor_leg12_mul, lid_rTensor_comulFst] at h
  rw [← h]
  rfl

/-- The braided convolution is additive in the first two-tensor. -/
theorem braidedConv_add_left (W W' Z : A ⊗[k] A) (f g : Module.Dual k A) :
    braidedConv k (W + W') Z f g = braidedConv k W Z f g + braidedConv k W' Z f g := by
  simp only [braidedConv, map_add, LinearMap.add_comp, LinearMap.comp_add]

/-- The braided convolution along `0` in the first place is zero. -/
theorem braidedConv_zero_left (Z : A ⊗[k] A) (f g : Module.Dual k A) :
    braidedConv k 0 Z f g = 0 := by
  simp only [braidedConv, map_zero, LinearMap.zero_comp, LinearMap.comp_zero]

/-- The braided convolution is additive in the second two-tensor. -/
theorem braidedConv_add_right (W Z Z' : A ⊗[k] A) (f g : Module.Dual k A) :
    braidedConv k W (Z + Z') f g = braidedConv k W Z f g + braidedConv k W Z' f g := by
  simp only [braidedConv, map_add, LinearMap.add_comp, LinearMap.comp_add]

/-- The braided convolution along `0` in the second place is zero. -/
theorem braidedConv_zero_right (W : A ⊗[k] A) (f g : Module.Dual k A) :
    braidedConv k W 0 f g = 0 := by
  simp only [braidedConv, map_zero, LinearMap.zero_comp, LinearMap.comp_zero]

/-- The braided convolution along two pure tensors `a ⊗ b` and `c ⊗ d` is the convolution of the
translates `x ↦ f (c x a)` and `x ↦ g (S(b) d x)`. -/
theorem braidedConv_tmul_tmul (a b c d : A) (f g : Module.Dual k A) :
    braidedConv k (a ⊗ₜ[k] b) (c ⊗ₜ[k] d) f g =
      dualDistrib k A A ((f ∘ₗ LinearMap.mulLeft k c ∘ₗ LinearMap.mulRight k a) ⊗ₜ[k]
        (g ∘ₗ LinearMap.mulLeft k (antipode k b * d))) ∘ₗ comul := by
  have h : ∀ t : A ⊗[k] A, dualDistrib k A A (f ⊗ₜ[k] g)
      (antipodeInsert k (a ⊗ₜ[k] b) ((c ⊗ₜ[k] d) * t)) =
        dualDistrib k A A ((f ∘ₗ LinearMap.mulLeft k c ∘ₗ LinearMap.mulRight k a) ⊗ₜ[k]
          (g ∘ₗ LinearMap.mulLeft k (antipode k b * d))) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [mul_add, map_add, hs, ht]
    | tmul t₁ t₂ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  ext y
  exact h (comul y)

end Tensor

section Coefficients

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {T : A →ₗ[k] A}

/-- A left translate of a coefficient `x ↦ w (T x • v)` of a finite-dimensional module, for an
inverse `T` of the antipode, is the coefficient at the vector `T c • v`. -/
theorem FDRep.coeff_comp_mulLeft (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V) (c : A) :
    (w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T) ∘ₗ LinearMap.mulLeft k c =
      w ∘ₗ LinearMap.applyₗ (V.ρ (T c) v) ∘ₗ V.ρ.toLinearMap ∘ₗ T := by
  ext y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    LinearMap.applyₗ_apply_apply, antipodeInv_mul hT hT', map_mul, Module.End.mul_apply]

/-- A right translate of a coefficient `x ↦ w (T x • v)` of a finite-dimensional module, for an
inverse `T` of the antipode, is the coefficient at the linear form `w ∘ T a`. -/
theorem FDRep.coeff_comp_mulRight (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V) (a : A) :
    (w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T) ∘ₗ LinearMap.mulRight k a =
      (w ∘ₗ V.ρ (T a)) ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T := by
  ext y
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
    LinearMap.applyₗ_apply_apply, antipodeInv_mul hT hT', map_mul, Module.End.mul_apply]

/-- The convolution of the coefficients `x ↦ w (T x • v)` and `x ↦ w' (T x • v')` of two
finite-dimensional modules `V` and `V'`, for an inverse `T` of the antipode, is the coefficient
of the tensor product module `V' ⊗ V` at `v' ⊗ v` and `w' ⊗ w`. -/
theorem FDRep.dualDistrib_coeff_comp_comul (hT : ∀ x, T (antipode k x) = x)
    (hT' : ∀ x, antipode k (T x) = x) (V V' : FDRep k A) (v : V.V) (w : Module.Dual k V.V)
    (v' : V'.V) (w' : Module.Dual k V'.V) :
    dualDistrib k A A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T) ⊗ₜ[k]
        (w' ∘ₗ LinearMap.applyₗ v' ∘ₗ V'.ρ.toLinearMap ∘ₗ T)) ∘ₗ comul =
      dualDistrib k V'.V V.V (w' ⊗ₜ[k] w) ∘ₗ LinearMap.applyₗ (v' ⊗ₜ[k] v) ∘ₗ
        (FDRep.tensor V' V).ρ.toLinearMap ∘ₗ T := by
  ext y
  have hy := comul_antipodeInv hT hT' (ℛ k y).index (ℛ k y).left (ℛ k y).right (ℛ k y).eq
  change _ = dualDistrib k V'.V V.V (w' ⊗ₜ[k] w)
    (extTensorRep V'.ρ V.ρ (comul (T y)) (v' ⊗ₜ[k] v))
  rw [hy, LinearMap.comp_apply]
  conv_lhs => rw [← (ℛ k y).eq]
  simp [map_sum, mul_comm]

end Coefficients

section Span

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- For a Hopf algebra `A` with a universal R-matrix `R` over a field and an inverse `T` of the
antipode, the subspace of `A` spanned by the contractions of the first leg of the monodromy
`R₂₁ R` against the coefficients `x ↦ w (T x • v)` of the finite-dimensional modules of `A` is
closed under the product. -/
theorem mul_mem_span_lid_rTensor_comm_mul (hR : IsUniversalRMatrix k R) {T : A →ₗ[k] A}
    (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x) {x y : A}
    (hx : x ∈ Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
      TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
        (TensorProduct.comm k A A R * R)) = a})
    (hy : y ∈ Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
      TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
        (TensorProduct.comm k A A R * R)) = a}) :
    x * y ∈ Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
      TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
        (TensorProduct.comm k A A R * R)) = a} := by
  have key : ∀ (V V' : FDRep k A) (v : V.V) (w : Module.Dual k V.V) (v' : V'.V)
      (w' : Module.Dual k V'.V) (W Z : A ⊗[k] A),
      TensorProduct.lid k A ((braidedConv k W Z (w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T)
        (w' ∘ₗ LinearMap.applyₗ v' ∘ₗ V'.ρ.toLinearMap ∘ₗ T)).rTensor A
          (TensorProduct.comm k A A R * R)) ∈
        Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
          TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
            (TensorProduct.comm k A A R * R)) = a} := by
    intro V V' v w v' w' W Z
    induction W using TensorProduct.induction_on with
    | zero => simp [braidedConv_zero_left]
    | add W₁ W₂ h₁ h₂ =>
      rw [braidedConv_add_left, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
      exact add_mem h₁ h₂
    | tmul a b =>
      induction Z using TensorProduct.induction_on with
      | zero => simp [braidedConv_zero_right]
      | add Z₁ Z₂ h₁ h₂ =>
        rw [braidedConv_add_right, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
        exact add_mem h₁ h₂
      | tmul c d =>
        rw [braidedConv_tmul_tmul, ← LinearMap.comp_assoc _ (LinearMap.mulLeft k c),
          FDRep.coeff_comp_mulLeft hT hT', FDRep.coeff_comp_mulRight hT hT',
          FDRep.coeff_comp_mulLeft hT hT', FDRep.dualDistrib_coeff_comp_comul hT hT']
        exact Submodule.subset_span ⟨FDRep.tensor V' V, _, _, rfl⟩
  have hSS : Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
        TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
          (TensorProduct.comm k A A R * R)) = a} *
      Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
        TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
          (TensorProduct.comm k A A R * R)) = a} ≤
      Submodule.span k {a | ∃ (V : FDRep k A) (v : V.V) (w : Module.Dual k V.V),
        TensorProduct.lid k A ((w ∘ₗ LinearMap.applyₗ v ∘ₗ V.ρ.toLinearMap ∘ₗ T).rTensor A
          (TensorProduct.comm k A A R * R)) = a} := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨V, v, w, rfl⟩, _, ⟨V', v', w', rfl⟩, rfl⟩
    change _ * _ ∈ _
    rw [hR.lid_rTensor_mul_lid_rTensor]
    exact key V V' v w v' w' R R
  exact hSS (Submodule.mul_mem_mul hx hy)

end Span

end Hopf
