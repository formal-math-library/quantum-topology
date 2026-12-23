/-
The braided antipode of a quasitriangular Hopf algebra inverts the monodromy.
-/
import Canon.Hopf.Adjoint
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.RMatrix


/-!
# The braided antipode and the monodromy

Let `A` be a Hopf algebra over `k` with antipode `S`, adjoint action `▷` and a universal R-matrix
`R = ∑ α ⊗ β`.  The map `S̲ z = ∑ β S(α ▷ z)` is the antipode of the braided Hopf algebra obtained
from `A` by transmutation.  This file proves, by direct computation, that it inverts the monodromy
`R₂₁ R` in its second factor:

`(id ⊗ S̲)(R₂₁ R) = R⁻¹ (R₂₁)⁻¹`.

## Main results

* `Hopf.lTensor_adjoint_eq_conjFst`: for a two-tensor `X` that commutes with all coproducts,
  `(id ⊗ (y ▷ ·))(X) = ∑ (S y₁ ⊗ 1) X (y₂ ⊗ 1)`.
* `Hopf.IsUniversalRMatrix.lTensor_braidedAntipode`: for such an `X`,
  `(id ⊗ S̲)(X) = R⁻¹ * ∑ (X₁ ⊗ 1) R (1 ⊗ S X₂)`.
* `Hopf.IsUniversalRMatrix.lTensor_braidedAntipode_comm_mul`: the displayed identity.
* `Hopf.IsUniversalRMatrix.braidedAntipode_of_central`: `S̲` is `S` on central elements.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- Right multiplication by `X` can be moved out of the second factor of a convolution
product. -/
theorem convMul_mulRight {B : Type*} [Ring B] [Algebra k B] (X : B) (f g : WithConv (A →ₗ[k] B)) :
    f * toConv (LinearMap.mulRight k X ∘ₗ g.ofConv) =
      toConv (LinearMap.mulRight k X ∘ₗ (f * g).ofConv) := by
  ext y
  simp only [(ℛ k y).convMul_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, Finset.sum_mul, mul_assoc]

/-- Left multiplication by `X` can be moved out of the first factor of a convolution product. -/
theorem mulLeft_convMul {B : Type*} [Ring B] [Algebra k B] (X : B) (f g : WithConv (A →ₗ[k] B)) :
    toConv (LinearMap.mulLeft k X ∘ₗ f.ofConv) * g =
      toConv (LinearMap.mulLeft k X ∘ₗ (f * g).ofConv) := by
  ext y
  simp only [(ℛ k y).convMul_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, Finset.mul_sum, mul_assoc]

/-- On the unit of the convolution algebra, left and right multiplication by `X` agree. -/
theorem mulRight_one_eq_mulLeft_one {B : Type*} [Ring B] [Algebra k B] (X : B) :
    toConv (LinearMap.mulRight k X ∘ₗ (1 : WithConv (A →ₗ[k] B)).ofConv) =
      toConv (LinearMap.mulLeft k X ∘ₗ (1 : WithConv (A →ₗ[k] B)).ofConv) := by
  ext y
  simp [LinearMap.convOne_def, Algebra.commutes]

/-- For `X` commuting with all coproducts, in the convolution algebra of maps from `A` to
`A ⊗ A`: `∑ (S y₁ ⊗ 1) X (y₂ ⊗ 1) = ∑ (1 ⊗ y₁) X (1 ⊗ S y₂)`. -/
theorem conj_convMul_eq (X : A ⊗[k] A)
    (hX : ∀ y : A, X * comul (R := k) y = comul (R := k) y * X) :
    toConv (LinearMap.mulRight k X ∘ₗ
        ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ antipode k)) *
        toConv (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap =
      toConv (LinearMap.mulRight k X ∘ₗ
        (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap) *
        toConv ((Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ
          antipode k) := by
  set ι := toConv (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap with hι
  set σ := toConv ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ
    antipode k) with hσ
  set ι₂ := toConv (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap with hι₂
  set σ₂ := toConv ((Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ
    antipode k) with hσ₂
  have h1 : σ * ι = 1 := toConv_comp_antipode_mul _
  have h2 : ι * σ = 1 := toConv_mul_comp_antipode _
  have h3 : σ₂ * ι₂ = 1 := toConv_comp_antipode_mul _
  have h4 : ι₂ * σ₂ = 1 := toConv_mul_comp_antipode _
  have hΔ : ι * ι₂ = toConv (comul : A →ₗ[k] A ⊗[k] A) := by
    ext y
    rw [(ℛ k y).convMul_apply]
    simp only [hι, hι₂, ofConv_toConv, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact (ℛ k y).eq
  set P := toConv (LinearMap.mulRight k X ∘ₗ σ.ofConv) * ι with hP
  set Q := toConv (LinearMap.mulRight k X ∘ₗ ι₂.ofConv) * σ₂ with hQ
  have hPQ : ι * P * ι₂ = ι * Q * ι₂ := by
    have e1 : ι * P * ι₂ = toConv (LinearMap.mulLeft k X ∘ₗ (comul : A →ₗ[k] A ⊗[k] A)) := by
      rw [hP, ← mul_assoc, convMul_mulRight, h2, mul_assoc, hΔ, mulRight_one_eq_mulLeft_one,
        mulLeft_convMul, one_mul]
    have e2 : ι * Q * ι₂ = toConv (LinearMap.mulRight k X ∘ₗ (comul : A →ₗ[k] A ⊗[k] A)) := by
      rw [hQ, ← mul_assoc, convMul_mulRight, hΔ, mul_assoc, h3, mul_one]
    rw [e1, e2]
    ext y
    simpa using hX y
  calc P = (σ * ι) * P * (ι₂ * σ₂) := by rw [h1, h4, one_mul, mul_one]
    _ = σ * (ι * P * ι₂) * σ₂ := by simp only [mul_assoc]
    _ = σ * (ι * Q * ι₂) * σ₂ := by rw [hPQ]
    _ = (σ * ι) * Q * (ι₂ * σ₂) := by simp only [mul_assoc]
    _ = Q := by rw [h1, h4, one_mul, mul_one]

variable (k) in
/-- The linear map `p ⊗ q ↦ (S p ⊗ 1) * X * (q ⊗ 1)`. -/
noncomputable def conjFst (X : A ⊗[k] A) : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  LinearMap.mul' k (A ⊗[k] A) ∘ₗ
    TensorProduct.map
      (LinearMap.mulRight k X ∘ₗ
        ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ antipode k))
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap

/-- The value of `Hopf.conjFst` on a pure tensor. -/
@[simp]
theorem conjFst_tmul (X : A ⊗[k] A) (p q : A) :
    conjFst k X (p ⊗ₜ[k] q) = (antipode k p ⊗ₜ[k] (1 : A)) * X * (q ⊗ₜ[k] (1 : A)) := by
  simp [conjFst]

/-- `(id ⊗ ad_y)(X) = ∑ (1 ⊗ y₁) X (1 ⊗ S y₂)`. -/
theorem lTensor_adjoint_eq_sum (X : A ⊗[k] A) (y : A) :
    (adjoint k y).lTensor A X =
      ∑ i ∈ (ℛ k y).index, ((1 : A) ⊗ₜ[k] (ℛ k y).left i) * X *
        ((1 : A) ⊗ₜ[k] antipode k ((ℛ k y).right i)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, adjoint_eq_sum, tmul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, h₁, h₂]

/-- `(id ⊗ ad_y)(X) = ∑ (S y₁ ⊗ 1) X (y₂ ⊗ 1)` for `X` commuting with all coproducts. -/
theorem lTensor_adjoint_eq_conjFst (X : A ⊗[k] A)
    (hX : ∀ y : A, X * comul (R := k) y = comul (R := k) y * X) (y : A) :
    (adjoint k y).lTensor A X = conjFst k X (comul (R := k) y) := by
  have h2 := congrArg (fun f : WithConv (A →ₗ[k] A ⊗[k] A) => f y) (conj_convMul_eq X hX)
  simp only [(ℛ k y).convMul_apply] at h2
  rw [lTensor_adjoint_eq_sum]
  conv_rhs => rw [← (ℛ k y).eq]
  simp only [map_sum, conjFst_tmul]
  simpa using h2.symm


/-! ### The sandwich action -/

variable (k A) in
/-- The algebra homomorphism `q ↦ (T ↦ T * (1 ⊗ S q))` from `A` to the endomorphisms of `A ⊗ A`. -/
noncomputable def mulRightAntipodeSnd : A →ₐ[k] Module.End k (A ⊗[k] A) :=
  AlgHom.ofLinearMap
    ((LinearMap.mul k (A ⊗[k] A)).flip ∘ₗ
      (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ antipode k)
    (by ext; simp)
    (by
      intro x y
      apply LinearMap.ext
      intro T
      simp [antipode_mul_antidistrib, mul_assoc])

/-- The value of `Hopf.mulRightAntipodeSnd`. -/
@[simp]
theorem mulRightAntipodeSnd_apply (q : A) (T : A ⊗[k] A) :
    mulRightAntipodeSnd k A q T = T * ((1 : A) ⊗ₜ[k] antipode k q) := by
  simp [mulRightAntipodeSnd]

/-- Left multiplication by `p ⊗ 1` commutes with right multiplication by `1 ⊗ S q`. -/
theorem commute_lmul_mulRightAntipodeSnd (p q : A) :
    Commute (((Algebra.lmul k (A ⊗[k] A)).comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)) p) (mulRightAntipodeSnd k A q) := by
  apply LinearMap.ext
  intro T
  simp [mul_assoc]

variable (k A) in
/-- The algebra homomorphism `p ⊗ q ↦ (T ↦ (p ⊗ 1) * T * (1 ⊗ S q))` from `A ⊗ A` to the
endomorphisms of `A ⊗ A`. -/
noncomputable def sandwichHom : A ⊗[k] A →ₐ[k] Module.End k (A ⊗[k] A) :=
  Algebra.TensorProduct.lift
    ((Algebra.lmul k (A ⊗[k] A)).comp (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A))
    (mulRightAntipodeSnd k A) commute_lmul_mulRightAntipodeSnd

/-- The value of `Hopf.sandwichHom` on a pure tensor. -/
@[simp]
theorem sandwichHom_tmul (p q : A) (T : A ⊗[k] A) :
    sandwichHom k A (p ⊗ₜ[k] q) T = (p ⊗ₜ[k] (1 : A)) * T * ((1 : A) ⊗ₜ[k] antipode k q) := by
  rw [sandwichHom, Algebra.TensorProduct.lift_tmul]
  simp [mul_assoc]


/-- `Y(X)(1) = (id ⊗ S)(X)`. -/
theorem sandwichHom_one (X : A ⊗[k] A) :
    sandwichHom k A X 1 = (antipode k).lTensor A X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [Algebra.TensorProduct.one_def]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- `Y(X)((S ⊗ S)(T)) = (id ⊗ S)(X * (S ⊗ id)(T))`. -/
theorem sandwichHom_map_antipode (X T : A ⊗[k] A) :
    sandwichHom k A X (TensorProduct.map (antipode k) (antipode k) T) =
      (antipode k).lTensor A (X * (antipode k).rTensor A T) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [antipode_mul_antidistrib]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]

/-- `(id ⊗ S)(τ X) = τ ((S ⊗ id)(X))`. -/
theorem lTensor_antipode_comm (X : A ⊗[k] A) :
    (antipode k).lTensor A (TensorProduct.comm k A A X) =
      TensorProduct.comm k A A ((antipode k).rTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For a universal R-matrix, `Y(R₂₁ R)(R) = (R₂₁)⁻¹ = τ((S ⊗ id)(R))`. -/
theorem IsUniversalRMatrix.sandwichHom_comm_mul {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    sandwichHom k A (TensorProduct.comm k A A R * R) R =
      TensorProduct.comm k A A ((antipode k).rTensor A R) := by
  have h1 : sandwichHom k A R R = 1 := by
    conv_lhs => rw [← hR.map_antipode]
    rw [hR.map_antipode, ← hR.map_antipode, sandwichHom_map_antipode, hR.map_antipode,
      hR.mul_antipode_rTensor, Algebra.TensorProduct.one_def]
    simp
  rw [map_mul, Module.End.mul_apply, h1, sandwichHom_one, lTensor_antipode_comm]

/-! ### The braided antipode -/

variable (k) in
/-- The map `a ⊗ b ↦ (z ↦ b * S (a ▷ z))`, linear in the two-tensor.  At a universal R-matrix
`R = ∑ α ⊗ β` it is the antipode `z ↦ ∑ β S(α ▷ z)` of the transmuted (braided) Hopf algebra. -/
noncomputable def braidedAntipode : A ⊗[k] A →ₗ[k] A →ₗ[k] A :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun a b => LinearMap.mulLeft k b ∘ₗ antipode k ∘ₗ adjoint k a)
      (fun a a' b => by ext z; simp [mul_add])
      (fun c a b => by ext z; simp)
      (fun a b b' => by ext z; simp [add_mul])
      (fun c a b => by ext z; simp))

/-- The value of `Hopf.braidedAntipode` on a pure tensor. -/
theorem braidedAntipode_tmul (a b : A) :
    braidedAntipode k (a ⊗ₜ[k] b) = LinearMap.mulLeft k b ∘ₗ antipode k ∘ₗ adjoint k a := by
  simp [braidedAntipode]

/-- `(id ⊗ (b * ·))(Z) = (1 ⊗ b) * Z`. -/
theorem lTensor_mulLeft (b : A) (Z : A ⊗[k] A) :
    (LinearMap.mulLeft k b).lTensor A Z = ((1 : A) ⊗ₜ[k] b) * Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

variable (k) in
/-- The linear map `(p ⊗ q) ⊗ b ↦ (1 ⊗ b) * (id ⊗ S)((S p ⊗ 1) * X * (q ⊗ 1))`. -/
noncomputable def braidedAux (X : A ⊗[k] A) : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
  TensorProduct.lift
    (((LinearMap.mul k (A ⊗[k] A)).flip ∘ₗ ((antipode k).lTensor A ∘ₗ conjFst k X)).compl₂
      (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap)

/-- The value of `Hopf.braidedAux` on a pure tensor. -/
theorem braidedAux_tmul (X P : A ⊗[k] A) (b : A) :
    braidedAux k X (P ⊗ₜ[k] b) =
      ((1 : A) ⊗ₜ[k] b) * (antipode k).lTensor A (conjFst k X P) := by
  simp [braidedAux]

/-- For `X` commuting with all coproducts, `(id ⊗ S̲_T)(X)` is computed from `(Δ ⊗ id)(T)`. -/
theorem lTensor_braidedAntipode (X : A ⊗[k] A)
    (hX : ∀ y : A, X * comul (R := k) y = comul (R := k) y * X) (T : A ⊗[k] A) :
    (braidedAntipode k T).lTensor A X =
      braidedAux k X ((comul (R := k) (A := A)).rTensor A T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [braidedAntipode_tmul, LinearMap.lTensor_comp, LinearMap.lTensor_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, lTensor_mulLeft,
      lTensor_adjoint_eq_conjFst X hX, LinearMap.rTensor_tmul, braidedAux_tmul]
  | add x y hx hy => simp only [map_add, LinearMap.lTensor_add, LinearMap.add_apply, hx, hy]

/-- `Ω_X(T₁₃ T'₂₃) = (S ⊗ id)(T) * Y(X)(T')`. -/
theorem braidedAux_leg13_mul_leg23 (X T T' : A ⊗[k] A) :
    braidedAux k X (leg13 k T * leg23 k T') =
      (antipode k).rTensor A T * sandwichHom k A X T' := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction T' using TensorProduct.induction_on with
    | zero => simp
    | tmul a' b' =>
      rw [leg13_tmul, leg23_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, braidedAux_tmul, conjFst_tmul,
        LinearMap.rTensor_tmul]
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [mul_assoc]
      | add p q hp hq => simp only [map_add, mul_add, add_mul, LinearMap.add_apply, hp, hq]
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

/-- For a universal R-matrix `R` and `X` commuting with all coproducts,
`(id ⊗ S̲)(X) = R⁻¹ * Y(X)(R)`. -/
theorem IsUniversalRMatrix.lTensor_braidedAntipode {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (X : A ⊗[k] A) (hX : ∀ y : A, X * comul (R := k) y = comul (R := k) y * X) :
    (braidedAntipode k R).lTensor A X = (antipode k).rTensor A R * sandwichHom k A X R := by
  rw [Hopf.lTensor_braidedAntipode X hX, hR.comul_fst, braidedAux_leg13_mul_leg23]

/-- The monodromy `R₂₁ R` of a universal R-matrix commutes with all coproducts. -/
theorem IsUniversalRMatrix.comm_mul_self_mul_comul {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (y : A) :
    TensorProduct.comm k A A R * R * comul (R := k) y =
      comul (R := k) y * (TensorProduct.comm k A A R * R) := by
  have h1 := hR.mul_comul y
  have h2 := congrArg (TensorProduct.comm k A A) h1
  rw [comm_mul, comm_mul] at h2
  simp only [TensorProduct.comm_comm] at h2
  rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

/-- **The braided antipode inverts the monodromy**: for a universal R-matrix `R` with braided
antipode `S̲`, `(id ⊗ S̲)(R₂₁ R) = R⁻¹ (R₂₁)⁻¹`, where `R⁻¹ = (S ⊗ id)(R)`. -/
theorem IsUniversalRMatrix.lTensor_braidedAntipode_comm_mul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    (braidedAntipode k R).lTensor A (TensorProduct.comm k A A R * R) =
      (antipode k).rTensor A R * TensorProduct.comm k A A ((antipode k).rTensor A R) := by
  rw [hR.lTensor_braidedAntipode _ hR.comm_mul_self_mul_comul, hR.sandwichHom_comm_mul]

/-- The braided antipode of a universal R-matrix agrees with the antipode on central elements. -/
theorem IsUniversalRMatrix.braidedAntipode_of_central {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {z : A} (hz : ∀ x : A, x * z = z * x) :
    braidedAntipode k R z = antipode k z := by
  have h : ∀ T : A ⊗[k] A, braidedAntipode k T z = counitLeft k A T * antipode k z := by
    intro T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [braidedAntipode_tmul]
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
        (adjoint_eq_counit_smul_iff_central z).mpr hz a, map_smul, counitLeft_apply]
      simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]
  rw [h, hR.counitLeft_eq_one, one_mul]

end Hopf
