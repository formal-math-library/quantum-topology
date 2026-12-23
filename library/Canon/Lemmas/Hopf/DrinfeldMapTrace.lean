/-
The Drinfeld–Reshetikhin map of a quasitriangular Hopf algebra on trace forms.
-/
import Canon.Lemmas.Hopf.Contraction
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Ribbon

/-!
# The Drinfeld–Reshetikhin map on trace forms

Let `R` be a universal R-matrix of a Hopf algebra `A` with involutive antipode, put
`Q = R₂₁ R` and `F p = (id ⊗ p) Q`. A trace form is a linear form `p` with `p (a b) = p (b a)`;
the character of a representation is one. The trace forms are closed under the convolution
product and under composition with the antipode, and for trace forms `p`, `q`

* `Hopf.IsUniversalRMatrix.contractSnd_monodromy_comm`: `F p` is central;
* `Hopf.IsUniversalRMatrix.contractSnd_monodromy_convMul`: `F (f * q) = F f * F q` for every
  linear form `f`;
* `Hopf.IsUniversalRMatrix.apply_contractSnd_monodromy_symm`: `p (F q) = q (F p)`.

Moreover `ε (F f) = f 1` for every linear form and `F ε = 1`.
-/

open TensorProduct Coalgebra HopfAlgebra WithConv

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The tensor product of two trace forms is a trace form on `A ⊗ A`. -/
theorem mul'_map_mul_comm {p q : A →ₗ[k] k} (hp : ∀ a b, p (a * b) = p (b * a))
    (hq : ∀ a b, q (a * b) = q (b * a)) (X Y : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map p q (X * Y)) =
      LinearMap.mul' k k (TensorProduct.map p q (Y * X)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' hX hX' => simp only [add_mul, mul_add, map_add, hX, hX']
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' hY hY' => simp only [add_mul, mul_add, map_add, hY, hY']
    | tmul c d => simp [hp a c, hq b d]

/-- The convolution product of two trace forms is a trace form. -/
theorem traceForm_convMul {p q : A →ₗ[k] k} (hp : ∀ a b, p (a * b) = p (b * a))
    (hq : ∀ a b, q (a * b) = q (b * a)) (a b : A) :
    (toConv p * toConv q).ofConv (a * b) = (toConv p * toConv q).ofConv (b * a) := by
  simp only [LinearMap.convMul_apply, Bialgebra.comul_mul]
  exact mul'_map_mul_comm hp hq _ _

/-- A trace form composed with the antipode is a trace form. -/
theorem traceForm_comp_antipode {p : A →ₗ[k] k} (hp : ∀ a b, p (a * b) = p (b * a)) (a b : A) :
    (p ∘ₗ antipode k) (a * b) = (p ∘ₗ antipode k) (b * a) := by
  simp [antipode_mul_antidistrib, hp]

/-- `∑ ε(x₂) x₁ = x`. -/
theorem sum_counit_right_smul (x : A) :
    ∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).right i) • (ℛ k x).left i = x := by
  simpa [map_sum, -sum_tmul_counit_eq] using
    congrArg (TensorProduct.rid k A) (sum_tmul_counit_eq (R := k) (ℛ k x))

/-- `∑ Δ(x₁) (1 ⊗ S x₂) = x ⊗ 1`. -/
theorem sum_comul_mul_one_tmul_antipode (x : A) :
    ∑ i ∈ (ℛ k x).index, comul (R := k) ((ℛ k x).left i) *
      ((1 : A) ⊗ₜ[k] antipode k ((ℛ k x).right i)) = x ⊗ₜ[k] (1 : A) := by
  have h1 : ∀ y z : A, comul (R := k) y * ((1 : A) ⊗ₜ[k] antipode k z) =
      (LinearMap.mul' k A ∘ₗ (antipode k).lTensor A).lTensor A
        (TensorProduct.assoc k A A A (comul (R := k) y ⊗ₜ[k] z)) := by
    intro y z
    rw [← (ℛ k y).eq]
    simp [Finset.sum_mul, map_sum, TensorProduct.sum_tmul]
  have h := Coalgebra.coassoc_apply (R := k) x
  rw [← (ℛ k x).eq] at h
  simp only [h1, ← map_sum]
  rw [map_sum] at h
  simp only [LinearMap.rTensor_tmul] at h
  rw [h, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, mul_antipode_lTensor_comul_apply,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul, sum_counit_right_smul]

/-- If the antipode is an involution, `∑ S(x₂) x₁ = ε(x) 1`. -/
theorem mul'_comm_lTensor_antipode_eq_algebraMap (hS : ∀ x : A, antipode k (antipode k x) = x)
    (x : A) :
    LinearMap.mul' k A (TensorProduct.comm k A A ((antipode k).lTensor A (comul x))) =
      algebraMap k A (counit x) := by
  have h := congrArg (antipode k) (sum_antipode_mul_eq_algebraMap_counit (ℛ k x))
  rw [map_sum, antipode_algebraMap] at h
  conv_lhs => rw [← (ℛ k x).eq]
  simpa [antipode_mul_antidistrib, hS] using h

/-- If the antipode is an involution, `∑ (1 ⊗ S x₂) Δ(x₁) = x ⊗ 1`. -/
theorem sum_one_tmul_antipode_mul_comul (hS : ∀ x : A, antipode k (antipode k x) = x) (x : A) :
    ∑ i ∈ (ℛ k x).index, ((1 : A) ⊗ₜ[k] antipode k ((ℛ k x).right i)) *
      comul (R := k) ((ℛ k x).left i) = x ⊗ₜ[k] (1 : A) := by
  have h1 : ∀ y z : A, ((1 : A) ⊗ₜ[k] antipode k z) * comul (R := k) y =
      (LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
        (antipode k).lTensor A).lTensor A
        (TensorProduct.assoc k A A A (comul (R := k) y ⊗ₜ[k] z)) := by
    intro y z
    rw [← (ℛ k y).eq]
    simp [Finset.mul_sum, map_sum, TensorProduct.sum_tmul]
  have h := Coalgebra.coassoc_apply (R := k) x
  rw [← (ℛ k x).eq] at h
  simp only [h1, ← map_sum]
  rw [map_sum] at h
  simp only [LinearMap.rTensor_tmul] at h
  rw [h, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    mul'_comm_lTensor_antipode_eq_algebraMap hS,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul, sum_counit_right_smul]

/-- Contracting the second leg commutes with left multiplication in the first leg. -/
theorem contractSnd_tmul_one_mul (z : A) (p : A →ₗ[k] k) (X : A ⊗[k] A) :
    contractSnd k ((z ⊗ₜ[k] (1 : A)) * X) p = z * contractSnd k X p := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [mul_add, hX, hY]
  | tmul a b => simp

/-- Contracting the second leg commutes with right multiplication in the first leg. -/
theorem contractSnd_mul_tmul_one (z : A) (p : A →ₗ[k] k) (X : A ⊗[k] A) :
    contractSnd k (X * (z ⊗ₜ[k] (1 : A))) p = contractSnd k X p * z := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [add_mul, hX, hY]
  | tmul a b => simp

/-- Contraction of the second leg against a trace form is cyclic in that leg. -/
theorem contractSnd_mul_one_tmul {p : A →ₗ[k] k} (hp : ∀ a b, p (a * b) = p (b * a)) (w : A)
    (X : A ⊗[k] A) :
    contractSnd k (X * ((1 : A) ⊗ₜ[k] w)) p = contractSnd k (((1 : A) ⊗ₜ[k] w) * X) p := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [add_mul, mul_add, hX, hY]
  | tmul a b => simp [hp b w]

/-- A two-tensor commuting with the coproduct contracts against trace forms to central elements,
when the antipode is an involution. -/
theorem contractSnd_comm_of_commute_comul (hS : ∀ x : A, antipode k (antipode k x) = x)
    {Q : A ⊗[k] A} (hQ : ∀ x : A, Q * comul (R := k) x = comul (R := k) x * Q)
    {p : A →ₗ[k] k} (hp : ∀ a b, p (a * b) = p (b * a)) (x : A) :
    x * contractSnd k Q p = contractSnd k Q p * x := by
  rw [← contractSnd_tmul_one_mul, ← contractSnd_mul_tmul_one]
  conv_lhs => rw [← sum_one_tmul_antipode_mul_comul hS x]
  conv_rhs => rw [← sum_comul_mul_one_tmul_antipode (k := k) x]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← hQ, ← contractSnd_mul_one_tmul hp, mul_assoc]

/-- Contracting the third leg: `x ⊗ z ↦ q z • x`. -/
private noncomputable def contractThd (q : A →ₗ[k] k) : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
  (TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ q.lTensor (A ⊗[k] A)

/-- Contracting the third factor commutes with multiplication by the first two. -/
private theorem contractThd_leg12_mul_mul (q : A →ₗ[k] k) (X Y : A ⊗[k] A)
    (W : (A ⊗[k] A) ⊗[k] A) :
    contractThd q (leg12 k X * W * leg12 k Y) = X * contractThd q W * Y := by
  induction W using TensorProduct.induction_on with
  | zero => simp
  | add V W hV hW => simp [mul_add, add_mul, hV, hW]
  | tmul U z => simp [contractThd, leg12_apply]

/-- Contracting the third factor of a tensor placed in factors one and three contracts its second
factor. -/
private theorem contractThd_leg13 (q : A →ₗ[k] k) (X : A ⊗[k] A) :
    contractThd q (leg13 k X) = contractSnd k X q ⊗ₜ[k] (1 : A) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [add_tmul, hX, hY]
  | tmul a b => simp [contractThd, TensorProduct.smul_tmul']

/-- Contracting both factors of a split second factor is contracting with the convolution. -/
private theorem contractSnd_contractThd_comulSnd (f q : A →ₗ[k] k) (X : A ⊗[k] A) :
    contractSnd k (contractThd q (comulSnd k A X)) f =
      contractSnd k X (toConv f * toConv q).ofConv := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [hX, hY]
  | tmul a b =>
    rw [comulSnd_apply, LinearMap.lTensor_tmul, contractSnd_tmul, LinearMap.convMul_apply,
      ← (ℛ k b).eq]
    simp [contractThd, tmul_sum, map_sum, Finset.sum_smul, smul_smul, mul_comm]

variable {R : A ⊗[k] A}

/-- `(id ⊗ Δ)(R₂₁ R) = R₂₁ (R₂₁ R)₁₃ R₁₂`. -/
theorem IsUniversalRMatrix.comulSnd_monodromy (hR : IsUniversalRMatrix k R) :
    comulSnd k A (TensorProduct.comm k A A R * R) =
      leg12 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R * R) *
        leg12 k R := by
  have h1 : comulSnd k A R = leg13 k R * leg12 k R := by
    rw [comulSnd_apply, hR.comul_snd]
  have h2 : comulFst k A R = leg13 k R * leg23 k R := by
    rw [comulFst_apply, hR.comul_fst]
  have h3 := congrArg (rotRight k A) h2
  rw [rotRight_comulFst, map_mul, rotRight_leg13, rotRight_leg23] at h3
  rw [map_mul, h1, h3, map_mul]
  simp only [mul_assoc]

/-- On trace forms the Drinfeld–Reshetikhin map has central values. -/
theorem IsUniversalRMatrix.contractSnd_monodromy_comm (hR : IsUniversalRMatrix k R)
    (hS : ∀ x : A, antipode k (antipode k x) = x) {p : A →ₗ[k] k}
    (hp : ∀ a b, p (a * b) = p (b * a)) (x : A) :
    x * contractSnd k (TensorProduct.comm k A A R * R) p =
      contractSnd k (TensorProduct.comm k A A R * R) p * x :=
  contractSnd_comm_of_commute_comul hS hR.comm_mul_mul_comul hp x

/-- The Drinfeld–Reshetikhin map sends the convolution product of a linear form and a trace form
to the product of their images. -/
theorem IsUniversalRMatrix.contractSnd_monodromy_convMul (hR : IsUniversalRMatrix k R)
    (hS : ∀ x : A, antipode k (antipode k x) = x) (f : A →ₗ[k] k) {q : A →ₗ[k] k}
    (hq : ∀ a b, q (a * b) = q (b * a)) :
    contractSnd k (TensorProduct.comm k A A R * R) (toConv f * toConv q).ofConv =
      contractSnd k (TensorProduct.comm k A A R * R) f *
        contractSnd k (TensorProduct.comm k A A R * R) q := by
  have hc := hR.contractSnd_monodromy_comm hS hq
  have h : ∀ X : A ⊗[k] A,
      X * (contractSnd k (TensorProduct.comm k A A R * R) q ⊗ₜ[k] (1 : A)) =
        (contractSnd k (TensorProduct.comm k A A R * R) q ⊗ₜ[k] (1 : A)) * X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => rw [add_mul, mul_add, hX, hY]
    | tmul a b => simp [hc a]
  rw [← contractSnd_contractThd_comulSnd f q, hR.comulSnd_monodromy, contractThd_leg12_mul_mul,
    contractThd_leg13, h, mul_assoc, contractSnd_tmul_one_mul, hc]

/-- The counit of the image of a linear form under the Drinfeld–Reshetikhin map is its value
at `1`. -/
theorem IsUniversalRMatrix.counit_contractSnd_monodromy (hR : IsUniversalRMatrix k R)
    (f : A →ₗ[k] k) :
    counit (R := k) (contractSnd k (TensorProduct.comm k A A R * R) f) = f 1 := by
  have h : ∀ X : A ⊗[k] A, counit (R := k) (contractSnd k X f) = f (counitLeft k A X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp [mul_comm]
  rw [h, map_mul, counitLeft_comm, hR.counitRight_eq_one, hR.counitLeft_eq_one, mul_one]

/-- The Drinfeld–Reshetikhin map sends the counit to `1`. -/
theorem IsUniversalRMatrix.contractSnd_monodromy_counit (hR : IsUniversalRMatrix k R) :
    contractSnd k (TensorProduct.comm k A A R * R) (counit (R := k) (A := A)) = 1 := by
  have h : ∀ X : A ⊗[k] A,
      contractSnd k X (counit (R := k) (A := A)) = counitRight k A X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp
  have h2 : ∀ X : A ⊗[k] A,
      counitRight k A (TensorProduct.comm k A A X) = counitLeft k A X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp
  rw [h, map_mul, h2, hR.counitRight_eq_one, hR.counitLeft_eq_one, mul_one]

/-- The pairing of trace forms by the monodromy is symmetric: `p (F q) = q (F p)`. -/
theorem IsUniversalRMatrix.apply_contractSnd_monodromy_symm {p q : A →ₗ[k] k}
    (hp : ∀ a b, p (a * b) = p (b * a)) (hq : ∀ a b, q (a * b) = q (b * a)) :
    p (contractSnd k (TensorProduct.comm k A A R * R) q) =
      q (contractSnd k (TensorProduct.comm k A A R * R) p) := by
  have h1 : ∀ (f g : A →ₗ[k] k) (X : A ⊗[k] A),
      f (contractSnd k X g) = LinearMap.mul' k k (TensorProduct.map f g X) := by
    intro f g X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp [mul_comm]
  have h2 : ∀ X : A ⊗[k] A, LinearMap.mul' k k (TensorProduct.map q p X) =
      LinearMap.mul' k k (TensorProduct.map p q (TensorProduct.comm k A A X)) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp [mul_comm]
  rw [h1, h1, h2, comm_mul, TensorProduct.comm_comm, mul'_map_mul_comm hp hq]

end Hopf
