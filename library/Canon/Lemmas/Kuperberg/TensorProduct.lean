/-
Kuperberg's rule for the tensor product of two Hopf algebras.
-/
import Canon.Kuperberg.Invariant
import Canon.Lemmas.Kuperberg.Duality
import Canon.Lemmas.Manifold3.HeegaardCode
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Kuperberg's invariant of a tensor product of Hopf algebras

Let `A` and `B` be Hopf algebras over `k`. Their tensor product is a Hopf algebra: products,
coproducts and antipodes are taken factor by factor. For an element `ΛA ⊗ ΛB` on the lower
circles and the form `μA ⊗ μB` on the upper circles, every tensor in Kuperberg's rule is the
tensor product of the corresponding tensors of `A` and `B`, so the scalar of a code is the
product of the two scalars. Tensor products of integrals are integrals, so a Heegaard diagram
of a closed oriented 3-manifold gives for `A ⊗ B` the product of its values for `A` and `B`.

## Main results

* `Kuperberg.codeValue_tmul`: the value of a code for `A ⊗ B` is the product of its values for
  `A` and `B`.
* `Hopf.IsInvolutory.tensorProduct`, `Hopf.IsLeftIntegral.tmul`,
  `Hopf.IsLeftIntegralOn.dualDistrib`: the tensor product of involutory Hopf algebras is
  involutory, and tensor products of left integrals in and on the factors are left integrals
  in and on the tensor product.
* `Kuperberg.isValue_mul_codeValue`: for two normalised pairs of integrals, the product of the
  values of a code of a Heegaard diagram of `M` is a value of `M` for `A ⊗ B`.
* `Kuperberg.IsValue.exists_isValue_mul`, `Kuperberg.IsValue.mul_of_forall_eq`: the same for
  the relation `Kuperberg.IsValue`.
-/

open WithConv TensorProduct Module Coalgebra

namespace Kuperberg

open IsValue (codeValue)

section Forms

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [HopfAlgebra k A]
  [HopfAlgebra k B]

/-- Two tensor products of linear forms applied to the two halves of a tensor of `A ⊗ A` and a
tensor of `B ⊗ B`, after the exchange of the middle factors. -/
theorem mul'_map_dualDistrib_tensorTensorTensorComm (φ₁ φ₂ : A →ₗ[k] k) (ψ₁ ψ₂ : B →ₗ[k] k)
    (s : A ⊗[k] A) (t : B ⊗[k] B) :
    LinearMap.mul' k k (TensorProduct.map (dualDistrib k A B (φ₁ ⊗ₜ ψ₁))
        (dualDistrib k A B (φ₂ ⊗ₜ ψ₂))
        (AlgebraTensorModule.tensorTensorTensorComm k k k k A A B B (s ⊗ₜ t))) =
      LinearMap.mul' k k (TensorProduct.map φ₁ φ₂ s) *
        LinearMap.mul' k k (TensorProduct.map ψ₁ ψ₂ t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ a₂ =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ => simp; ring
    | add t t' h h' => simp only [tmul_add, map_add, h, h', mul_add]
  | add s s' h h' => simp only [add_tmul, map_add, h, h', add_mul]

/-- The convolution product of two tensor products of linear forms is the tensor product of the
convolution products. -/
theorem dualDistrib_convMul (φ₁ φ₂ : WithConv (A →ₗ[k] k)) (ψ₁ ψ₂ : WithConv (B →ₗ[k] k)) :
    toConv (dualDistrib k A B (φ₁.ofConv ⊗ₜ ψ₁.ofConv)) *
        toConv (dualDistrib k A B (φ₂.ofConv ⊗ₜ ψ₂.ofConv)) =
      toConv (dualDistrib k A B ((φ₁ * φ₂).ofConv ⊗ₜ (ψ₁ * ψ₂).ofConv)) := by
  ext a b
  exact mul'_map_dualDistrib_tensorTensorTensorComm _ _ _ _ _ _

/-- The unit of the convolution algebra of linear forms on a tensor product is the tensor
product of the units: the counit of the tensor product is the product of the counits. -/
theorem dualDistrib_conv_one :
    toConv (dualDistrib k A B ((1 : WithConv (A →ₗ[k] k)).ofConv ⊗ₜ
      (1 : WithConv (B →ₗ[k] k)).ofConv)) = 1 := by
  ext a b
  simp [mul_comm]

/-- The convolution product of a list of tensor products of linear forms is the tensor product
of the two convolution products. -/
theorem prod_map_dualDistrib {X : Type*} (φ : X → WithConv (A →ₗ[k] k))
    (ψ : X → WithConv (B →ₗ[k] k)) (c : List X) :
    (c.map fun x => toConv (dualDistrib k A B ((φ x).ofConv ⊗ₜ (ψ x).ofConv))).prod =
      toConv (dualDistrib k A B ((c.map φ).prod.ofConv ⊗ₜ (c.map ψ).prod.ofConv)) := by
  induction c with
  | nil => simpa using dualDistrib_conv_one.symm
  | cons x c ih => rw [List.map_cons, List.prod_cons, ih, dualDistrib_convMul]; simp

/-- The product of a list of pure tensors is the pure tensor of the two products. -/
theorem prod_map_tmul {X : Type*} (u : X → A) (w : X → B) (c : List X) :
    (c.map fun x => u x ⊗ₜ[k] w x).prod = (c.map u).prod ⊗ₜ (c.map w).prod := by
  induction c with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons x c ih => simp [ih]

/-- A coordinate form of the tensor product of two bases is the tensor product of the coordinate
forms. -/
theorem coord_tensorProduct {ι κ : Type*} (bA : Basis ι k A) (bB : Basis κ k B) (i : ι × κ) :
    (bA.tensorProduct bB).coord i = dualDistrib k A B (bA.coord i.1 ⊗ₜ bB.coord i.2) := by
  obtain ⟨i, j⟩ := i
  ext a b
  simp [mul_comm]

/-- The identity or the antipode of a tensor product of Hopf algebras, on a pure tensor. -/
theorem ite_antipode_tmul (p : Prop) [Decidable p] (u : A) (w : B) :
    (if p then LinearMap.id else HopfAlgebra.antipode k : A ⊗[k] B →ₗ[k] A ⊗[k] B) (u ⊗ₜ w) =
      (if p then LinearMap.id else HopfAlgebra.antipode k : A →ₗ[k] A) u ⊗ₜ
        (if p then LinearMap.id else HopfAlgebra.antipode k : B →ₗ[k] B) w := by
  by_cases h : p <;> simp [h]

end Forms

section Code

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [HopfAlgebra k A]
  [HopfAlgebra k B] {ι κ X : Type*}

/-- The weight of the lower circles for the tensor product of two Hopf algebras is the product
of the two weights. -/
theorem circleWeight_lower_tmul (bA : Basis ι k A) (bB : Basis κ k B) (ΛA : A) (ΛB : B)
    (lower : List (List X)) (a : X → ι × κ) :
    circleWeight (fun (v : A ⊗[k] B) (F : WithConv (A ⊗[k] B →ₗ[k] k)) => F v)
        (lower.map fun c => (ΛA ⊗ₜ[k] ΛB, c))
        (fun x => toConv ((bA.tensorProduct bB).coord (a x))) =
      circleWeight (fun (v : A) (F : WithConv (A →ₗ[k] k)) => F v) (lower.map fun c => (ΛA, c))
          (fun x => toConv (bA.coord (a x).1)) *
        circleWeight (fun (v : B) (F : WithConv (B →ₗ[k] k)) => F v) (lower.map fun c => (ΛB, c))
          (fun x => toConv (bB.coord (a x).2)) := by
  simp only [circleWeight, List.map_map, Function.comp_def]
  rw [← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [coord_tensorProduct]
  rw [prod_map_dualDistrib (fun x => toConv (bA.coord (a x).1))
    (fun x => toConv (bB.coord (a x).2)) c]
  rfl

/-- The weight of the upper circles for the tensor product of two Hopf algebras is the product
of the two weights. -/
theorem circleWeight_upper_tmul (bA : Basis ι k A) (bB : Basis κ k B)
    (μA : A →ₗ[k] k) (μB : B →ₗ[k] k) (upper : List (List X)) (ε : X → ℤˣ) (a : X → ι × κ) :
    circleWeight (fun (φ : A ⊗[k] B →ₗ[k] k) (h : A ⊗[k] B) => φ h)
        (upper.map fun c => (dualDistrib k A B (μA ⊗ₜ μB), c))
        (fun x => (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k)
          ((bA.tensorProduct bB) (a x))) =
      circleWeight (fun (φ : A →ₗ[k] k) (h : A) => φ h) (upper.map fun c => (μA, c))
          (fun x => (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k) (bA (a x).1)) *
        circleWeight (fun (φ : B →ₗ[k] k) (h : B) => φ h) (upper.map fun c => (μB, c))
          (fun x => (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k) (bB (a x).2)) := by
  simp only [circleWeight, List.map_map, Function.comp_def]
  rw [← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Basis.tensorProduct_apply', ite_antipode_tmul]
  rw [prod_map_tmul, dualDistrib_apply]

variable [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X]

/-- **Tensor products of Hopf algebras.** The value of a code for the tensor product of two Hopf
algebras, with the tensor product of the two elements on the lower circles and the tensor
product of the two forms on the upper circles, is the product of the values of the code for the
two Hopf algebras. -/
theorem codeValue_tmul (bA : Basis ι k A) (bB : Basis κ k B) (ΛA : A) (ΛB : B)
    (μA : A →ₗ[k] k) (μB : B →ₗ[k] k) (lower upper : List (List X)) (ε : X → ℤˣ) :
    codeValue (bA.tensorProduct bB) (ΛA ⊗ₜ[k] ΛB) (dualDistrib k A B (μA ⊗ₜ μB)) lower upper ε =
      codeValue bA ΛA μA lower upper ε * codeValue bB ΛB μB lower upper ε := by
  unfold codeValue contraction
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← (Equiv.arrowProdEquivProdArrow X (fun _ => ι) (fun _ => κ)).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [circleWeight_lower_tmul, circleWeight_upper_tmul]
  simp only [Equiv.arrowProdEquivProdArrow_apply]
  ring

end Code

end Kuperberg

namespace Hopf

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [HopfAlgebra k A]
  [HopfAlgebra k B]

/-- The tensor product of two involutory Hopf algebras is involutory. -/
theorem IsInvolutory.tensorProduct (hA : IsInvolutory k A) (hB : IsInvolutory k B) :
    IsInvolutory k (A ⊗[k] B) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hA a, hB b]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The tensor product of two left integrals is a left integral in the tensor product. -/
theorem IsLeftIntegral.tmul {ΛA : A} {ΛB : B} (hA : IsLeftIntegral k ΛA)
    (hB : IsLeftIntegral k ΛB) : IsLeftIntegral k (ΛA ⊗ₜ[k] ΛB) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, hA a, hB b, TensorProduct.counit_tmul,
      smul_tmul_smul, smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [add_mul, map_add, add_smul, hx, hy]

/-- The tensor product of two linear forms applied to the second halves of a tensor of `A ⊗ A`
and a tensor of `B ⊗ B`, after the exchange of the middle factors. -/
theorem rid_lTensor_dualDistrib_tensorTensorTensorComm (μA : A →ₗ[k] k) (μB : B →ₗ[k] k)
    (s : A ⊗[k] A) (t : B ⊗[k] B) :
    TensorProduct.rid k (A ⊗[k] B) ((dualDistrib k A B (μA ⊗ₜ μB)).lTensor (A ⊗[k] B)
        (AlgebraTensorModule.tensorTensorTensorComm k k k k A A B B (s ⊗ₜ t))) =
      TensorProduct.rid k A (μA.lTensor A s) ⊗ₜ TensorProduct.rid k B (μB.lTensor B t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ a₂ =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ => simp [smul_tmul', smul_smul, mul_comm]
    | add t t' h h' => simp only [tmul_add, map_add, h, h']
  | add s s' h h' => simp only [add_tmul, map_add, h, h']

/-- The tensor product of two left integrals on Hopf algebras is a left integral on the tensor
product. -/
theorem IsLeftIntegralOn.dualDistrib {μA : A →ₗ[k] k} {μB : B →ₗ[k] k}
    (hA : IsLeftIntegralOn k μA) (hB : IsLeftIntegralOn k μB) :
    IsLeftIntegralOn k (TensorProduct.dualDistrib k A B (μA ⊗ₜ μB)) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comul_tmul, rid_lTensor_dualDistrib_tensorTensorTensorComm, hA a, hB b,
      dualDistrib_apply, Algebra.TensorProduct.one_def, smul_tmul_smul]
  | add x y hx hy => simp only [map_add, add_smul, hx, hy]

end Hopf

namespace Kuperberg

open IsValue (codeValue)
open scoped Manifold ContDiff

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [HopfAlgebra k A] [HopfAlgebra k B]
  [FiniteDimensional k A] [FiniteDimensional k B]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- For two finite-dimensional involutory Hopf algebras whose dimensions are not zero in the
field, with normalised pairs of integrals, the product of the two values of a code of a Heegaard
diagram of `M` is a value of Kuperberg's invariant of `M` for the tensor product. -/
theorem isValue_mul_codeValue (hSA : Hopf.IsInvolutory k A) (hSB : Hopf.IsInvolutory k B)
    (hdA : (finrank k A : k) ≠ 0) (hdB : (finrank k B : k) ≠ 0) (h3 : finrank ℝ E = 3)
    (hM : CompactSpace M) (hI : BoundarylessManifold I M) {o : Manifold.Orientation I M}
    {ΛA : A} {μA : A →ₗ[k] k} (hΛA : Hopf.IsLeftIntegral k ΛA)
    (hμA : Hopf.IsLeftIntegralOn k μA) (h1A : μA ΛA = 1)
    {ΛB : B} {μB : B →ₗ[k] k} (hΛB : Hopf.IsLeftIntegral k ΛB)
    (hμB : Hopf.IsLeftIntegralOn k μB) (h1B : μB ΛB = 1)
    {nA nB : ℕ} (bA : Basis (Fin nA) k A) (bB : Basis (Fin nB) k B)
    {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {c : ℕ}
    {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}
    (hc : Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    IsValue k (A ⊗[k] B) o
      (codeValue bA ΛA μA (List.ofFn lower) (List.ofFn upper) ε *
        codeValue bB ΛB μB (List.ofFn lower) (List.ofFn upper) ε) := by
  classical
  refine ⟨hSA.tensorProduct hSB, ?_, h3, hM, hI, ΛA ⊗ₜ[k] ΛB,
    dualDistrib k A B (μA ⊗ₜ μB), hΛA.tmul hΛB, hμA.dualDistrib hμB,
    by rw [dualDistrib_apply, h1A, h1B, mul_one],
    nA * nB, (bA.tensorProduct bB).reindex finProdFinEquiv, g, H₁, H₂, α, β, c, lower, upper, ε,
    hc, ?_⟩
  · rw [finrank_tensorProduct, Nat.cast_mul]
    exact mul_ne_zero hdA hdB
  · rw [← codeValue_tmul]
    exact codeValue_eq_of_basis _ _ _ _ _ _ _ hc.count_lower hc.count_upper

/-- If `zA` is a value of `M` for `A` and `B` has a value on `M`, then the diagram which gives
`zA` gives a value `z` of `M` for `B` such that `zA * z` is a value of `M` for the tensor
product of the two Hopf algebras. -/
theorem IsValue.exists_isValue_mul {o : Manifold.Orientation I M} {zA zB : k}
    (hA : IsValue k A o zA) (hB : IsValue k B o zB) :
    ∃ z, IsValue k B o z ∧ IsValue k (A ⊗[k] B) o (zA * z) := by
  obtain ⟨hSA, hdA, h3, hM, hI, ΛA, μA, hΛA, hμA, h1A, nA, bA, g, H₁, H₂, α, β, c, lower, upper,
    ε, hc, rfl⟩ := hA
  obtain ⟨hSB, hdB, -, -, -, ΛB, μB, hΛB, hμB, h1B, nB, bB, -⟩ := hB
  exact ⟨codeValue bB ΛB μB (List.ofFn lower) (List.ofFn upper) ε,
    ⟨hSB, hdB, h3, hM, hI, ΛB, μB, hΛB, hμB, h1B, nB, bB, g, H₁, H₂, α, β, c, lower, upper, ε,
      hc, rfl⟩,
    isValue_mul_codeValue hSA hSB hdA hdB h3 hM hI hΛA hμA h1A hΛB hμB h1B bA bB hc⟩

/-- If `zA` is a value of `M` for `A` and `zB` is the only value of `M` for `B`, then `zA * zB`
is a value of `M` for the tensor product of the two Hopf algebras. -/
theorem IsValue.mul_of_forall_eq {o : Manifold.Orientation I M} {zA zB : k}
    (hA : IsValue k A o zA) (hB : IsValue k B o zB) (hu : ∀ z, IsValue k B o z → z = zB) :
    IsValue k (A ⊗[k] B) o (zA * zB) := by
  obtain ⟨z, hz, h⟩ := hA.exists_isValue_mul hB
  rwa [hu z hz] at h

end Kuperberg
