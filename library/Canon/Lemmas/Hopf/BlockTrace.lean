/-
The trace form of an irreducible matrix representation times the trace form composed with the
antipode, evaluated at a normalised integral.
-/
import Canon.Lemmas.Hopf.Maschke
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis

/-!
# Schur orthogonality for one block

Let `H` be a Hopf algebra over `k` with a left integral `Λ` of counit `1` and let `ρ` map `H`
onto a matrix algebra over `k`. The averaging operator `M ↦ ∑ ρ Λ₁ * M * ρ (S Λ₂)` takes values in
the scalar matrices and fixes `1`, so its trace is `1`; that trace is `∑ tr (ρ Λ₁) tr (ρ (S Λ₂))`.

* `Hopf.convMul_trace_antipode_apply_integral`: the convolution product of `tr ∘ ρ` and
  `tr ∘ ρ ∘ S` takes the value `1` at `Λ`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {d : Type*} [Fintype d]
  [DecidableEq d]

/-- The operator `a ⊗ b ↦ ρ a * M * ρ b` on `A ⊗ A`, for a matrix `M`. -/
private noncomputable def sandwichHom (ρ : A →ₐ[k] Matrix d d k) (M : Matrix d d k) :
    A ⊗[k] A →ₗ[k] Matrix d d k :=
  LinearMap.mul' k (Matrix d d k) ∘ₗ
    TensorProduct.map (LinearMap.mulRight k M ∘ₗ ρ.toLinearMap) ρ.toLinearMap

/-- On a simple tensor `a ⊗ b` the sandwich map gives `ρ a * M * ρ b`. -/
private theorem sandwichHom_tmul (ρ : A →ₐ[k] Matrix d d k) (M : Matrix d d k) (a b : A) :
    sandwichHom ρ M (a ⊗ₜ[k] b) = ρ a * M * ρ b :=
  rfl

/-- For a homomorphism `ρ` of a Hopf algebra onto a matrix algebra and a left integral `Λ` of
counit `1`, the product `χ * (χ ∘ S)` of the trace form `χ = tr ∘ ρ` with its antipode takes the
value `1` at `Λ`. -/
theorem convMul_trace_antipode_apply_integral [Nonempty d] (ρ : A →ₐ[k] Matrix d d k)
    (hρ : Function.Surjective ρ) {Λ : A}
    (hΛ : ∀ x : A, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1) :
    (toConv (Matrix.traceLinearMap d k k ∘ₗ ρ.toLinearMap) *
      toConv (Matrix.traceLinearMap d k k ∘ₗ ρ.toLinearMap ∘ₗ antipode k)).ofConv Λ = 1 := by
  set u := (antipode k).lTensor A (comul (R := k) Λ) with hu
  -- the averages are scalar matrices
  have hcomm : ∀ M h, ρ h * sandwichHom ρ M u = sandwichHom ρ M u * ρ h := by
    intro M h
    have h2 : ∀ w, sandwichHom ρ M ((h ⊗ₜ[k] (1 : A)) * w) = ρ h * sandwichHom ρ M w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [sandwichHom_tmul, mul_assoc]
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    have h3 : ∀ w, sandwichHom ρ M (w * ((1 : A) ⊗ₜ[k] h)) = sandwichHom ρ M w * ρ h := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [sandwichHom_tmul, mul_assoc]
      | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    rw [← h2, tmul_one_mul_lTensor_antipode_comul hΛ h, h3]
  have hscalar : ∀ M, ∃ c, sandwichHom ρ M u = Matrix.scalar d c := by
    intro M
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
      (M := sandwichHom ρ M u) fun i j _ => by
        obtain ⟨h, hh⟩ := hρ (Matrix.single i j (1 : k))
        rw [← hh]
        exact hcomm M h
    exact ⟨c, hc.symm⟩
  -- the trace of the averaging operator
  have htrace : ∀ w, (∑ i, ∑ j, sandwichHom ρ (Matrix.single i j 1) w i j) =
      LinearMap.mul' k k (TensorProduct.map (Matrix.traceLinearMap d k k ∘ₗ ρ.toLinearMap)
        (Matrix.traceLinearMap d k k ∘ₗ ρ.toLinearMap) w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [sandwichHom_tmul, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul_sum, ite_and]
    | add x y hx hy => simp only [map_add, Matrix.add_apply, Finset.sum_add_distrib, hx, hy]
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hentry : ∀ i j, sandwichHom ρ (Matrix.single i j 1) u i j =
      if i = j then sandwichHom ρ (Matrix.single i i 1) u i₀ i₀ else 0 := by
    intro i j
    obtain ⟨c, hc⟩ := hscalar (Matrix.single i j 1)
    rcases eq_or_ne i j with rfl | hij
    · simp [hc]
    · simp [hc, hij]
  have hone : sandwichHom ρ 1 u = 1 := by
    have h2 : sandwichHom ρ 1 = ρ.toLinearMap ∘ₗ LinearMap.mul' k A := by
      refine TensorProduct.ext' fun a b => ?_
      simp [sandwichHom_tmul]
    rw [h2, LinearMap.comp_apply, mul'_lTensor_antipode_comul, h1, one_smul]
    simp
  have hsum : ∑ i, sandwichHom ρ (Matrix.single i i 1) u i₀ i₀ = 1 := by
    have hM : (1 : Matrix d d k) = ∑ i, Matrix.single i i 1 := by
      ext a b
      simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
    have h2 : ∀ w, ∑ i, sandwichHom ρ (Matrix.single i i 1) w = sandwichHom ρ 1 w := by
      intro w
      conv_rhs => rw [hM]
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [sandwichHom_tmul, Finset.mul_sum, Finset.sum_mul]
      | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    rw [← Matrix.sum_apply, h2, hone, Matrix.one_apply_eq]
  rw [LinearMap.convMul_apply, ← hsum]
  have h4 := htrace u
  simp only [hentry, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h4
  rw [h4, hu, ← LinearMap.comp_apply (TensorProduct.map _ _) ((antipode k).lTensor A),
    LinearMap.map_comp_lTensor]
  rfl

end Hopf
