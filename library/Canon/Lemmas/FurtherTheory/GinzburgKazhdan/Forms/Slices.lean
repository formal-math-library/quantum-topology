/-
The weights of a form on a tensor product, read on slices.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Tensor
import Mathlib.LinearAlgebra.Lagrange

/-!
# Weights on slices

If an operator separates finitely many characters, a form on a module has its weights among them as
soon as its pullbacks along linear maps with spanning images do, for example the restrictions of a
form on `A ⊗[O] B` to the slices `A ⊗ b`.
-/

noncomputable section

open TensorProduct Polynomial

namespace FurtherTheory.GinzburgKazhdan

variable {R H O : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]

section

variable {C C' : Type*} [AddCommGroup C] [Module R C] [Module O C] [IsScalarTower R O C]
  [AddCommGroup C'] [Module R C'] [Module O C'] [IsScalarTower R O C']

/-- The action on forms of a polynomial in an operator. -/
def polyForm (p : H[X]) (ξ : O) (z : C →ₗ[R] H) : C →ₗ[R] H :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • precomp (ξ ^ k) z

/-- The action of a polynomial commutes with pullbacks. -/
theorem pullForm_polyForm (g : C' →ₗ[O] C) (p : H[X]) (ξ : O) (z : C →ₗ[R] H) :
    pullForm g (polyForm p ξ z) = polyForm p ξ (pullForm g z) :=
  LinearMap.ext fun c ↦ by simp [polyForm, LinearMap.sum_apply]

/-- The action of a polynomial on a multiple of a form. -/
theorem polyForm_smul (p : H[X]) (ξ : O) (d : H) (z : C →ₗ[R] H) :
    polyForm p ξ (d • z) = d • polyForm p ξ z :=
  LinearMap.ext fun c ↦ by
    simp only [polyForm, LinearMap.sum_apply, LinearMap.smul_apply, precomp_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The action of a polynomial on a sum of eigenforms. -/
theorem polyForm_sum {F : Finset (O →ₐ[R] H)} {y : (O →ₐ[R] H) → C →ₗ[R] H}
    (hy : ∀ χ, y χ ∈ eigenforms C χ) (p : H[X]) (ξ : O) :
    polyForm p ξ (∑ χ ∈ F, y χ) = ∑ χ ∈ F, p.eval (χ ξ) • y χ :=
  LinearMap.ext fun c ↦ by
    simp only [polyForm, LinearMap.sum_apply, LinearMap.smul_apply, precomp_apply, smul_eq_mul,
      fun χ k ↦ hy χ (ξ ^ k) c, map_pow, Finset.mul_sum, eval_eq_sum_range, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end

variable [IsDomain H]

open scoped Classical in
/-- A form on a module has its weights in a finite set separated by an operator if its pullbacks
along linear maps whose images span the module have. -/
theorem mem_weightForms_of_forall_pull {C κ : Type*} {A : κ → Type*} [AddCommGroup C] [Module R C]
    [Module O C] [IsScalarTower R O C] [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)]
    [∀ k, Module O (A k)] [∀ k, IsScalarTower R O (A k)] {g : ∀ k, A k →ₗ[O] C}
    (hg : ∀ f f' : C →ₗ[R] H, (∀ k a, f (g k a) = f' (g k a)) → f = f')
    {F : Finset (O →ₐ[R] H)} {ξ : O} (hξ : Set.InjOn (fun χ : O →ₐ[R] H ↦ χ ξ) F) {z : C →ₗ[R] H}
    (h : ∀ k, pullForm (g k) z ∈ weightForms (A k) F) : z ∈ weightForms C F := by
  let P (χ : O →ₐ[R] H) : H[X] := Lagrange.nodal (F.erase χ) fun ψ ↦ ψ ξ
  have hP {χ : O →ₐ[R] H} (hχ : χ ∈ F) : (P χ).eval (χ ξ) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun ψ hψ h ↦
      (Finset.mem_erase.mp hψ).1 (hξ (Finset.mem_erase.mp hψ).2 hχ h.symm)
  have hP' {χ ψ : O →ₐ[R] H} (hψ : ψ ∈ F) (h : ψ ≠ χ) : (P χ).eval (ψ ξ) = 0 :=
    Lagrange.eval_nodal_at_node (v := fun ψ : O →ₐ[R] H ↦ ψ ξ) (Finset.mem_erase.mpr ⟨h, hψ⟩)
  have key {χ : O →ₐ[R] H} (hχ : χ ∈ F) {k : κ} {d : H} {y : (O →ₐ[R] H) → A k →ₗ[R] H}
      (hy : ∀ χ, y χ ∈ eigenforms (A k) χ) (hz : d • pullForm (g k) z = ∑ χ ∈ F, y χ) :
      d • pullForm (g k) (polyForm (P χ) ξ z) = (P χ).eval (χ ξ) • y χ := by
    rw [pullForm_polyForm, ← polyForm_smul, hz, polyForm_sum hy]
    exact Finset.sum_eq_single_of_mem χ hχ fun ψ hψ hψχ ↦ by rw [hP' hψ hψχ, zero_smul]
  have hmem (χ : O →ₐ[R] H) (hχ : χ ∈ F) : polyForm (P χ) ξ z ∈ eigenforms C χ := fun x c ↦ by
    refine LinearMap.congr_fun (hg (precomp x (polyForm (P χ) ξ z)) (χ x • polyForm (P χ) ξ z)
      fun k a ↦ ?_) c
    obtain ⟨d, hd, y, hy, hz⟩ := h k
    have := mem_eigenforms_of_smul_mem hd
      ((key hχ hy hz).symm ▸ Submodule.smul_mem _ ((P χ).eval (χ ξ)) (hy χ)) x a
    rwa [pullForm_apply, map_smul] at this
  refine ⟨∏ χ ∈ F, (P χ).eval (χ ξ), Finset.prod_ne_zero_iff.mpr fun χ hχ ↦ hP hχ,
    fun χ ↦ if χ ∈ F then (∏ ψ ∈ F.erase χ, (P ψ).eval (ψ ξ)) • polyForm (P χ) ξ z else 0,
    fun χ ↦ ?_, hg _ _ fun k a ↦ ?_⟩
  · dsimp only
    split_ifs with hχ
    exacts [Submodule.smul_mem _ _ (hmem χ hχ), zero_mem _]
  · obtain ⟨d, hd, y, hy, hz⟩ := h k
    refine mul_left_cancel₀ hd ?_
    have h₁ := LinearMap.congr_fun hz a
    simp only [LinearMap.smul_apply, smul_eq_mul, pullForm_apply, LinearMap.sum_apply] at h₁ ⊢
    rw [mul_left_comm, h₁, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have h₂ := LinearMap.congr_fun (key hχ hy hz) a
    simp only [LinearMap.smul_apply, smul_eq_mul, pullForm_apply] at h₂
    rw [if_pos hχ, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, h₂,
      ← Finset.mul_prod_erase _ _ hχ]
    ring

/-- A form on a tensor product has its weights in a finite set separated by an operator if its
restrictions to slices have. -/
theorem mem_weightForms_of_forall_slice {A B : Type*} [AddCommGroup A] [Module R A] [Module O A]
    [IsScalarTower R O A] [AddCommGroup B] [Module O B] {F : Finset (O →ₐ[R] H)} {ξ : O}
    (hξ : Set.InjOn (fun χ : O →ₐ[R] H ↦ χ ξ) F) {z : A ⊗[O] B →ₗ[R] H}
    (h : ∀ b, pullForm ((TensorProduct.mk O A B).flip b) z ∈ weightForms A F) :
    z ∈ weightForms (A ⊗[O] B) F :=
  mem_weightForms_of_forall_pull (fun _ _ h ↦ ext_balanced fun a b ↦ h b a) hξ h

end FurtherTheory.GinzburgKazhdan
