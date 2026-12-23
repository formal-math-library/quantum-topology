/-
Product forms and slices of a tensor power of a module.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Product forms and slices of a tensor power

Let `M` be a module over a commutative ring `R` and `n` a natural number.  Linear forms
`g₁, …, gₙ` on `M` give the product form `g₁ ⊗ ⋯ ⊗ gₙ` on the tensor power `M^{⊗ n}`, and for
a slot `j` the slice `M^{⊗ n} → M`, which applies the forms `gᵢ` in the slots `i ≠ j` and
keeps the slot `j`.  A form applied to a slice is the product form in which the form of the
slot `j` is replaced.

The file ends with the step that turns this into proofs that forms separate points: if a
family of product forms, built from a set `Ψ` of forms on `M`, vanishes at an element, then
so does the family built from any set `Φ` of forms whose common kernel contains that of `Ψ`.

## Main definitions and results

* `Hadic.powerForm g`: the product form `g₁ ⊗ ⋯ ⊗ gₙ`.
* `Hadic.powerSlice j g`: the slice in the slot `j`.
* `Hadic.apply_powerSlice`: a form of a slice is a product form.
* `Hadic.forall_eq_zero_of_apply_slice`: replacing the forms slot by slot.
-/

open TensorProduct

namespace Hadic

section Slice

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}

/-- The product form `g₁ ⊗ ⋯ ⊗ gₙ` on the tensor power `M^{⊗ n}`, for linear forms
`g₁, …, gₙ` on `M`: it sends `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the scalars `gᵢ xᵢ`. -/
noncomputable def powerForm (g : Fin n → M →ₗ[R] R) : (⨂[R] _ : Fin n, M) →ₗ[R] R :=
  PiTensorProduct.lift ((MultilinearMap.mkPiRing R (Fin n) (1 : R)).compLinearMap g)

/-- The product form sends `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the `gᵢ xᵢ`. -/
theorem powerForm_tprod (g : Fin n → M →ₗ[R] R) (x : Fin n → M) :
    powerForm g (PiTensorProduct.tprod R x) = ∏ i, g i (x i) := by
  rw [powerForm, PiTensorProduct.lift.tprod]
  simp

/-- The multilinear map `(x₁, …, xₙ) ↦ (∏_{i ≠ j} gᵢ xᵢ) • xⱼ`. -/
noncomputable def powerSliceMultilinear (j : Fin n) (g : Fin n → M →ₗ[R] R) :
    MultilinearMap R (fun _ : Fin n => M) M where
  toFun x := (∏ i ∈ Finset.univ.erase j, g i (x i)) • x j
  map_update_add' := by
    intro inst x m a b
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    by_cases hm : m = j
    · subst hm
      have h : ∀ v : M, (∏ i ∈ Finset.univ.erase m, g i (Function.update x m v i)) =
          ∏ i ∈ Finset.univ.erase m, g i (x i) := fun v =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [h, Function.update_self, smul_add]
    · have hmem : m ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩
      have h : ∀ v : M, (∏ i ∈ Finset.univ.erase j, g i (Function.update x m v i)) =
          g m v * ∏ i ∈ (Finset.univ.erase j).erase m, g i (x i) := fun v => by
        rw [← Finset.mul_prod_erase _ _ hmem, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [h, Function.update_of_ne (Ne.symm hm), map_add, add_mul, add_smul]
  map_update_smul' := by
    intro inst x m c a
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    by_cases hm : m = j
    · subst hm
      have h : ∀ v : M, (∏ i ∈ Finset.univ.erase m, g i (Function.update x m v i)) =
          ∏ i ∈ Finset.univ.erase m, g i (x i) := fun v =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [h, Function.update_self, smul_comm c]
    · have hmem : m ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩
      have h : ∀ v : M, (∏ i ∈ Finset.univ.erase j, g i (Function.update x m v i)) =
          g m v * ∏ i ∈ (Finset.univ.erase j).erase m, g i (x i) := fun v => by
        rw [← Finset.mul_prod_erase _ _ hmem, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [h, Function.update_of_ne (Ne.symm hm), map_smul, smul_eq_mul, mul_assoc,
        mul_smul]

/-- The slice of the tensor power `M^{⊗ n}` in the slot `j`, for linear forms `g₁, …, gₙ` on
`M`: the linear map `M^{⊗ n} → M` that sends `x₁ ⊗ ⋯ ⊗ xₙ` to `(∏_{i ≠ j} gᵢ xᵢ) • xⱼ`.  The
form `gⱼ` plays no role. -/
noncomputable def powerSlice (j : Fin n) (g : Fin n → M →ₗ[R] R) :
    (⨂[R] _ : Fin n, M) →ₗ[R] M :=
  PiTensorProduct.lift (powerSliceMultilinear j g)

/-- The slice in the slot `j` sends `x₁ ⊗ ⋯ ⊗ xₙ` to `(∏_{i ≠ j} gᵢ xᵢ) • xⱼ`. -/
theorem powerSlice_tprod (j : Fin n) (g : Fin n → M →ₗ[R] R) (x : Fin n → M) :
    powerSlice j g (PiTensorProduct.tprod R x) =
      (∏ i ∈ Finset.univ.erase j, g i (x i)) • x j := by
  rw [powerSlice, PiTensorProduct.lift.tprod]
  rfl

/-- A linear form `l` applied to the slice in the slot `j` is the product form in which `l`
takes the place of the form of the slot `j`. -/
theorem apply_powerSlice (j : Fin n) (g : Fin n → M →ₗ[R] R) (l : M →ₗ[R] R)
    (t : ⨂[R] _ : Fin n, M) :
    l (powerSlice j g t) = powerForm (Function.update g j l) t := by
  have h : l ∘ₗ powerSlice j g = powerForm (Function.update g j l) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, powerSlice_tprod,
      powerForm_tprod, map_smul, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  exact LinearMap.congr_fun h t

/-- The product form of a tensor power of a linear map: `(g₁ ⊗ ⋯ ⊗ gₙ) ∘ f^{⊗ n}` is the
product form of the forms `gᵢ ∘ f`. -/
theorem powerForm_map {N : Type*} [AddCommGroup N] [Module R N] (g : Fin n → N →ₗ[R] R)
    (f : M →ₗ[R] N) (t : ⨂[R] _ : Fin n, M) :
    powerForm g (PiTensorProduct.map (fun _ : Fin n => f) t) =
      powerForm (fun i => g i ∘ₗ f) t := by
  have h : powerForm g ∘ₗ PiTensorProduct.map (fun _ : Fin n => f) =
      powerForm fun i => g i ∘ₗ f := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, powerForm_tprod]
  exact LinearMap.congr_fun h t

end Slice

section Replace

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}

/-- Replacing forms slot by slot.  Let `Θ` attach to every family `g₁, …, gₙ` of linear forms
on `M` a function on a set `T`, and let `σ j g : T → M` be slices for `Θ`: a form `l` of the
slice `σ j g t` is the value at `t` of `Θ` for the family `g` with `l` in the slot `j`.  Let
`Ψ` and `Φ` be sets of forms on `M` such that every element of `M` killed by all forms of
`Ψ` is killed by all forms of `Φ`.  If `Θ g` vanishes at `t` for all families `g` in `Ψ`,
then it vanishes at `t` for all families in `Φ`. -/
theorem forall_eq_zero_of_apply_slice {T : Type*} (Θ : (Fin n → M →ₗ[R] R) → T → R)
    (σ : Fin n → (Fin n → M →ₗ[R] R) → T → M)
    (hσ : ∀ (j : Fin n) (g : Fin n → M →ₗ[R] R) (l : M →ₗ[R] R) (t : T),
      l (σ j g t) = Θ (Function.update g j l) t)
    (Ψ Φ : Set (M →ₗ[R] R))
    (h : ∀ m : M, (∀ ψ ∈ Ψ, ψ m = 0) → ∀ φ ∈ Φ, φ m = 0) (t : T)
    (ht : ∀ g : Fin n → M →ₗ[R] R, (∀ i, g i ∈ Ψ) → Θ g t = 0)
    (g : Fin n → M →ₗ[R] R) (hg : ∀ i, g i ∈ Φ) : Θ g t = 0 := by
  classical
  have key : ∀ s : Finset (Fin n), ∀ g : Fin n → M →ₗ[R] R,
      (∀ i ∈ s, g i ∈ Φ) → (∀ i, i ∉ s → g i ∈ Ψ) → Θ g t = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun g _ hΨ => ht g fun i => hΨ i (Finset.notMem_empty i)
    | insert j s hj ih =>
      intro g hΦ hΨ
      have hzero : ∀ ψ ∈ Ψ, ψ (σ j g t) = 0 := fun ψ hψ => by
        rw [hσ]
        refine ih _ (fun i hi => ?_) fun i hi => ?_
        · rw [Function.update_of_ne (fun hij : i = j => hj (hij ▸ hi))]
          exact hΦ i (Finset.mem_insert_of_mem hi)
        · by_cases hij : i = j
          · subst hij
            rwa [Function.update_self]
          · rw [Function.update_of_ne hij]
            exact hΨ i fun hi' => (Finset.mem_insert.1 hi').elim hij hi
      have hfin := h (σ j g t) hzero (g j) (hΦ j (Finset.mem_insert_self j s))
      rwa [hσ, Function.update_eq_self] at hfin
  exact key Finset.univ g (fun i _ => hg i) fun i hi => (hi (Finset.mem_univ i)).elim

end Replace

end Hadic
