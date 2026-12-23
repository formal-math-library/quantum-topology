/-
The real span of a self-orthogonal subgroup, for an integral bilinear form, is Lagrangian for
the real-bilinear extension of the form.
-/
import Canon.LinearAlgebra.Lagrangian
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Real spans of self-orthogonal subgroups

Let `β` be a bilinear form on an abelian group `M`, with integer values, and let `β_ℝ` be its
real-bilinear extension to `ℝ ⊗ M`.

* `LinearMap.BilinForm.IsAlt.baseChange_real`: if `β` is alternating, so is `β_ℝ`.
* `LinearMap.BilinForm.baseChange_real_apply_eq_zero`: if `β` vanishes on a subgroup `L`, then
  `β_ℝ` vanishes on the real span of `L`.
* `LinearMap.BilinForm.isLagrangianB_baseChange_real`: if `M` is finitely generated and the
  subgroup `L` is its own orthogonal, that is `β` vanishes on `L` and every `x` with
  `β(x, y) = 0` for all `y` in `L` lies in `L`, then the real span of `L` is a Lagrangian
  subspace for `β_ℝ`: it is maximal among the subspaces on which `β_ℝ` vanishes.

The last statement rests on the flatness of the real numbers over the integers: the orthogonal
of `L` is the kernel of the map `x ↦ (β(x, y₁), …, β(x, yₙ))` to `ℤⁿ`, for generators `yᵢ` of
`L`, and extending scalars to the real numbers preserves kernels.
-/

open scoped TensorProduct

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] [Module ℤ M] (β : LinearMap.BilinForm ℤ M)

/-- The real-bilinear extension of an alternating integral form is alternating. -/
theorem IsAlt.baseChange_real {β : LinearMap.BilinForm ℤ M} (h : β.IsAlt) :
    (β.baseChange ℝ).IsAlt := by
  have hneg : ∀ v w : ℝ ⊗[ℤ] M, β.baseChange ℝ v w = -β.baseChange ℝ w v := by
    intro v w
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul r x =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul s y =>
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
          ← h.neg_eq y x, neg_smul, mul_comm]
      | add a b ha hb => rw [map_add, ha, hb, map_add, LinearMap.add_apply, neg_add]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, neg_add]
  intro v
  have h2 := hneg v v
  linarith

/-- If an integral form vanishes on a subgroup, its real-bilinear extension vanishes on the real
span of the subgroup. -/
theorem baseChange_real_apply_eq_zero {L : Submodule ℤ M} (h : ∀ a ∈ L, ∀ b ∈ L, β a b = 0) :
    ∀ a ∈ L.baseChange ℝ, ∀ b ∈ L.baseChange ℝ, β.baseChange ℝ a b = 0 := by
  intro a ha b hb
  rw [Submodule.baseChange_eq_span] at ha hb
  refine Submodule.span_induction (p := fun a _ => β.baseChange ℝ a b = 0) ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) ha
  rintro _ ⟨u, hu, rfl⟩
  refine Submodule.span_induction
    (p := fun b _ => β.baseChange ℝ (TensorProduct.mk ℤ ℝ _ 1 u) b = 0)
    ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hb
  rintro _ ⟨v, hv, rfl⟩
  change β.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℤ] u) ((1 : ℝ) ⊗ₜ[ℤ] v) = 0
  rw [LinearMap.BilinForm.baseChange_tmul, h u hu v hv, zero_smul]

/-- **The real span of a self-orthogonal subgroup is Lagrangian.**  Let `β` be an integral
bilinear form on a finitely generated abelian group `M`, and `L` a subgroup on which `β`
vanishes and which contains every `x` with `β(x, y) = 0` for all `y` in `L`.  Then the real
span of `L` in `ℝ ⊗ M` is Lagrangian for the real-bilinear extension of `β`: the extension
vanishes on it, and it is maximal with this property. -/
theorem isLagrangianB_baseChange_real [Module.Finite ℤ M] {L : Submodule ℤ M}
    (hiso : ∀ a ∈ L, ∀ b ∈ L, β a b = 0) (hmax : ∀ x, (∀ y ∈ L, β x y = 0) → x ∈ L) :
    (β.baseChange ℝ).IsLagrangianB (L.baseChange ℝ) := by
  classical
  refine ⟨baseChange_real_apply_eq_zero β hiso, fun L' hLL' hL' => ?_⟩
  obtain ⟨n, y, hy⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian L)
  have hyL : ∀ i, y i ∈ L := fun i => hy ▸ Submodule.subset_span ⟨i, rfl⟩
  -- the orthogonal of `L` is the kernel of `x ↦ (β(x, y i))`
  let ψ : M →ₗ[ℤ] (Fin n → ℤ) := LinearMap.pi fun i => β.flip (y i)
  have hψ : LinearMap.ker ψ = L := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      refine hmax x fun w hw => ?_
      rw [← hy] at hw
      refine Submodule.span_induction (p := fun w _ => β x w = 0) ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [LinearMap.map_smul, ha, smul_zero]) hw
      rintro _ ⟨i, rfl⟩
      exact congrFun hx i
    · intro hx
      funext i
      exact hiso x hx (y i) (hyL i)
  -- extending scalars to the real numbers preserves the kernel
  have hker : L.baseChange ℝ = LinearMap.ker (ψ.baseChange ℝ) := by
    rw [← hψ]
    exact (Module.Flat.ker_lTensor_eq ℝ ℝ ψ).symm
  have key : ∀ (v : ℝ ⊗[ℤ] M) (i : Fin n),
      TensorProduct.piScalarRight ℤ ℝ ℝ (Fin n) (ψ.baseChange ℝ v) i =
        β.baseChange ℝ v ((1 : ℝ) ⊗ₜ[ℤ] y i) := by
    intro v i
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul r x =>
      rw [LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul, LinearMap.BilinForm.baseChange_tmul, mul_one]
      rfl
    | add a b ha hb => rw [map_add, map_add, Pi.add_apply, ha, hb, map_add, LinearMap.add_apply]
  intro v hv
  rw [hker, LinearMap.mem_ker]
  apply (TensorProduct.piScalarRight ℤ ℝ ℝ (Fin n)).injective
  rw [map_zero]
  funext i
  rw [key]
  exact hL' v hv _ (hLL' (Submodule.tmul_mem_baseChange_of_mem 1 (hyL i)))

end LinearMap.BilinForm
