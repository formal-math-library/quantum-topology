/-
Completely positive maps are compressions of representations.
-/
import Canon.Lemmas.VonNeumann.ActionGNS
import Canon.Lemmas.VonNeumann.GramPositive
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Stinespring's dilation

A completely positive map `φ` of a C⋆-algebra `A` into the bounded operators of a Hilbert space
`H` is the compression of a representation of `A` on a larger space: the completion of the
algebraic tensor product of `A` and `H` for the form `⟪v, φ (x⋆ y) w⟫`.

## Main results

* `FurtherNotions.kosakiIndex.exists_stinespring`: the representation and the map of `H` into its
  space.
-/

universe u

open VonNeumannAlgebra
open scoped InnerProductSpace TensorProduct ComplexConjugate

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {A H : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (φ : A →ₗ[ℂ] (H →L[ℂ] H))

/-- The form of Stinespring's construction against a fixed elementary tensor. -/
def formAux (x : A) (v : H) : A ⊗[ℂ] H →ₗ[ℂ] ℂ :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun y w => ⟪v, φ (star x * y) w⟫_ℂ)
    (fun _ _ _ => by rw [mul_add, map_add, add_apply, inner_add_right])
    (fun _ _ _ => by rw [mul_smul_comm, map_smul, smul_apply, inner_smul_right]; rfl)
    (fun _ _ _ => by rw [map_add, inner_add_right])
    (fun _ _ _ => by rw [map_smul, inner_smul_right]; rfl)

/-- The sesquilinear form `⟪v, φ (x⋆ y) w⟫` on the algebraic tensor product of `A` and `H`. -/
def form : A ⊗[ℂ] H →ₗ⋆[ℂ] A ⊗[ℂ] H →ₗ[ℂ] ℂ :=
  TensorProduct.lift <| LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ) (formAux φ)
    (fun _ _ _ => TensorProduct.ext' fun _ _ => by simp [formAux, add_mul])
    (fun _ _ _ => TensorProduct.ext' fun _ _ => by simp [formAux])
    (fun _ _ _ => TensorProduct.ext' fun _ _ => by simp [formAux])
    (fun _ _ _ => TensorProduct.ext' fun _ _ => by simp [formAux, mul_comm])

/-- The form on elementary tensors. -/
theorem form_tmul (x y : A) (v w : H) :
    form φ (x ⊗ₜ v) (y ⊗ₜ w) = ⟪v, φ (star x * y) w⟫_ℂ := rfl

variable {φ}

/-- The form of a map that respects adjoints is hermitian. -/
theorem form_conj_symm [CompleteSpace H] (hstar : ∀ x, φ (star x) = star (φ x))
    (t u : A ⊗[ℂ] H) : conj (form φ u t) = form φ t u := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul x v =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul y w =>
      rw [form_tmul, form_tmul, inner_conj_symm, ← star_star (star y * x), hstar,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, star_mul,
        star_star]

/-- The form of a completely positive map is positive semidefinite. -/
theorem re_form_self_nonneg
    (hφ : ∀ s : Finset (A × H), 0 ≤ (∑ p ∈ s, ∑ q ∈ s, ⟪p.2, φ (star p.1 * q.1) q.2⟫_ℂ).re)
    (t : A ⊗[ℂ] H) : 0 ≤ (form φ t t).re := by
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset t
  have key : form φ (∑ i ∈ T, i.1 ⊗ₜ i.2) (∑ i ∈ T, i.1 ⊗ₜ i.2) =
      ∑ p ∈ T, ∑ q ∈ T, ⟪p.2, φ (star p.1 * q.1) q.2⟫_ℂ := by
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, form_tmul]
    exact Finset.sum_comm
  rw [key]
  exact hφ T

/-- **Stinespring's dilation theorem.** A completely positive map `φ` of a C⋆-algebra `A` into the
bounded operators of `H` is of the form `x ↦ V⋆ π(x) V` for a representation `π` of `A` on a
Hilbert space `K` and a bounded map `V` of `H` into `K`, and the vectors `π(x) V v` span a dense
subspace of `K`. -/
theorem exists_stinespring [CompleteSpace H] (φ : A →ₗ[ℂ] (H →L[ℂ] H))
    (hstar : ∀ x, φ (star x) = star (φ x))
    (hφ : ∀ s : Finset (A × H), 0 ≤ (∑ p ∈ s, ∑ q ∈ s, ⟪p.2, φ (star p.1 * q.1) q.2⟫_ℂ).re) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      (∀ x v w, ⟪V v, π x (V w)⟫_ℂ = ⟪v, φ x w⟫_ℂ) ∧
        Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K) := by
  let c : PreInnerProductSpace.Core ℂ (A ⊗[ℂ] H) :=
    { inner := fun t u => form φ t u
      conj_inner_symm := fun t u => form_conj_symm hstar t u
      re_inner_nonneg := fun t => re_form_self_nonneg hφ t
      add_left := fun t u w => by simp only [map_add, LinearMap.add_apply]
      smul_left := fun t u r => by
        simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] }
  have hc : ∀ t u, c.inner t u = form φ t u := fun _ _ => rfl
  let act : A →ₐ[ℂ] Module.End ℂ (A ⊗[ℂ] H) := Algebra.lsmul ℂ ℂ (A ⊗[ℂ] H)
  have hact : ∀ (z x : A) (v : H), act z (x ⊗ₜ v) = (z * x) ⊗ₜ v := fun _ _ _ => rfl
  have hadj : ∀ z u v, c.inner (act z u) v = c.inner u (act (star z) v) := by
    intro z t u
    rw [hc, hc]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul x v =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul y w => rw [hact, hact, form_tmul, form_tmul, star_mul, mul_assoc]
  have hbound : ∀ z, ∃ r : ℝ, ∀ v, (c.inner (act z v) (act z v)).re ≤ r * (c.inner v v).re := by
    intro z
    obtain ⟨w, hw⟩ := exists_star_mul_self_eq_norm_sq_sub z
    refine ⟨‖z‖ ^ 2, fun t => ?_⟩
    have h1 : c.inner t (act (star w * w) t) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * c.inner t t - c.inner t (act (star z * z) t) := by
      have e : act (star w * w) t = ((‖z‖ ^ 2 : ℝ) : ℂ) • t - act (star z * z) t := by
        have e1 : algebraMap ℝ A (‖z‖ ^ 2) = algebraMap ℂ A ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
        rw [hw, map_sub, LinearMap.sub_apply, e1, AlgHom.commutes]
        rfl
      rw [e, hc, hc, hc, map_sub, map_smul, smul_eq_mul]
    have h2 : ∀ y : A, c.inner t (act (star y * y) t) = c.inner (act y t) (act y t) := by
      intro y
      rw [map_mul, Module.End.mul_apply, hadj]
    rw [h2, h2] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.sub_re, Complex.re_ofReal_mul] at h3
    have h4 : 0 ≤ (c.inner (act w t) (act w t)).re := c.re_inner_nonneg _
    linarith
  obtain ⟨K, _, _, _, π, vec, hdense, hinner, hπ⟩ := exists_starAlgHom_of_action c act hadj hbound
  have hV : ∀ v w : H, ⟪vec (1 ⊗ₜ v), vec (1 ⊗ₜ w)⟫_ℂ = ⟪v, φ 1 w⟫_ℂ := fun v w => by
    rw [hinner, hc, form_tmul, star_one, one_mul]
  let V₀ : H →ₗ[ℂ] K := vec ∘ₗ TensorProduct.mk ℂ A H 1
  have hb : ∀ v : H, ‖V₀ v‖ ≤ Real.sqrt ‖φ 1‖ * ‖v‖ := by
    intro v
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have h1 : ‖V₀ v‖ ^ 2 = ‖⟪v, φ 1 v⟫_ℂ‖ := by
      rw [← hV v v, inner_self_eq_norm_sq_to_K]
      simp [V₀]
    rw [h1]
    calc ‖⟪v, φ 1 v⟫_ℂ‖ ≤ ‖v‖ * ‖φ 1 v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖φ 1‖ * ‖v‖) := by gcongr; exact (φ 1).le_opNorm v
      _ = ‖φ 1‖ * ‖v‖ ^ 2 := by ring
  let V : H →L[ℂ] K := V₀.mkContinuous _ hb
  have hVv : ∀ v, V v = vec (1 ⊗ₜ v) := fun _ => rfl
  have hπV : ∀ x v, π x (V v) = vec (x ⊗ₜ v) := fun x v => by
    rw [hVv, hπ, hact, mul_one]
  refine ⟨K, inferInstance, inferInstance, inferInstance, π, V, fun x v w => ?_, ?_⟩
  · rw [hπV, hVv, hinner, hc, form_tmul, star_one, one_mul]
  · refine Dense.mono ?_ hdense
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul x v => exact Submodule.subset_span ⟨(x, v), hπV x v⟩
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

end FurtherNotions.kosakiIndex
