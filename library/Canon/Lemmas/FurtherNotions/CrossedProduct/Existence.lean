/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.KernelOperators
import Canon.Lemmas.FurtherNotions.CrossedProduct.Universal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

/-!
# The existence of the crossed product

A compact group `G` acts on a `C^*`-algebra `A` with representations on Hilbert spaces that
separate its elements.  The continuous functions from `G` to `A` act on the square integrable
functions from `G` to these Hilbert spaces, and the closure of this algebra of operators is the
crossed product.

## Main results

* `FurtherNotions.CrossedProduct.exists_isCrossedProduct`: the existence of the crossed product.
-/

open MeasureTheory KTheory KTheory.AlgAction
open scoped ENNReal

noncomputable section

namespace FurtherNotions.CrossedProduct

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {A : Type*} [NonUnitalCStarAlgebra A]

/-- An injective representation of the functions on the group in a `C^*`-algebra gives the crossed
product, as the closure of its image. -/
theorem exists_isCrossedProduct_of_injective {α : AlgAction G A} {D : Type w}
    [NonUnitalCStarAlgebra D] {R : C(G, A) →L[ℂ] D} (hR : IsConvolutionHom α R)
    (hinj : Function.Injective R) :
    ∃ (B : Type w) (_ : NonUnitalCStarAlgebra B) (j : C(G, A) →L[ℂ] B), IsCrossedProduct α j := by
  let S₀ : NonUnitalStarSubalgebra ℂ D :=
    { carrier := Set.range R
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨h, rfl⟩
        exact ⟨f + h, map_add R f h⟩
      zero_mem' := ⟨0, map_zero R⟩
      smul_mem' := by
        rintro c _ ⟨f, rfl⟩
        exact ⟨c • f, map_smul R c f⟩
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨h, rfl⟩
        exact ⟨convolve α f h, hR.map_convolve f h⟩
      star_mem' := by
        rintro _ ⟨f, rfl⟩
        exact ⟨involution α f, hR.map_involution f⟩ }
  have hS : IsClosed (S₀.topologicalClosure : Set D) := S₀.isClosed_topologicalClosure
  refine ⟨S₀.topologicalClosure, NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _,
    R.codRestrict S₀.topologicalClosure.toSubmodule fun f => subset_closure ⟨f, rfl⟩,
    ⟨fun f h => Subtype.ext (hR.map_convolve f h), fun f => Subtype.ext (hR.map_involution f)⟩,
    ?_, ?_⟩
  · exact fun f h hfh => hinj (congrArg Subtype.val hfh)
  · refine fun x => Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 x.2 ε hε
    exact ⟨_, ⟨f, rfl⟩, hf⟩

/-- A family of representations of the functions on the group in `C^*`-algebras that separates them
gives the crossed product. -/
theorem exists_isCrossedProduct_of_family {α : AlgAction G A} {I : Type w} {E : I → Type v}
    [∀ i, NonUnitalCStarAlgebra (E i)] (R : ∀ i, C(G, A) →ₗ[ℂ] E i)
    (hnorm : ∀ i f, ‖R i f‖ ≤ ‖f‖) (hmul : ∀ i f h, R i (convolve α f h) = R i f * R i h)
    (hstar : ∀ i f, R i (involution α f) = star (R i f)) (hinj : ∀ f, (∀ i, R i f = 0) → f = 0) :
    ∃ (B : Type max v w) (_ : NonUnitalCStarAlgebra B) (j : C(G, A) →L[ℂ] B),
      IsCrossedProduct α j := by
  let L : C(G, A) →L[ℂ] lp E ∞ := LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => R i f, memℓp_infty ⟨‖f‖, by
        rintro _ ⟨i, rfl⟩
        exact hnorm i f⟩⟩
      map_add' := fun f h => lp.ext (funext fun i => map_add (R i) f h)
      map_smul' := fun c f => lp.ext (funext fun i => map_smul (R i) c f) } 1 fun f => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg f) fun i => hnorm i f
  refine exists_isCrossedProduct_of_injective (R := L)
    ⟨fun f h => lp.ext (funext fun i => hmul i f h), fun f => lp.ext (funext fun i => hstar i f)⟩
    ((injective_iff_map_eq_zero _).2 fun f hf => hinj f fun i => ?_)
  exact congrFun (congrArg Subtype.val hf) i

section Kernel

variable (α : AlgAction G A) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K))

/-- A representation is continuous. -/
theorem continuous_repr : Continuous π :=
  AddMonoidHomClass.continuous_of_bound π 1 fun a => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le π a

/-- The kernel `(t, r) ↦ π(α_{t⁻¹}(f(t r⁻¹)))` of a function on the group. -/
def orbitKernel (f : C(G, A)) : C(G × G, K →L[ℂ] K) :=
  ⟨fun q => π (α.toFun q.1⁻¹ (f (q.1 * q.2⁻¹))),
    (continuous_repr π).comp (continuous_toFun_comp α (by fun_prop) (by fun_prop))⟩

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The values of the kernel. -/
theorem orbitKernel_apply (f : C(G, A)) (t r : G) :
    orbitKernel α π f (t, r) = π (α.toFun t⁻¹ (f (t * r⁻¹))) := rfl

/-- The regular representation of the functions on the group, for a representation of the
algebra. -/
def regularRep : C(G, A) →ₗ[ℂ] (L2 G K →L[ℂ] L2 G K) where
  toFun f := kernelOp (orbitKernel α π f)
  map_add' f h := (congrArg kernelOp (ContinuousMap.ext fun q => by
    simp [orbitKernel])).trans (kernelOp_add _ _)
  map_smul' c f := (congrArg kernelOp (ContinuousMap.ext fun q => by
    simp [orbitKernel])).trans (kernelOp_smul c _)

/-- The kernel of a convolution is the composite of the kernels. -/
theorem orbitKernel_convolve (f h : C(G, A)) (t r : G) :
    orbitKernel α π (convolve α f h) (t, r) =
      ∫ s, orbitKernel α π f (t, s) * orbitKernel α π h (s, r) ∂probHaar G := by
  let L : A →L[ℂ] (K →L[ℂ] K) := ⟨(π : A →ₗ[ℂ] (K →L[ℂ] K)) ∘ₗ (α.toFun t⁻¹ : A →ₗ[ℂ] A),
    (continuous_repr π).comp (continuous_toFun_comp α continuous_const continuous_id)⟩
  let F : G → K →L[ℂ] K := fun u => L (f u * α.toFun u (h (u⁻¹ * (t * r⁻¹))))
  have h₁ : ∀ s, orbitKernel α π f (t, s) * orbitKernel α π h (s, r) = F (t * s⁻¹) := fun s => by
    change π (α.toFun t⁻¹ (f (t * s⁻¹))) * π (α.toFun s⁻¹ (h (s * r⁻¹))) =
      π (α.toFun t⁻¹ (f (t * s⁻¹) * α.toFun (t * s⁻¹) (h ((t * s⁻¹)⁻¹ * (t * r⁻¹)))))
    rw [map_mul (α.toFun t⁻¹), map_mul π, ← α.map_mul, inv_mul_cancel_left, mul_inv_rev, inv_inv,
      mul_assoc s, inv_mul_cancel_left]
  simp only [h₁]
  rw [integral_inv_eq_self (fun s => F (t * s)), integral_mul_left_eq_self F t]
  exact (L.integral_comp_comm (integrable_of_continuous ((map_continuous f).mul
    (continuous_toFun_comp α continuous_id ((map_continuous h).comp (by fun_prop)))))).symm

variable {α} (hα : ∀ g a, α.toFun g (star a) = star (α.toFun g a))
include hα

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The kernel of the image under the involution is the adjoint kernel. -/
theorem orbitKernel_involution (f : C(G, A)) (t r : G) :
    orbitKernel α π (involution α f) (t, r) = star (orbitKernel α π f (r, t)) := by
  rw [orbitKernel_apply, orbitKernel_apply, involution_apply, ← α.map_mul, ← map_star π, ← hα,
    inv_mul_cancel_left, mul_inv_rev, inv_inv]

omit [MeasurableSpace G] [BorelSpace G] in
/-- The kernel of a function is bounded by the supremum of the function. -/
theorem norm_orbitKernel_le (f : C(G, A)) : ‖orbitKernel α π f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ =>
    (NonUnitalStarAlgHom.norm_apply_le π _).trans
      ((norm_toFun_le hα _ _).trans (f.norm_coe_le_norm _))

end Kernel

variable {α : AlgAction G A} (hα : ∀ g a, α.toFun g (star a) = star (α.toFun g a)) {I : Type w}
  {K : I → Type v} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
  [∀ i, CompleteSpace (K i)] (π : ∀ i, A →⋆ₙₐ[ℂ] (K i →L[ℂ] K i))

include hα in
/-- **The existence of the crossed product** of a compact group with a `C^*`-algebra whose elements
are separated by representations on Hilbert spaces. -/
theorem exists_isCrossedProduct (hπ : ∀ a, (∀ i, π i a = 0) → a = 0) :
    ∃ (B : Type max u v w) (_ : NonUnitalCStarAlgebra B) (j : C(G, A) →L[ℂ] B),
      IsCrossedProduct α j :=
  exists_isCrossedProduct_of_family (fun i => regularRep α (π i))
    (fun i f => (norm_kernelOp_le _).trans (norm_orbitKernel_le (π i) hα f))
    (fun i f h => kernelOp_mul (orbitKernel_convolve α (π i) f h))
    (fun i f => star_kernelOp (orbitKernel_involution (π i) hα f)) fun f hf =>
      ContinuousMap.ext fun t => hπ _ fun i => by
        have h := DFunLike.congr_fun (eq_zero_of_kernelOp_eq_zero (hf i)) (1, t⁻¹)
        rwa [orbitKernel_apply, inv_one, α.map_one, one_mul, inv_inv] at h

end FurtherNotions.CrossedProduct
