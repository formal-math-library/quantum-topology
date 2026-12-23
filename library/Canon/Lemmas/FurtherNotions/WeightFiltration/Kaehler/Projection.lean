/-
Orthogonal projections along the kernels of a holomorphic family of linear maps.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Orthogonal projections along kernels

For surjective linear maps `T` between the spaces `ℂ^n` and `ℂ^c` the orthogonal projection with
the kernel of `T` depends smoothly on `T`.  When `T` varies holomorphically, the derivative of the
projection is complex linear on the image of the projection.

## Main definitions

* `FurtherNotions.WeightFiltration.kerProjection T`: the orthogonal projection with the kernel of `T`.

## Main results

* `FurtherNotions.WeightFiltration.contDiffAt_kerProjection`.
-/

open ContinuousLinearMap Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {n c : ℕ} {T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c)}

/-- The orthogonal projection with the same kernel as `T`. -/
def kerProjection (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c)) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (LinearMap.ker T.toLinearMap)ᗮ.starProjection

/-- If `T` is onto, then `T` times its adjoint is invertible. -/
theorem isUnit_comp_adjoint (hT : Function.Surjective T) : IsUnit (T ∘L adjoint T) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (T ∘L adjoint T) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have h1 : adjoint T y = 0 := by
      have : inner ℂ (adjoint T y) (adjoint T y) = 0 := by
        rw [adjoint_inner_left]
        show inner ℂ y ((T ∘L adjoint T) y) = 0
        rw [hy, inner_zero_right]
      exact inner_self_eq_zero.1 this
    obtain ⟨x, rfl⟩ := hT y
    have : inner ℂ (T x) (T x) = (0 : ℂ) := by
      rw [← adjoint_inner_left, h1, inner_zero_left]
    exact inner_self_eq_zero.1 this
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (T ∘L adjoint T).toLinearMap)).1 hinj⟩

/-- The orthogonal projection in terms of `T` and its adjoint, if `T` times its adjoint is
invertible. -/
theorem kerProjection_eq (hT : IsUnit (T ∘L adjoint T)) :
    kerProjection T = adjoint T ∘L Ring.inverse (T ∘L adjoint T) ∘L T := by
  ext1 x
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · intro u hu
    show inner ℂ u (adjoint T (Ring.inverse (T ∘L adjoint T) (T x))) = 0
    rw [adjoint_inner_right, show T u = 0 from hu, inner_zero_left]
  · refine Submodule.le_orthogonal_orthogonal _ ?_
    show T (x - adjoint T (Ring.inverse (T ∘L adjoint T) (T x))) = 0
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hT) (T x)).symm

/-- The map `T` does not change when the orthogonal projection with the same kernel is applied
first. -/
theorem comp_kerProjection (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c)) :
    T ∘L kerProjection T = T := by
  ext1 x
  have h : x - kerProjection T x ∈ (LinearMap.ker T.toLinearMap)ᗮᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  rw [Submodule.orthogonal_orthogonal] at h
  have h' : T (x - kerProjection T x) = 0 := h
  rw [map_sub, sub_eq_zero] at h'
  exact h'.symm

/-- The orthogonal projection is idempotent. -/
theorem kerProjection_mul_self
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c)) :
    kerProjection T * kerProjection T = kerProjection T :=
  Submodule.isIdempotentElem_starProjection _

/-- The orthogonal projection is self-adjoint. -/
theorem adjoint_kerProjection
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c)) :
    adjoint (kerProjection T) = kerProjection T :=
  isSelfAdjoint_starProjection _

/-- The adjoint is a continuous real linear function. -/
def realAdjoint (n c : ℕ) : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c)) →L[ℝ]
    EuclideanSpace ℂ (Fin c) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := adjoint
      map_add' := map_add _
      map_smul' := fun r T => by
        show adjoint ((r : ℂ) • T) = (r : ℂ) • adjoint T
        rw [map_smulₛₗ, Complex.conj_ofReal] } 1 fun T => by simp

/-- Composition is a smooth function over the real numbers. -/
theorem contDiff_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G] :
    ContDiff ℝ ∞ fun p : (F →L[ℂ] G) × (E →L[ℂ] F) => p.1 ∘L p.2 :=
  (isBoundedBilinearMap_comp.contDiff : ContDiff ℂ ∞ _).restrict_scalars ℝ

/-- The orthogonal projection with a given kernel is smooth. -/
theorem contDiffAt_kerProjection (hT : Function.Surjective T) :
    ContDiffAt ℝ ∞ (kerProjection (n := n) (c := c)) T := by
  have h1 : ContDiff ℝ ∞
      fun T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c) => T ∘L adjoint T :=
    contDiff_clm_comp.comp (contDiff_id.prodMk (realAdjoint n c).contDiff)
  have h2 : ∀ᶠ S in 𝓝 T, kerProjection S = adjoint S ∘L Ring.inverse (S ∘L adjoint S) ∘L S := by
    filter_upwards [h1.continuous.continuousAt (Units.isOpen.mem_nhds (isUnit_comp_adjoint hT))]
      with S hS using kerProjection_eq hS
  refine ContDiffAt.congr_of_eventuallyEq ?_ h2
  obtain ⟨u, hu⟩ := isUnit_comp_adjoint hT
  have h3 : ContDiffAt ℝ ∞ (Ring.inverse ∘
      fun S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c) => S ∘L adjoint S) T :=
    ContDiffAt.comp T (hu ▸ contDiffAt_ringInverse ℝ u) h1.contDiffAt
  exact contDiff_clm_comp.contDiffAt.comp T ((realAdjoint n c).contDiff.contDiffAt.prodMk
    (contDiff_clm_comp.contDiffAt.comp T (h3.prodMk contDiffAt_id)))

section Family

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : G → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c)}
  {S' : G →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin c)} {z : G}

/-- The projection with the kernel of `S y` is a differentiable function of `y` where `S` is
differentiable and onto. -/
theorem differentiableAt_kerProjection (hS : HasFDerivAt S S' z)
    (hz : Function.Surjective (S z)) : DifferentiableAt ℝ (fun y => kerProjection (S y)) z :=
  ((contDiffAt_kerProjection hz).differentiableAt (by simp)).comp z hS.differentiableAt

/-- The derivative of the projection, seen through the linear map. -/
theorem comp_fderiv_kerProjection (hS : HasFDerivAt S S' z) (hz : Function.Surjective (S z))
    (v : G) : S z ∘L fderiv ℝ (fun y => kerProjection (S y)) z v =
      S' v - S' v ∘L kerProjection (S z) := by
  have hp := (differentiableAt_kerProjection hS hz).hasFDerivAt
  have h1 := ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n))
    (F := EuclideanSpace ℂ (Fin n)) (G := EuclideanSpace ℂ (Fin c))).hasFDerivAt
      (S z, kerProjection (S z))).restrictScalars ℝ
  have h2 := h1.comp z (hS.prodMk hp)
  have h3 := h2.congr_of_eventuallyEq (f₁ := S)
    (Eventually.of_forall fun y => (comp_kerProjection (S y)).symm)
  have h4 : S' v = S z ∘L fderiv ℝ (fun y => kerProjection (S y)) z v +
      S' v ∘L kerProjection (S z) := DFunLike.congr_fun (hS.unique h3) v
  exact eq_sub_of_add_eq h4.symm

/-- The derivative of the projection is self-adjoint. -/
theorem adjoint_fderiv_kerProjection (hS : HasFDerivAt S S' z) (hz : Function.Surjective (S z))
    (v : G) : adjoint (fderiv ℝ (fun y => kerProjection (S y)) z v) =
      fderiv ℝ (fun y => kerProjection (S y)) z v := by
  have hp := (differentiableAt_kerProjection hS hz).hasFDerivAt
  have h1 := ((realAdjoint n n).hasFDerivAt.comp z hp).congr_of_eventuallyEq
    (f₁ := fun y => kerProjection (S y))
    (Eventually.of_forall fun y => (adjoint_kerProjection (S y)).symm)
  exact DFunLike.congr_fun (h1.unique hp) v

variable {J : G → G}

/-- When the linear map varies holomorphically, the derivative of the projection is complex linear
on the image of the projection. -/
theorem kerProjection_comp_fderiv (hS : HasFDerivAt S S' z) (hz : Function.Surjective (S z))
    (hJ : ∀ v, S' (J v) = Complex.I • S' v) (v : G) :
    kerProjection (S z) ∘L fderiv ℝ (fun y => kerProjection (S y)) z (J v) =
      Complex.I • (kerProjection (S z) ∘L fderiv ℝ (fun y => kerProjection (S y)) z v) := by
  have h : S z ∘L fderiv ℝ (fun y => kerProjection (S y)) z (J v) =
      Complex.I • (S z ∘L fderiv ℝ (fun y => kerProjection (S y)) z v) := by
    rw [comp_fderiv_kerProjection hS hz, comp_fderiv_kerProjection hS hz, hJ, smul_sub,
      ContinuousLinearMap.smul_comp]
  rw [kerProjection_eq (isUnit_comp_adjoint hz), comp_assoc, comp_assoc, h, comp_assoc, comp_assoc,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]

/-- When the linear map varies holomorphically, the derivative of the projection is complex
antilinear after the projection. -/
theorem fderiv_comp_kerProjection (hS : HasFDerivAt S S' z) (hz : Function.Surjective (S z))
    (hJ : ∀ v, S' (J v) = Complex.I • S' v) (v : G) :
    fderiv ℝ (fun y => kerProjection (S y)) z (J v) ∘L kerProjection (S z) =
      -Complex.I • (fderiv ℝ (fun y => kerProjection (S y)) z v ∘L kerProjection (S z)) := by
  have h := congrArg adjoint (kerProjection_comp_fderiv hS hz hJ v)
  rw [adjoint_comp, map_smulₛₗ, adjoint_comp, adjoint_kerProjection,
    adjoint_fderiv_kerProjection hS hz, adjoint_fderiv_kerProjection hS hz, Complex.conj_I] at h
  exact h

/-- Where the derivative of the projection vanishes the linear map moves by linear combinations of
its components. -/
theorem exists_eq_comp_of_fderiv_eq_zero (hS : HasFDerivAt S S' z)
    (hz : Function.Surjective (S z)) {v : G}
    (hv : fderiv ℝ (fun y => kerProjection (S y)) z v = 0) :
    ∃ M : EuclideanSpace ℂ (Fin c) →L[ℂ] EuclideanSpace ℂ (Fin c), S' v = M ∘L S z := by
  have h := comp_fderiv_kerProjection hS hz v
  rw [hv, ContinuousLinearMap.comp_zero, eq_comm, sub_eq_zero,
    kerProjection_eq (isUnit_comp_adjoint hz)] at h
  exact ⟨S' v ∘L adjoint (S z) ∘L Ring.inverse (S z ∘L adjoint (S z)), h⟩

end Family

/-- The real part of the trace. -/
def reTrace (n : ℕ) : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((LinearMap.toContinuousLinearMap (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
    ∘ₗ ContinuousLinearMap.coeLM ℂ)).restrictScalars ℝ)

/-- The real part of the trace of a product does not depend on the order of the factors. -/
theorem reTrace_mul_comm (a b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    reTrace n (a * b) = reTrace n (b * a) :=
  congrArg Complex.re (LinearMap.trace_mul_comm ℂ a.toLinearMap b.toLinearMap)

/-- The square of a self-adjoint map has a trace whose real part is nonnegative, and zero only for
the zero map. -/
theorem reTrace_mul_self_nonneg {a : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (ha : adjoint a = a) : 0 ≤ reTrace n (a * a) ∧ (reTrace n (a * a) = 0 → a = 0) := by
  have h : reTrace n (a * a) = ∑ i, ‖a (EuclideanSpace.basisFun (Fin n) ℂ i)‖ ^ 2 := by
    show (LinearMap.trace ℂ _ (a * a).toLinearMap).re = _
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℂ), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (inner ℂ _ (a (a (EuclideanSpace.basisFun (Fin n) ℂ i)))).re = _
    rw [← adjoint_inner_left, ha, inner_self_eq_norm_sq_to_K]
    norm_cast
  refine ⟨h ▸ Finset.sum_nonneg fun i _ => sq_nonneg _, fun h0 => ?_⟩
  rw [h, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h0
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext fun i => ?_)
  simpa using h0 i (Finset.mem_univ i)

end FurtherNotions.WeightFiltration
