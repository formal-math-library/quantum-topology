/-
Regular fibres of holomorphic maps and their Hamiltonian vector fields.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Projection
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Retraction
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regular fibres

A regular fibre is the set of zeros of a holomorphic map `G` of a Hermitian space whose derivative
is onto at each of them.  Its tangent spaces are the kernels of the derivative.  A function has a
Hamiltonian vector field on all levels of `G` near the fibre, the projection of the Hamiltonian
vector field of the whole space.

## Main definitions

* `SeidelSmith.IsRegularFibre G Y`.
* `SeidelSmith.hamiltonianField G y`: the Hamiltonian vector at `y` of a function, a linear map in
  the derivative of the function.
-/

open Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The set `Y` is the set of zeros of the holomorphic map `G`, whose derivative is onto at each of
them. -/
structure IsRegularFibre (G : E → W) (Y : Set E) : Prop where
  contDiff : ContDiff ℝ ∞ G
  differentiable : Differentiable ℂ G
  surjective : ∀ y ∈ Y, Surjective (fderiv ℂ G y)
  mem_iff : ∀ y, y ∈ Y ↔ G y = 0

/-- A family of complex linear maps is smooth if it is so as a family of real linear maps. -/
theorem contDiff_of_restrictScalars [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E →L[ℂ] W} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n fun x => (f x).restrictScalars ℝ) : ContDiff ℝ n f := by
  let L : (E →L[ℂ] W) →ₗ[ℝ] (E →L[ℝ] W) :=
    { toFun := fun A => A.restrictScalars ℝ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨M, hM⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun A B h => ContinuousLinearMap.ext fun v =>
      congrArg (fun T : E →L[ℝ] W => T v) h)
  have h : f = fun x => M.toContinuousLinearMap ((f x).restrictScalars ℝ) :=
    funext fun x => (congrArg (fun T => T (f x)) hM).symm
  rw [h]
  exact M.toContinuousLinearMap.contDiff.comp hf

/-- The imaginary part of a Hermitian product as a real bilinear map. -/
def imInner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun v w : E => (⟪v, w⟫_ℂ).im) (fun _ _ _ => by simp [inner_add_left])
      (fun r v w => by
        rw [← Complex.coe_smul, inner_smul_left]
        simp) (fun _ _ _ => by simp [inner_add_right]) fun r v w => by
        rw [← Complex.coe_smul, inner_smul_right]
        simp) 1 fun v w => by
    rw [one_mul, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm v w)

/-- The value of the imaginary part of the Hermitian product. -/
@[simp]
theorem imInner_apply (v w : E) : imInner E v w = (⟪v, w⟫_ℂ).im :=
  rfl

/-- The symplectic gradient: every real linear form is the product with a vector. -/
theorem exists_symplecticGradient [FiniteDimensional ℂ E] :
    ∃ J : (E →L[ℝ] ℝ) →L[ℝ] E, ∀ ℓ w, (⟪J ℓ, w⟫_ℂ).im = ℓ w := by
  have hi : Injective (imInner E : E →ₗ[ℝ] E →L[ℝ] ℝ) := (injective_iff_map_eq_zero _).2
    fun v hv => by
      have h := congrArg (fun ℓ : E →L[ℝ] ℝ => ℓ (Complex.I • v)) hv
      simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h
  have hs : Surjective (imInner E : E →ₗ[ℝ] E →L[ℝ] ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [← Subspace.dual_finrank_eq (K := ℝ) (V := E)]
      exact LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap)).1 hi
  obtain ⟨J, hJ⟩ := (imInner E : E →ₗ[ℝ] E →L[ℝ] ℝ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hs)
  exact ⟨J.toContinuousLinearMap, fun ℓ w =>
    congrArg (fun T : (E →L[ℝ] ℝ) →ₗ[ℝ] E →L[ℝ] ℝ => T ℓ w) hJ⟩

section Field

variable [FiniteDimensional ℂ E]

/-- The Hamiltonian vector of a function with the derivative `ℓ`, for the imaginary part of the
Hermitian product. -/
def symplecticGradient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (exists_symplecticGradient (E := E)).choose

/-- The Hamiltonian vector at `y`, on the level of `G` through `y`, of a function with the
derivative `ℓ`: the orthogonal projection of the symplectic gradient. -/
def hamiltonianField (G : E → W) (y : E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (fderiv ℂ G y).ker.starProjection.restrictScalars ℝ ∘L symplecticGradient E

variable {G : E → W} {y : E} {ℓ : E →L[ℝ] ℝ} {v w : E}

/-- The Hamiltonian vector is tangent to the level. -/
theorem fderiv_hamiltonianField : fderiv ℂ G y (hamiltonianField G y ℓ) = 0 :=
  Submodule.starProjection_apply_mem (fderiv ℂ G y).ker (symplecticGradient E ℓ)

/-- The product of the Hamiltonian vector with a tangent vector is the derivative. -/
theorem im_inner_hamiltonianField (hw : fderiv ℂ G y w = 0) :
    (⟪hamiltonianField G y ℓ, w⟫_ℂ).im = ℓ w := by
  have h : (fderiv ℂ G y).ker.starProjection w = w := Submodule.starProjection_eq_self_iff.2 hw
  change (⟪(fderiv ℂ G y).ker.starProjection (symplecticGradient E ℓ), w⟫_ℂ).im = ℓ w
  rw [Submodule.inner_starProjection_left_eq_right, h]
  exact exists_symplecticGradient.choose_spec ℓ w

omit [FiniteDimensional ℂ E] in
/-- A tangent vector is determined by the imaginary parts of its products with the tangent
vectors. -/
theorem eq_zero_of_im_inner (hv : fderiv ℂ G y v = 0)
    (h : ∀ w, fderiv ℂ G y w = 0 → (⟪v, w⟫_ℂ).im = 0) : v = 0 := by
  have h1 := h (Complex.I • v) (by rw [map_smul, hv, smul_zero])
  simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h1

/-- The Hamiltonian vector is the only tangent vector whose products are the derivative. -/
theorem eq_hamiltonianField (hv : fderiv ℂ G y v = 0)
    (h : ∀ w, fderiv ℂ G y w = 0 → (⟪v, w⟫_ℂ).im = ℓ w) : v = hamiltonianField G y ℓ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_im_inner (G := G) (y := y) ?_ fun w hw => ?_
  · rw [map_sub, hv, fderiv_hamiltonianField, sub_zero]
  · rw [inner_sub_left, Complex.sub_im, h w hw, im_inner_hamiltonianField hw, sub_self]

/-- The Hamiltonian vector depends only on the derivative along the level. -/
theorem hamiltonianField_congr {ℓ' : E →L[ℝ] ℝ} (h : ∀ w, fderiv ℂ G y w = 0 → ℓ w = ℓ' w) :
    hamiltonianField G y ℓ = hamiltonianField G y ℓ' :=
  eq_hamiltonianField fderiv_hamiltonianField fun w hw => by
    rw [im_inner_hamiltonianField hw, h w hw]

end Field

namespace IsRegularFibre

variable {G : E → W} {Y : Set E} (h : IsRegularFibre G Y)
include h

/-- A regular fibre is closed. -/
theorem isClosed : IsClosed Y := by
  have hY : Y = G ⁻¹' {0} := Set.ext h.mem_iff
  rw [hY]
  exact isClosed_singleton.preimage h.contDiff.continuous

/-- The real derivative of a holomorphic map is its complex derivative. -/
theorem fderiv_real (y : E) : fderiv ℝ G y = (fderiv ℂ G y).restrictScalars ℝ :=
  (h.differentiable y).fderiv_restrictScalars ℝ

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]

/-- The derivative is a smooth family of complex linear maps. -/
theorem contDiff_fderiv : ContDiff ℝ ∞ (fderiv ℂ G) :=
  contDiff_of_restrictScalars (by
    simpa only [← h.fderiv_real] using h.contDiff.fderiv_right (m := ∞) (by simp))

/-- The points where the derivative is onto form an open set. -/
theorem isOpen_regular : IsOpen {y | Surjective (fderiv ℂ G y)} :=
  isOpen_setOf_surjective.preimage h.contDiff_fderiv.continuous

/-- The Hamiltonian field is smooth where the derivative is onto. -/
theorem contDiffOn_hamiltonianField :
    ContDiffOn ℝ ∞ (hamiltonianField G) {y | Surjective (fderiv ℂ G y)} := by
  refine contDiffOn_clm_apply.2 fun ℓ y hy => ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffAt ℝ ∞ (fun z => (fderiv ℂ G z).ker.starProjection) y :=
    (contDiffAt_starProjection_ker hy).comp y h.contDiff_fderiv.contDiffAt
  exact ((ContinuousLinearMap.apply ℂ E (symplecticGradient E ℓ)).contDiff.restrict_scalars
    ℝ).contDiffAt.comp y h1

/-- The derivative at a point of the fibre has a right inverse. -/
theorem exists_rightInverse {y : E} (hy : G y = 0) :
    ∃ R : W →L[ℝ] E, ∀ w, fderiv ℝ G y (R w) = w := by
  obtain ⟨R, hR⟩ := exists_horizontalLift (E := E) (W := W)
  exact ⟨(R (fderiv ℂ G y)).restrictScalars ℝ, fun w => by
    rw [h.fderiv_real]
    exact (hR _ (h.surjective y ((h.mem_iff y).2 hy))).2.1 w⟩

end IsRegularFibre

end SeidelSmith
