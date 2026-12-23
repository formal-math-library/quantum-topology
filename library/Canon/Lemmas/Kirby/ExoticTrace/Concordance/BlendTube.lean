/-
Tubes over one disc are blended into each other.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Blending tubes over a disc

Two tubes with the same core are blended by a cut-off of the parameter of the core.  The core is
unchanged and along it the differential is the convex combination of the two differentials, so
the blend is again a tube where all these combinations are non-singular.

## Main results

* `Kirby.ExoticTrace.fderiv_blend`: the differential along the core.
* `Kirby.ExoticTrace.exists_radius_forall_injective`: where the combinations are non-singular.
* `Kirby.ExoticTrace.exists_fibrePath`: changes of the fibre isotopic to the identity.
-/

open Set Metric Function Filter
open scoped Topology ContDiff

noncomputable section

namespace Kirby.ExoticTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The blend of two maps of the product by a cut-off of the first coordinate. -/
def blend (χ : ℂ → ℝ) (Δ R : ℂ × ℂ → E) (q : ℂ × ℂ) : E := Δ q + χ q.1 • (R q - Δ q)

variable {χ : ℂ → ℝ} {Δ R : ℂ × ℂ → E} {q : ℂ × ℂ} {z : ℂ}

theorem blend_of_eq_one (h : χ q.1 = 1) : blend χ Δ R q = R q := by simp [blend, h]

theorem blend_of_eq_zero (h : χ q.1 = 0) : blend χ Δ R q = Δ q := by simp [blend, h]

theorem blend_of_eq (h : χ q.1 ≠ 0 → R q = Δ q) : blend χ Δ R q = Δ q := by
  rcases eq_or_ne (χ q.1) 0 with h' | h'
  · exact blend_of_eq_zero h'
  · simp [blend, h h']

/-- The blend is smooth when the second map is smooth where the cut-off lives. -/
theorem contDiff_blend (hΔ : ContDiff ℝ ∞ Δ) (hχ : ContDiff ℝ ∞ χ)
    (hR : ∀ q : ℂ × ℂ, χ =ᶠ[𝓝 q.1] 0 ∨ ContDiffAt ℝ ∞ R q) : ContDiff ℝ ∞ (blend χ Δ R) :=
  contDiff_iff_contDiffAt.2 fun q => by
    rcases hR q with h | h
    · refine hΔ.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually h] with p hp using blend_of_eq_zero hp
    · exact hΔ.contDiffAt.add
        ((hχ.comp contDiff_fst).contDiffAt.smul (h.sub hΔ.contDiffAt))

/-- Where the two maps have one value the differential of the blend is a combination of theirs. -/
theorem fderiv_blend (hΔ : DifferentiableAt ℝ Δ q) (hR : DifferentiableAt ℝ R q)
    (hχ : DifferentiableAt ℝ χ q.1) (he : R q = Δ q) :
    fderiv ℝ (blend χ Δ R) q =
      fderiv ℝ Δ q + χ q.1 • (fderiv ℝ R q - fderiv ℝ Δ q) := by
  have hχ' : HasFDerivAt (fun p : ℂ × ℂ => χ p.1) _ q :=
    hχ.hasFDerivAt.comp (f := Prod.fst) q hasFDerivAt_fst
  have h := hΔ.hasFDerivAt.add (hχ'.fun_smul (hR.hasFDerivAt.sub hΔ.hasFDerivAt))
  have h' : HasFDerivAt (blend χ Δ R) _ q := h
  rw [h'.fderiv]
  simp [he]

/-- Combinations that are non-singular on a compact set are so near it. -/
theorem exists_radius_forall_injective {F G : ℂ → (ℂ × ℂ) →L[ℝ] E} {C : Set ℂ} (hC : IsCompact C)
    (hF : ∀ z ∈ C, ContinuousAt F z) (hG : ∀ z ∈ C, ContinuousAt G z)
    (h : ∀ z ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, Injective (F z + t • (G z - F z))) :
    ∃ r > 0, ∀ z, ∀ c ∈ C, dist z c ≤ r → ∀ t ∈ Icc (0 : ℝ) 1,
      Injective (F z + t • (G z - F z)) := by
  have hev : ∀ᶠ z in 𝓝ˢ C, ∀ t ∈ Icc (0 : ℝ) 1, Injective (F z + t • (G z - F z)) :=
    eventually_nhdsSet_iff_forall.2 fun c hc =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
        have hc' : ContinuousAt (fun p : ℂ × ℝ => F p.1 + p.2 • (G p.1 - F p.1)) (c, t) :=
          ((hF c hc).comp' continuousAt_fst).add (continuousAt_snd.smul
            (((hG c hc).comp' continuousAt_fst).sub ((hF c hc).comp' continuousAt_fst)))
        exact hc'.eventually ((ContinuousLinearMap.isOpen_injective).mem_nhds (h c hc t ht))
  obtain ⟨r, hr, hsub⟩ := hC.exists_cthickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hev)
  exact ⟨r, hr, fun z c hc hz =>
    interior_subset (hsub (mem_cthickening_of_dist_le z c r C hc hz))⟩

/-- A linear map of the plane with positive determinant is the end of a smooth path of
non-singular ones from the identity. -/
theorem exists_fibrePath (N : ℂ →L[ℝ] ℂ) (hN : 0 < N.det) :
    ∃ P : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ P ∧ P 0 = ContinuousLinearMap.id ℝ ℂ ∧ P 1 = N ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Injective (P t) := by
  set α := (N 1 - Complex.I * N Complex.I) / 2 with hαdef
  set β := (N 1 + Complex.I * N Complex.I) / 2 with hβdef
  have hdet : Complex.normSq β < Complex.normSq α := by
    have h : N.det = (N 1).re * (N Complex.I).im - (N Complex.I).re * (N 1).im := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    simp [α, β, Complex.normSq_apply]
    linarith
  have hα : α ≠ 0 := fun h => by
    rw [h, map_zero] at hdet
    exact (Complex.normSq_nonneg β).not_gt hdet
  refine ⟨fun t => Complex.exp ((t : ℂ) * Complex.log α) • (ContinuousLinearMap.id ℝ ℂ +
    t • (ContinuousLinearMap.mul ℝ ℂ (β / α)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)), ?_, ?_, ?_,
    fun t ht => ?_⟩
  · have he : ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((t : ℂ) * Complex.log α) :=
      ContDiff.cexp (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact he.smul
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  · simp
  · ext v
    · have hv : N v = v.re • N 1 + v.im • N Complex.I := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp [Complex.real_smul]
      simp only [Complex.ofReal_one, one_mul, Complex.exp_log hα, one_smul, smul_apply,
        add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul, mul_add, ← mul_assoc, mul_div_cancel₀ _ hα]
      simp [hv, α, β]
      apply Complex.ext <;> simp <;> ring
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp at hv
    by_contra hv0
    have h := congrArg norm (eq_neg_of_add_eq_zero_left hv)
    have hlt : ‖β / α‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hα)]
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by rwa [Complex.sq_norm, Complex.sq_norm])
    simp [abs_of_nonneg ht.1] at h
    have : t * (‖β / α‖ * ‖v‖) < ‖v‖ := by
      have hv' := norm_pos_iff.2 hv0
      calc t * (‖β / α‖ * ‖v‖) ≤ 1 * (‖β / α‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ < ‖v‖ := by rw [one_mul]; exact mul_lt_of_lt_one_left hv' hlt
    rw [norm_div] at this
    linarith

/-- A map of the product that fixes the first axis and carries the second axis with the
non-singular normal part `N` has the determinant of `N`. -/
theorem det_eq_of_triangular (M : ℂ × ℂ →L[ℝ] ℂ × ℂ) (N : ℂ →L[ℝ] ℂ)
    (h1 : ∀ u, M (u, 0) = (u, 0)) (h2 : ∀ b, (M (0, b)).2 = N b) :
    LinearMap.det (M : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = N.det := by
  classical
  let e := Complex.basisOneI
  rw [← LinearMap.det_toMatrix (e.prod e), ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix e (N : ℂ →ₗ[ℝ] ℂ)]
  have : LinearMap.toMatrix (e.prod e) (e.prod e) (M : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
      Matrix.fromBlocks 1 (Matrix.of fun i j => e.repr (M (0, e j)).1 i) 0
        (LinearMap.toMatrix e e (N : ℂ →ₗ[ℝ] ℂ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, h1, h2, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

end Kirby.ExoticTrace

end
