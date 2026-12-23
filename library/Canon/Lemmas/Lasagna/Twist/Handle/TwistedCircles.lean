/-
Circles around an axis framed by any periodic field tangent to the sphere.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Circles

/-!
# Circles with a twisted framing

Circles of the 3-sphere around an axis, framed along each by a smooth periodic vector of `ℝ⁴`
tangent to the sphere and nowhere a multiple of the velocity, form a framed link.

## Main results

* `Lasagna.AxisCircles.exists_framedLink`: the link.
-/

open scoped Manifold ContDiff
open Metric Set Module

noncomputable section

namespace Lasagna.AxisCircles

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **The link of the circles with given framing vectors.** -/
theorem exists_framedLink {n : ℕ} (C : AxisCircles n) {v : Fin n → ℝ → E4}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hper : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hperp : ∀ i t, inner ℝ (C.point i t) (v i t) = 0)
    (hne : ∀ i t, ∀ c : ℝ, v i t ≠ c • C.velocity i t) :
    ∃ K : SphereLink, K.tangents = C.link.tangents ∧ ∀ w ∈ K.framing, ∃ i t,
      tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) w = ⟨C.point i t, v i t⟩ := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let f : Fin n → ℝ × ℝ → E4 := fun i p =>
    (Real.sqrt (1 + p.2 ^ 2 * ‖v i p.1‖ ^ 2))⁻¹ • (C.point i p.1 + p.2 • v i p.1)
  have hf1 : ∀ i p, ‖f i p‖ = 1 := fun i p => by
    have h : ‖C.point i p.1 + p.2 • v i p.1‖ ^ 2 = 1 + p.2 ^ 2 * ‖v i p.1‖ ^ 2 := by
      rw [norm_add_sq_real, C.norm_sq_point, real_inner_smul_right, hperp, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    have hp : 0 < Real.sqrt (1 + p.2 ^ 2 * ‖v i p.1‖ ^ 2) := by positivity
    show ‖(Real.sqrt (1 + p.2 ^ 2 * ‖v i p.1‖ ^ 2))⁻¹ • (C.point i p.1 + p.2 • v i p.1)‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, ← h, Real.sqrt_sq (norm_nonneg _),
      inv_mul_cancel₀]
    intro e
    rw [e] at h
    nlinarith [mul_nonneg (sq_nonneg p.2) (sq_nonneg ‖v i p.1‖)]
  have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun i => by
    have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => v i p.1 := (hv i).comp contDiff_fst
    exact (((contDiff_const.add ((contDiff_snd.pow 2).mul (hF.norm_sq ℝ))).sqrt
      fun p => by positivity).inv fun p => by positivity).smul
        (((C.contDiff_point i).comp contDiff_fst).add (contDiff_snd.smul hF))
  let F : Fin n → ℝ → TangentBundle (𝓡 3) (sphere (0 : E4) 1) := fun i t =>
    tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
      (fun p => (⟨f i p, mem_sphere_zero_iff_norm.2 (hf1 i p)⟩ : sphere (0 : E4) 1))
      ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩
  have hsph : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      fun p => (⟨f i p, mem_sphere_zero_iff_norm.2 (hf1 i p)⟩ : sphere (0 : E4) 1) := fun i =>
    ContMDiff.codRestrict_sphere (hfs i).contMDiff _
  have hFs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (F i) := fun i => by
    refine ((hsph i).contMDiff_tangentMap (m := ∞) (by simp)).comp fun t => ?_
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨(contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)).contMDiffAt, ?_⟩
    exact contMDiffAt_const (c := ((0 : ℝ), (1 : ℝ))) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)
  have hFp : ∀ i t, (F i t).proj = C.curve i t := fun i t => by
    refine Subtype.ext ?_
    rw [curve, coe_sweep_zero]
    show f i (t, 0) = _
    simp [f]
  have hval : ∀ i t, tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (F i t) =
      ⟨C.point i t, v i t⟩ := fun i t => by
    rw [← tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ))
      (⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
      ((hsph i).mdifferentiable (by simp) _)]
    refine Bundle.TotalSpace.ext (show f i (t, 0) = _ by simp [f]) (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 4) (f i) (t, 0) ((0 : ℝ), (1 : ℝ)) = _
    rw [mfderiv_eq_fderiv]
    have hline : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ))
    refine ((((hfs i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      hline).unique ?_)
    have h1 : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2 * ‖v i t‖ ^ 2))⁻¹) 0 0 := by
      have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖v i t‖ ^ 2) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v i t‖ ^ 2)).const_add (1 : ℝ)
      refine ((h.sqrt (by norm_num)).fun_inv (by norm_num)).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun s : ℝ => C.point i t + s • v i t) (v i t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v i t)).const_add (C.point i t)
    exact ((h1.fun_smul h2).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [f])
  refine ⟨{
    tangents := C.link.tangents
    framing := {w | ∃ i t, w = F i t}
    exists_parametrization' := ?_ }, rfl, fun w hw => ?_⟩
  · have hinj : Function.Injective (tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : E4) 1 → E4)) := by
      rintro ⟨p, a⟩ ⟨q, b⟩ e
      obtain rfl : p = q := Subtype.ext (congrArg Bundle.TotalSpace.proj e)
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (injective_mvfderiv_subtypeVal_sphere p
        (eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp e).2)))
    refine ⟨n, C.curves, F, hFs, fun i t => hinj ?_, hFp, fun i t c e => ?_, rfl, rfl⟩
    · rw [hval, hval, C.point_periodic i t, hper i t]
    · have h' := congrArg (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4)) e
      rw [hval] at h'
      refine hne i t c ((eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp h').2).trans ?_)
      show mfderiv (𝓡 3) (𝓡 4) _ (C.curve i t) (c • _) = _
      exact (map_smul _ c _).trans (congrArg (c • ·) (C.mfderiv_coe_curve i t))
  · obtain ⟨i, t, rfl⟩ := hw
    exact ⟨i, t, hval i t⟩

end Lasagna.AxisCircles

end
