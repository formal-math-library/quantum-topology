/-
Functions without maxima on holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.MaximumPrinciple
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Functions without maxima on holomorphic curves

Let `J` be an almost complex structure.  A smooth function `ρ` keeps holomorphic curves on one side
of its level sets if some positive multiple `μ` of the one-form `-dρ ∘ J` has `dμ (v, J v) ≥ 0`:
on a holomorphic curve `u` the function `ρ ∘ u` is then subharmonic up to terms of first order.
This is so at a convex end, where `ρ` is the height and `μ` the primitive of the symplectic form,
and where `ρ` is the real part of a holomorphic function.

## Main results

* `eventually_eq_of_isLocalMax`: near a maximum the function is constant on the curve.
-/

open Set Filter Complex FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z]

variable [IsManifold 𝓘(ℝ, E) ∞ Z]
  {J : ∀ z : Z, TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z}

/-- **A barrier for holomorphic curves.**  Let `ρ` be a smooth function on an open set on which a
smooth one-form `μ` is a positive multiple of `-dρ ∘ J`, and let `dμ (v, J v) ≥ 0` there.  If `ρ`
has a local maximum on a holomorphic curve, it is constant on the curve near that point. -/
theorem eventually_eq_of_isLocalMax (hJ : ∀ z v, J z (J z v) = -v) {U : Set Z} (hU : IsOpen U)
    {ρ f : Z → ℝ} (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ U) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f U)
    (hf0 : ∀ z ∈ U, 0 < f z) {μ : (z : Z) → TangentSpace 𝓘(ℝ, E) z [⋀^Fin 1]→L[ℝ] ℝ}
    (hμ : ∀ z ∈ U, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB 𝓘(ℝ, E) z μ) (range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) z z))
    (h : ∀ z ∈ U, ∀ v, μ z ![v] = -(f z * mvfderiv 𝓘(ℝ, E) ρ z (J z v)))
    (hd : ∀ z ∈ U, ∀ v, 0 ≤ Manifold.extDeriv 𝓘(ℝ, E) μ z ![v, J z v])
    {u : ℂ → Z} {w : ℂ} (hu : ∀ᶠ z in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z I = J (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)))
    (hw : u w ∈ U) (hm : IsLocalMax (ρ ∘ u) w) : ∀ᶠ z in 𝓝 w, ρ (u z) = ρ (u w) := by
  have hcont : ContinuousAt u w := hu.self_of_nhds.1.continuousAt
  obtain ⟨Ω, hΩ, hΩo, hwΩ⟩ := eventually_nhds_iff.1
    ((hu.and (hcont.eventually (hU.mem_nhds hw))).and hm)
  have hhol := fun z (hz : z ∈ Ω) => (hΩ z hz).1.1
  have hmap : ∀ z ∈ Ω, u z ∈ U := fun z hz => (hΩ z hz).1.2
  have hus : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u Ω := fun z hz => (hhol z hz).1.contMDiffWithinAt
  have hh : ContDiffOn ℝ ∞ (ρ ∘ u) Ω := contMDiffOn_iff_contDiffOn.1 (hρ.comp hus hmap)
  have hF : ContDiffOn ℝ ∞ (f ∘ u) Ω := contMDiffOn_iff_contDiffOn.1 (hf.comp hus hmap)
  have hsub : EmbeddedContact.IsSubharmonicOn (ρ ∘ u) Ω := by
    refine ⟨hh.of_le (by norm_cast), fun z hz => ?_⟩
    have hh' : ∀ v ∈ Ω, ContDiffAt ℝ ∞ (ρ ∘ u) v := fun v hv => hh.contDiffAt (hΩo.mem_nhds hv)
    have hF' : ∀ v ∈ Ω, ContDiffAt ℝ ∞ (f ∘ u) v := fun v hv => hF.contDiffAt (hΩo.mem_nhds hv)
    have hF0 : ∀ v ∈ Ω, 0 < (f ∘ u) v := fun v hv => hf0 _ (hmap v hv)
    refine ⟨fun v => -((f ∘ u) v)⁻¹ * dirDeriv 1 (f ∘ u) v,
      fun v => -((f ∘ u) v)⁻¹ * dirDeriv I (f ∘ u) v, ?_, ?_, ?_⟩
    · exact ((hF' z hz).continuousAt.inv₀ (hF0 z hz).ne').neg.mul
        (contDiffAt_dirDeriv (m := 0) (hF' z hz) (by norm_num)).continuousAt
    · exact ((hF' z hz).continuousAt.inv₀ (hF0 z hz).ne').neg.mul
        (contDiffAt_dirDeriv (m := 0) (hF' z hz) (by norm_num)).continuousAt
    filter_upwards [hΩo.mem_nhds hz] with v hv
    -- the pulled back form
    set θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u μ with hθ
    have hθ1 : ∀ y ∈ Ω, ∀ e : ℂ, θ y ![e] = -((f ∘ u) y * fderiv ℝ (ρ ∘ u) y (I * e)) := by
      intro y hy e
      have h1 : θ y ![e] = μ (u y) ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u y e] := by
        refine congrArg (μ (u y)) (funext fun i => ?_)
        fin_cases i
        rfl
      have h2 : J (u y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u y e) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u y (I * e) := by
        let D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u y
        let K : E →L[ℝ] E := J (u y)
        have k1 : D I = K (D 1) := (hhol y hy).2
        have k2 : K (K (D 1)) = -D 1 := hJ (u y) (D 1)
        have k3 : e = e.re • (1 : ℂ) + e.im • I := by simp [Complex.re_add_im]
        have k4 : I * e = e.re • I + e.im • (-1 : ℂ) := by
          apply Complex.ext <;> simp
        change K (D e) = D (I * e)
        rw [k4]
        conv_lhs => rw [k3]
        simp only [map_add, map_smul, map_neg, k1, k2]
      have h3 : fderiv ℝ (ρ ∘ u) y (I * e) =
          mvfderiv 𝓘(ℝ, E) ρ (u y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u y (I * e)) := by
        have k1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) ρ (u y) :=
          ((hρ _ (hmap y hy)).contMDiffAt (hU.mem_nhds (hmap y hy))).mdifferentiableAt (by simp)
        have k2 := mfderiv_comp y k1 ((hhol y hy).1.mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv] at k2
        exact congrArg (fun L : ℂ →L[ℝ] ℝ => L (I * e)) k2
      rw [h1, h (u y) (hmap y hy), h2, h3]
      rfl
    have hθd : DifferentiableAt ℝ θ v := by
      have h1 := Manifold.contDiffWithinAt_formInChart_pullback (x := v)
        (eventually_of_mem (hΩo.mem_nhds hv) fun y hy => (hhol y hy).1)
        (hμ (u v) (hmap v hv))
      rw [Manifold.formInChart_modelSpace] at h1
      have h2 := h1.differentiableWithinAt (by simp)
      rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at h2
      exact h2
    have h1 := Manifold.extDeriv_oneForm_apply hθd 1 I
    have h2 : 0 ≤ Manifold.extDeriv 𝓘(ℝ, ℂ) (M := ℂ) θ v ![(1 : ℂ), I] := by
      have h1 := Manifold.extDeriv_pullback_apply (x := v)
        (eventually_of_mem (hΩo.mem_nhds hv) fun y hy => (hhol y hy).1)
        ((hμ (u v) (hmap v hv)).differentiableWithinAt (by simp))
      rw [hθ, h1]
      refine (hd (u v) (hmap v hv) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u v (1 : ℂ))).trans_eq ?_
      refine congrArg (Manifold.extDeriv 𝓘(ℝ, E) μ (u v)) (funext fun i => ?_)
      fin_cases i
      · rfl
      · exact (hhol v hv).2.symm
    have h3 : fderiv ℝ (fun y => θ y ![I]) v 1 = (f ∘ u) v * dirDeriv 1 (dirDeriv 1 (ρ ∘ u)) v +
        dirDeriv 1 (f ∘ u) v * dirDeriv 1 (ρ ∘ u) v := by
      have h1 : (fun y => θ y ![I]) =ᶠ[𝓝 v] fun y => (f ∘ u) y * dirDeriv 1 (ρ ∘ u) y := by
        filter_upwards [hΩo.mem_nhds hv] with y hy
        rw [hθ1 y hy, I_mul_I, map_neg, mul_neg, neg_neg, dirDeriv]
      rw [h1.fderiv_eq]
      exact (dirDeriv_mul ((hF' v hv).differentiableAt (by simp))
        ((contDiffAt_dirDeriv (m := ∞) (hh' v hv) (by simp)).differentiableAt (by simp))).trans
        (add_comm _ _)
    have h4 : fderiv ℝ (fun y => θ y ![(1 : ℂ)]) v I =
        -((f ∘ u) v * dirDeriv I (dirDeriv I (ρ ∘ u)) v +
          dirDeriv I (f ∘ u) v * dirDeriv I (ρ ∘ u) v) := by
      have h1 : (fun y => θ y ![(1 : ℂ)]) =ᶠ[𝓝 v]
          fun y => -((f ∘ u) y * dirDeriv I (ρ ∘ u) y) := by
        filter_upwards [hΩo.mem_nhds hv] with y hy
        rw [hθ1 y hy, mul_one, dirDeriv]
      rw [h1.fderiv_eq]
      refine dirDeriv_neg.trans (congrArg _ ?_)
      exact (dirDeriv_mul ((hF' v hv).differentiableAt (by simp))
        ((contDiffAt_dirDeriv (m := ∞) (hh' v hv) (by simp)).differentiableAt (by simp))).trans
        (add_comm _ _)
    rw [h1, h3, h4] at h2
    have h5 := hF0 v hv
    have h6 : (f ∘ u) v * (-((f ∘ u) v)⁻¹ * dirDeriv 1 (f ∘ u) v * dirDeriv 1 (ρ ∘ u) v +
        -((f ∘ u) v)⁻¹ * dirDeriv I (f ∘ u) v * dirDeriv I (ρ ∘ u) v) ≤
        (f ∘ u) v * EmbeddedContact.complexLaplacian (ρ ∘ u) v := by
      unfold EmbeddedContact.complexLaplacian
      have : (f ∘ u) v * (-((f ∘ u) v)⁻¹ * dirDeriv 1 (f ∘ u) v * dirDeriv 1 (ρ ∘ u) v +
          -((f ∘ u) v)⁻¹ * dirDeriv I (f ∘ u) v * dirDeriv I (ρ ∘ u) v) =
          -(dirDeriv 1 (f ∘ u) v * dirDeriv 1 (ρ ∘ u) v +
            dirDeriv I (f ∘ u) v * dirDeriv I (ρ ∘ u) v) := by
        field_simp
        ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_left h6 h5
  exact EmbeddedContact.eventually_eq_of_le_planeLaplacian hΩo hsub hwΩ fun v hv => (hΩ v hv).2

end FurtherProofs.TautFoliation
