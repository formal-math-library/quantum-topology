/-
The frame of a framed knot of the three-sphere.
-/
import Canon.Lemmas.Geometry.Conifold.NormalFrame
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereFrame

/-!
# Frames along framed knots of the sphere

## Main results

* `SkeinCount.apply_eq_det`: the last vector of a positive frame in terms of the others.
* `SkeinCount.exists_isKnotFrame_of_framing`: a framed knot of the sphere has a smooth frame.
-/

open ConifoldTransition Function Real
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SkeinCount

/-- The last vector of a positive orthonormal frame of four-space in terms of the others. -/
theorem apply_eq_det {g T N M : EuclideanSpace ℝ (Fin 4)} (h : Orthonormal ℝ ![g, T, N, M])
    (hd : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M]) (i : Fin 4) :
    M i = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![g, T, N, EuclideanSpace.single i 1] := by
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hs := (h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have h1 : e.det ![g, T, N, M] = 1 := by
    have h2 := (EuclideanSpace.basisFun (Fin 4) ℝ).det_to_matrix_orthonormalBasis_real
      (OrthonormalBasis.mk h hs)
    rw [OrthonormalBasis.coe_mk] at h2
    exact h2.resolve_right fun h3 => by linarith
  have h2 := DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update h.linearIndependent hs 3)
    (EuclideanSpace.single i 1)
  rw [h1, one_smul] at h2
  have h3 := (OrthonormalBasis.mk h hs).repr_apply_apply (EuclideanSpace.single i (1 : ℝ)) 3
  rw [OrthonormalBasis.coe_mk] at h3
  calc M i = ⟪![g, T, N, M] 3, EuclideanSpace.single i (1 : ℝ)⟫ := by
        rw [EuclideanSpace.inner_single_right]
        simp
    _ = (OrthonormalBasis.mk h hs).repr (EuclideanSpace.single i (1 : ℝ)) 3 := h3.symm
    _ = e.det (update ![g, T, N, M] 3 (EuclideanSpace.single i 1)) := by
        refine Eq.trans ?_ h2
        rw [← OrthonormalBasis.coe_toBasis_repr_apply]
        simp [OrthonormalBasis.mk]
    _ = _ := congrArg e.det (funext fun j => by fin_cases j <;> rfl)

/-- **A framed knot of the sphere** has a smooth positive orthonormal frame: the second vector has
the direction of the knot and the third that of the normal part of the framing. -/
theorem exists_isKnotFrame_of_framing {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hγ : ContDiff ℝ ∞ γ) (hw : ContDiff ℝ ∞ w) (hγp : Periodic γ (2 * π))
    (hwp : Periodic w (2 * π)) (h1 : ∀ t, ‖γ t‖ = 1) (hγw : ∀ t, ⟪γ t, w t⟫ = 0)
    (h0 : ∀ t, LinearIndependent ℝ ![deriv γ t, w t])
    (hi : ∀ t t', γ t = γ t' → ∃ n : ℤ, t - t' = n * (2 * π)) :
    ∃ T N M, IsKnotFrame γ T N M ∧
      (∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, N t, M t]) ∧
      ∀ t, ∃ r b : ℝ, 0 < r ∧ w t = r • N t + b • T t := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hdp : Periodic (deriv γ) (2 * π) := fun t => by
    rw [← deriv_comp_add_const, show (fun x => γ (x + 2 * π)) = γ from funext hγp]
  have hγd : ∀ t, ⟪γ t, deriv γ t⟫ = 0 := fun t => by
    have h2 := (hγ.differentiable (by simp) t).hasDerivAt
    have h3 := (h2.inner ℝ h2).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun y => by
        show ⟪γ y, γ y⟫ = 1
        rw [real_inner_self_eq_norm_sq, h1, one_pow]))
    linarith [real_inner_comm (γ t) (deriv γ t)]
  choose T N M ho hdet hT hN using fun t => exists_frame (h1 t) (hγd t) (hγw t) (h0 t)
  have hn : ∀ {r : ℝ} {x : EuclideanSpace ℝ (Fin 4)}, 0 < r → ‖x‖ = 1 →
      ‖r • x‖⁻¹ • r • x = x := fun {r x} hr hx => by
    rw [norm_smul, hx, mul_one, norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
  have hTe : T = fun t => ‖deriv γ t‖⁻¹ • deriv γ t := funext fun t => by
    obtain ⟨r, hr, h⟩ := hT t
    exact h ▸ (hn hr ((ho t).1 1)).symm
  have hTs : ContDiff ℝ ∞ T := by
    rw [hTe]
    exact ((hd.norm ℝ fun t => (h0 t).ne_zero 0).inv fun t =>
      norm_ne_zero_iff.2 ((h0 t).ne_zero 0)).smul hd
  have hNe' : ∀ t, ∃ r : ℝ, 0 < r ∧ w t - ⟪T t, w t⟫ • T t = r • N t := fun t => by
    obtain ⟨r, b, hr, h⟩ := hN t
    have h2 : ⟪T t, N t⟫ = 0 := (ho t).2 (i := 1) (j := 2) (by decide)
    have h3 : ‖T t‖ = 1 := (ho t).1 1
    refine ⟨r, hr, ?_⟩
    rw [h]
    simp [inner_add_right, real_inner_smul_right, h2, h3]
  have hNe : N = fun t => ‖w t - ⟪T t, w t⟫ • T t‖⁻¹ • (w t - ⟪T t, w t⟫ • T t) :=
    funext fun t => by
      obtain ⟨r, hr, h⟩ := hNe' t
      exact h ▸ (hn hr ((ho t).1 2)).symm
  have hne : ∀ t, w t - ⟪T t, w t⟫ • T t ≠ 0 := fun t => by
    obtain ⟨r, hr, h⟩ := hNe' t
    rw [h]
    exact smul_ne_zero hr.ne' ((ho t).ne_zero 2)
  have hNs : ContDiff ℝ ∞ N := by
    have h2 := hw.sub ((hTs.inner ℝ hw).smul hTs)
    rw [hNe]
    exact ((h2.norm ℝ hne).inv fun t => norm_ne_zero_iff.2 (hne t)).smul h2
  have hMs : ContDiff ℝ ∞ M := contDiff_euclidean.2 fun i => by
    have h2 : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 4)} (j : Fin 4), ContDiff ℝ ∞ f →
        ContDiff ℝ ∞ fun t => f t j := fun j hf =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hf
    rw [show (fun t => M t i) = _ from funext fun t => apply_eq_det (ho t) (hdet t) i]
    simp only [Module.Basis.det_apply, Matrix.det_apply']
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun j _ => ?_)
    fin_cases j
    · exact h2 _ hγ
    · exact h2 _ hTs
    · exact h2 _ hNs
    · exact contDiff_const
  have hp : ∀ t, T (t + 2 * π) = T t ∧ N (t + 2 * π) = N t ∧ M (t + 2 * π) = M t := fun t =>
    frame_unique (hγp t ▸ ho (t + 2 * π)) (hγp t ▸ hdet (t + 2 * π)) (hdp t ▸ hT (t + 2 * π))
      (hwp t ▸ hN (t + 2 * π)) (ho t) (hdet t) (hT t) (hN t)
  exact ⟨T, N, M, ⟨hγ, hTs, hNs, hMs, hγp, fun t => (hp t).1, fun t => (hp t).2.1,
    fun t => (hp t).2.2, ho, fun t => by
      obtain ⟨r, hr, h⟩ := hT t
      rw [h, norm_smul, show ‖T t‖ = 1 from (ho t).1 1, mul_one, norm_of_nonneg hr.le],
    fun t => (h0 t).ne_zero 0, hi⟩, hdet, hN⟩

end SkeinCount
