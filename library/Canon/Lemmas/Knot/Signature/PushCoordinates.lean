/-
The parameter of the pages of a pushed surface as a smooth coordinate.
-/
import Canon.Lemmas.Knot.SeifertCollar
import Canon.Lemmas.Knot.SeifertMatrixTransport
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# The parameter of the pages of a pushed surface

Let `v` be a smooth field of `ℝ³` and let the surface `F` be moved by `x ↦ x + a v(x)`.  Near the
image of an interior point at which `v` is a positive multiple of the normal, every point is
`q + s v(q)` for a point `q` of `F` and a number `s` near `a`, and `s` is a smooth function that
grows in the direction of the normal of the moved surface.

## Main results

* `Knot.exists_pushCoordinate`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A vector `w` with `w + a T w = h ν`, `‖ν‖ = 1`, `|a| ‖T‖ ≤ 1 / 4` and `0 < h` has a positive
component along `ν`. -/
theorem inner_pos_of_add_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {a h : ℝ} {n w : E} (hn : ‖n‖ = 1) (hh : 0 < h) (haT : |a| * ‖T‖ ≤ 1 / 4)
    (hw : w + a • T w = h • n) : 0 < inner ℝ n w := by
  have hTw : ‖a • T w‖ ≤ 1 / 4 * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |a| * ‖T w‖ ≤ |a| * (‖T‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm w) (abs_nonneg a)
      _ ≤ 1 / 4 * ‖w‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right haT (norm_nonneg w)
  have hwh : ‖w‖ ≤ h + 1 / 4 * ‖w‖ := by
    calc ‖w‖ = ‖h • n - a • T w‖ := by rw [← hw, add_sub_cancel_right]
      _ ≤ ‖h • n‖ + ‖a • T w‖ := norm_sub_le _ _
      _ ≤ h + 1 / 4 * ‖w‖ := by
          rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hh.le]
          linarith
  have h1 : inner ℝ n w = h - inner ℝ n (a • T w) := by
    rw [show w = h • n - a • T w by rw [← hw, add_sub_cancel_right], inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hn, ← hw, add_sub_cancel_right]
    ring
  have h2 : |inner ℝ n (a • T w)| ≤ ‖a • T w‖ := by
    have := abs_real_inner_le_norm n (a • T w)
    rwa [hn, one_mul] at this
  have h3 := (abs_le.1 h2).2
  nlinarith

/-- The derivative of `x ↦ x + a v(x)`. -/
theorem fderiv_id_add_smul (hv : ContDiff ℝ ∞ v) (a : ℝ) (p u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun x => x + a • v x) p u = u + a • fderiv ℝ v p u := by
  have h : HasFDerivAt (fun x => x + a • v x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + a • fderiv ℝ v p) p :=
    (hasFDerivAt_id p).add (((hv.differentiable (by simp) p).hasFDerivAt).const_smul a)
  rw [h.fderiv]
  rfl

/-- **The page parameter near a pushed interior point.**  Let `Φ` be the diffeomorphism
`x ↦ x + a v(x)`, with `|a| ‖dv‖ ≤ 1 / 4` at the interior point `p` of `F`, where `v p` is a
positive multiple of the unit normal `ν p`.  Near `Φ p` a smooth function `f` gives every point
`z` as `q + f(z) v(q)` with `q ∈ F` off `C`; it takes the value `a` at `Φ p`, and there it grows
along the transported normal. -/
theorem exists_pushCoordinate (hC : IsClosed C) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hperp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (hv : ContDiff ℝ ∞ v) {a h : ℝ}
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hΦ : ∀ x, Φ x = x + a • v x) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F \ C)
    (hνp : ‖ν p‖ = 1) (hh : 0 < h) (hvp : v p = h • ν p) (ha : |a| * ‖fderiv ℝ v p‖ ≤ 1 / 4) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen W ∧ Φ p ∈ W ∧ ContDiffOn ℝ ∞ f W ∧ f (Φ p) = a ∧
      (∀ z ∈ W, ∃ q ∈ F \ C, z = q + f z • v q) ∧
      0 < fderiv ℝ f (Φ p) (transportUnitNormal Φ ν (Φ p)) := by
  obtain ⟨φ, hφ, hpφ, hFφ⟩ := hint p hp
  have hp0 : φ p 0 = 0 := chart_mem_of_mem hFφ hpφ hp.1
  have hperp' : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 = 0 →
      inner ℝ (ν p) (fderiv ℝ φ.symm (φ p) u) = 0 := by
    intro u hu
    obtain ⟨γ, δ, hδ, hγF, hγ0, hγd⟩ := exists_curve_of_chart hφ hFφ hpφ (v := u) fun s _ => by
      show (φ p + s • u) 0 = 0
      simp [hp0, hu]
    have h := hperp γ _ hγF hγd
    rw [hγ0, inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left hδ.ne'
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).contDiffOn
  set V : Set (EuclideanSpace ℝ (Fin 3)) :=
    flatProj ⁻¹' (φ.target ∩ φ.symm ⁻¹' Cᶜ) with hV
  have hVo : IsOpen V :=
    (φ.symm.continuousOn.isOpen_inter_preimage φ.open_target hC.isOpen_compl).preimage
      flatProj.continuous
  have hG : ContDiffOn ℝ ∞ (normalChart φ v) V := by
    have h2 : ContDiffOn ℝ ∞ (fun z => φ.symm (flatProj z)) V :=
      hsymm.comp flatProj.contDiff.contDiffOn fun z hz => hz.1
    exact h2.add ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffOn.smul (hv.comp_contDiffOn h2))
  set y₀ := φ p + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hy₀
  have hflat : flatProj y₀ = φ p := flatProj_add_smul hp0 a
  have hy₀0 : y₀ 0 = a := by simp [hy₀, hp0]
  have hy₀V : y₀ ∈ V := by
    show flatProj y₀ ∈ φ.target ∩ φ.symm ⁻¹' Cᶜ
    rw [hflat]
    exact ⟨φ.map_source hpφ, by rw [mem_preimage, φ.left_inv hpφ]; exact hp.2⟩
  have hGy₀ : normalChart φ v y₀ = Φ p := by
    rw [normalChart, hflat, hy₀0, φ.left_inv hpφ, hΦ]
  set A := (fderiv ℝ Φ p).comp ((fderiv ℝ φ.symm (φ p)).comp flatProj) +
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (v p) with hA
  have hdΦ : ∀ u, fderiv ℝ Φ p u = u + a • fderiv ℝ v p u := fun u => by
    rw [show (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = fun x => x + a • v x from
      funext hΦ]
    exact fderiv_id_add_smul hv a p u
  have hGd : HasFDerivAt (normalChart φ v) A y₀ := by
    have h1 : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ p)) (flatProj y₀) := by
      rw [hflat]
      exact ((hsymm.contDiffAt (φ.open_target.mem_nhds (φ.map_source hpφ))).differentiableAt
        (by simp)).hasFDerivAt
    have h2 := HasFDerivAt.comp (g := φ.symm) (f := fun z => flatProj z) y₀ h1 flatProj.hasFDerivAt
    have hvd : HasFDerivAt v (fderiv ℝ v p) (φ.symm (flatProj y₀)) := by
      rw [hflat, φ.left_inv hpφ]
      exact (hv.differentiable (by simp) p).hasFDerivAt
    have h3 := hvd.comp y₀ h2
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z 0)
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y₀ :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    refine (h2.add (h0.smul h3)).congr_fderiv ?_
    ext u : 1
    simp [hA, hdΦ, hy₀0, hflat, φ.left_inv hpφ]
    abel
  set w := fderiv ℝ Φ.symm (Φ p) (v p)
  have hdw : fderiv ℝ Φ p w = v p := by
    have := fderiv_diffeo_comp_symm Φ (Φ p) (v p)
    rwa [Φ.symm_apply_apply] at this
  have hc : 0 < inner ℝ (ν p) w := by
    refine inner_pos_of_add_smul_eq hνp hh ha ?_
    rw [← hdΦ, hdw, hvp]
  set N := transportNormal Φ ν (Φ p)
  have hN : ∀ u, inner ℝ N (A u) = u 0 * inner ℝ (ν p) w := by
    intro u
    rw [inner_transportNormal, Φ.symm_apply_apply]
    simp only [hA, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, fderiv_diffeo_symm_comp]
    rw [inner_add_right, inner_smul_right, hperp' _ (flatProj_apply_zero u), zero_add]
    rfl
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 : u 0 = 0 := by
      have h2 := hN u
      rw [hu, inner_zero_right] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_right hc.ne'
    have h3 : fderiv ℝ Φ p (fderiv ℝ φ.symm (φ p) u) = 0 := by
      simpa [hA, h1, flatProj_of_apply_zero h1] using hu
    have h4 := fderiv_diffeo_symm_comp Φ p (fderiv ℝ φ.symm (φ p) u)
    rw [h3, map_zero] at h4
    have h5 := fderiv_chart_comp_symm hφ hpφ u
    rw [← h4, map_zero] at h5
    exact h5.symm
  let A' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
  have hAA' : (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = A := by
    ext u : 1
    rfl
  rw [← hAA'] at hGd
  obtain ⟨Γ, hΓy, hΓV, hΓ, -, hΓs⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hVo hy₀V hG hGd
  have hΦpT : Φ p ∈ Γ.target := by
    rw [← hGy₀, ← hΓ]
    exact Γ.map_source hΓy
  have hsymm_p : Γ.symm (Φ p) = y₀ := by rw [← hGy₀, ← hΓ, Γ.left_inv hΓy]
  refine ⟨Γ.target, fun z => Γ.symm z 0, Γ.open_target, hΦpT,
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      hΓs, (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hsymm_p).trans hy₀0, fun z hz => ?_, ?_⟩
  · obtain ⟨hy1, hy2⟩ := hΓV (Γ.map_target hz)
    refine ⟨φ.symm (flatProj (Γ.symm z)), ⟨?_, hy2⟩, ?_⟩
    · have h : flatProj (Γ.symm z) ∈ φ '' (φ.source ∩ F) := by
        rw [hFφ]
        exact ⟨hy1, flatProj_apply_zero _⟩
      obtain ⟨q, hq, hq'⟩ := h
      rw [← hq', φ.left_inv hq.1]
      exact hq.2
    · conv_lhs => rw [← Γ.right_inv hz, hΓ]
      rfl
  · have hd : HasFDerivAt Γ (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (Γ.symm (Φ p)) := by
      rw [hsymm_p]
      exact hGd.congr_of_eventuallyEq (Filter.Eventually.of_forall hΓ)
    have hs := Γ.hasFDerivAt_symm hΦpT hd
    have hf : HasFDerivAt (fun z => Γ.symm z 0)
        ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (A'.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) (Φ p) :=
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp (Φ p) hs
    rw [hf.fderiv]
    set n := transportUnitNormal Φ ν (Φ p)
    have hν1 : ‖ν (Φ.symm (Φ p))‖ = 1 := by rwa [Φ.symm_apply_apply]
    have hpos : 0 < inner ℝ N n := by
      rw [show n = ‖N‖⁻¹ • N from transportUnitNormal_eq Φ hν1, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have := norm_pos_iff.2 (transportNormal_ne_zero Φ hν1)
      positivity
    have hu := hN (A'.symm n)
    rw [show A (A'.symm n) = n by rw [← hAA']; exact A'.apply_symm_apply n] at hu
    show 0 < A'.symm n 0
    rw [hu] at hpos
    exact (mul_pos_iff_of_pos_right hc).1 hpos

end Knot
