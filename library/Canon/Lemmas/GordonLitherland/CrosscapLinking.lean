/-
Linking numbers of curves in a ball under linear maps and embeddings.
-/
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Analysis.Hadamard

/-!
# Linking numbers in a small ball

A linear isomorphism of space multiplies the Gauss linking integral of two disjoint closed curves
by the sign of its determinant, and so does a smooth map that is injective on a ball containing
the curves, with the determinant of its differential at the centre.

## Main results

* `Knot.GordonLitherland.linkingIntegral_comp_linearMap`.
* `Knot.GordonLitherland.linkingIntegral_comp_of_injOn_ball`.
-/

open Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace Knot.GordonLitherland

variable {c₁ c₂ : ℝ → E3}

/-- A linear map of positive determinant keeps the linking integral. -/
theorem linkingIntegral_comp_linearMap_of_det_pos {A : E3 →L[ℝ] E3} (hA : 0 < A.det)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    linkingIntegral (fun s => A (c₁ s)) (fun t => A (c₂ t)) = linkingIntegral c₁ c₂ := by
  obtain ⟨γ, hγ, h0, h1, hdet⟩ := A.exists_path_of_det_pos hA
  have hloc : IsLocallyConstant fun x => linkingIntegral (fun s => γ x (c₁ s))
      (fun t => γ x (c₂ t)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((isOpen_ne.preimage ContinuousLinearMap.continuous_det).mem_nhds
        (show γ x₀ ∈ (fun B : E3 →L[ℝ] E3 => B.det) ⁻¹' {d | d ≠ 0} from hdet x₀))
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (ball_mem_nhds (γ x₀) hr)] with x hx
    set B : ℝ → E3 →L[ℝ] E3 := fun u =>
      γ x₀ + Real.smoothTransition u • (γ x - γ x₀) with hB
    have hBmem : ∀ u, B u ∈ ball (γ x₀) r := fun u => by
      rw [hB, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (Real.smoothTransition.nonneg u)]
      rw [mem_preimage, mem_ball, dist_eq_norm] at hx
      nlinarith [norm_nonneg (γ x - γ x₀), Real.smoothTransition.le_one u,
        Real.smoothTransition.nonneg u]
    have hBs : ContDiff ℝ 2 B :=
      contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
    have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun u s => B u (c₁ s))
      (g₂ := fun u t => B u (c₂ t))
      ((hBs.comp contDiff_fst).clm_apply (h₁.comp contDiff_snd))
      ((hBs.comp contDiff_fst).clm_apply (h₂.comp contDiff_snd))
      (fun u s => congrArg (B u) (hp₁ s)) (fun u t => congrArg (B u) (hp₂ t))
      (fun u s t h => hne s t (sub_eq_zero.1 (ContinuousLinearMap.eq_zero_of_det_ne_zero
        (hball (hBmem u)) (by rw [map_sub, h, sub_self])))) 1 0
    simpa [hB] using key
  have h := hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (0 : ℝ))
    (mem_univ (1 : ℝ))
  simp only [h0, h1] at h
  simpa using h

/-- The reflection of space in its first two coordinates' plane, as a linear map. -/
def mirrorMap : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- The reflection written in coordinates. -/
theorem mirrorMap_apply (x : E3) : mirrorMap x = !₂[x 0, x 1, -x 2] := rfl

/-- The reflection is an involution. -/
theorem mirrorMap_mirrorMap (x : E3) : mirrorMap (mirrorMap x) = x := by
  ext i; fin_cases i <;> simp [mirrorMap_apply]

/-- The reflection reverses orientation. -/
theorem det_mirrorMap : mirrorMap.det = -1 := by
  show LinearMap.det (mirrorMap : E3 →ₗ[ℝ] E3) = -1
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, mirrorMap_apply]

/-- **A linear isomorphism multiplies the linking integral by the sign of its determinant.** -/
theorem linkingIntegral_comp_linearMap {A : E3 →L[ℝ] E3} (hA : A.det ≠ 0)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    linkingIntegral (fun s => A (c₁ s)) (fun t => A (c₂ t)) =
      Real.sign A.det * linkingIntegral c₁ c₂ := by
  rcases lt_or_gt_of_ne hA with h | h
  · have hd : 0 < (A.comp mirrorMap).det := by
      show 0 < LinearMap.det ((A : E3 →ₗ[ℝ] E3) ∘ₗ (mirrorMap : E3 →ₗ[ℝ] E3))
      rw [LinearMap.det_comp]
      change 0 < A.det * mirrorMap.det
      rw [det_mirrorMap]; linarith
    have e := linkingIntegral_comp_linearMap_of_det_pos hd
      (c₁ := fun s => mirrorMap (c₁ s)) (c₂ := fun t => mirrorMap (c₂ t))
      (mirrorMap.contDiff.comp h₁) (mirrorMap.contDiff.comp h₂)
      (fun s => congrArg mirrorMap (hp₁ s)) (fun t => congrArg mirrorMap (hp₂ t))
      (fun s t he => hne s t (by
        rw [← mirrorMap_mirrorMap (c₁ s), he, mirrorMap_mirrorMap]))
    simp only [ContinuousLinearMap.comp_apply, mirrorMap_mirrorMap] at e
    rw [e, Real.sign_of_neg h, neg_one_mul]
    simp only [mirrorMap_apply]
    exact linkingIntegral_mirror c₁ c₂
  · rw [linkingIntegral_comp_linearMap_of_det_pos h h₁ h₂ hp₁ hp₂ hne, Real.sign_of_pos h,
      one_mul]

/-- **An embedded ball.**  A smooth map that is injective on a ball about the origin multiplies
the linking integral of curves in that ball by the sign of the Jacobian at the origin. -/
theorem linkingIntegral_comp_of_injOn_ball {Ψ : E3 → E3} (hΨ : ContDiff ℝ ∞ Ψ) {ρ : ℝ}
    (hinj : InjOn Ψ (ball 0 ρ)) (hdet : (fderiv ℝ Ψ 0).det ≠ 0)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) (hne : ∀ s t, c₁ s ≠ c₂ t)
    (hb₁ : ∀ s, c₁ s ∈ ball 0 ρ) (hb₂ : ∀ t, c₂ t ∈ ball 0 ρ) :
    linkingIntegral (fun s => Ψ (c₁ s)) (fun t => Ψ (c₂ t)) =
      Real.sign (fderiv ℝ Ψ 0).det * linkingIntegral c₁ c₂ := by
  set f : E3 → E3 := fun x => Ψ x - Ψ 0 with hf
  have hfs : ContDiff ℝ ∞ f := hΨ.sub contDiff_const
  have hfd : fderiv ℝ f 0 = fderiv ℝ Ψ 0 := fderiv_sub_const (Ψ 0)
  set Φ : ℝ → E3 → E3 := fun u x => Hadamard.meanFDeriv f (Real.smoothTransition u • x) x with hΦ
  have hm : ContDiff ℝ 2 fun q : ℝ × E3 => Φ q.1 q.2 :=
    ((((Hadamard.contDiff_meanFDeriv hfs).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_snd))).clm_apply
        contDiff_snd).of_le ENat.LEInfty.out
  have hdis : ∀ u, ∀ x ∈ ball (0 : E3) ρ, ∀ y ∈ ball (0 : E3) ρ, Φ u x = Φ u y → x = y := by
    intro u x hx y hy h
    rcases (Real.smoothTransition.nonneg u).lt_or_eq with hu | hu
    · have hsc : ∀ z : E3, Real.smoothTransition u • Φ u z =
          Ψ (Real.smoothTransition u • z) - Ψ 0 := fun z => by
        rw [hΦ, ← map_smul, Hadamard.meanFDeriv_apply hfs]
        simp only [hf, sub_self, sub_zero]
      have hmem : ∀ z ∈ ball (0 : E3) ρ, Real.smoothTransition u • z ∈ ball (0 : E3) ρ := by
        intro z hz
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hu.le]
        rw [mem_ball_zero_iff] at hz
        nlinarith [norm_nonneg z, Real.smoothTransition.le_one u]
      have e := hinj (hmem x hx) (hmem y hy) (by
        have e' := congrArg (fun z : E3 => Real.smoothTransition u • z) h
        rw [hsc x, hsc y] at e'
        exact sub_left_injective e')
      exact smul_right_injective E3 hu.ne' e
    · simp only [hΦ, ← hu, zero_smul, Hadamard.meanFDeriv_zero, hfd] at h
      exact sub_eq_zero.1 (ContinuousLinearMap.eq_zero_of_det_ne_zero hdet
        (by rw [map_sub, h, sub_self]))
  clear_value Φ
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun u s => Φ u (c₁ s))
    (g₂ := fun u t => Φ u (c₂ t)) (hm.comp (contDiff_fst.prodMk (h₁.comp contDiff_snd)))
    (hm.comp (contDiff_fst.prodMk (h₂.comp contDiff_snd)))
    (fun u s => congrArg (Φ u) (hp₁ s)) (fun u t => congrArg (Φ u) (hp₂ t))
    (fun u s t h => hne s t (hdis u _ (hb₁ s) _ (hb₂ t) h)) 1 0
  have hone : ∀ z, Φ 1 z = Ψ z + -Ψ 0 := fun z => by
    simp only [hΦ, Real.smoothTransition.one, one_smul, Hadamard.meanFDeriv_apply hfs]
    simp only [hf, sub_self, sub_zero]
    rw [sub_eq_add_neg]
  have hzero : ∀ z, Φ 0 z = fderiv ℝ Ψ 0 z := fun z => by
    simp only [hΦ, Real.smoothTransition.zero, zero_smul, Hadamard.meanFDeriv_zero, hfd]
  simp only [hone, hzero] at key
  rw [linkingIntegral_add_const] at key
  rw [key]
  exact linkingIntegral_comp_linearMap hdet h₁ h₂ hp₁ hp₂ hne

end Knot.GordonLitherland
