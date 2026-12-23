/-
One-forms on three-space that are vertical: the third axis lies in the kernel of their differential.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FurtherProofs.TautFoliation.Transitive.Push

/-!
# Vertical forms on three-space

A one-form on three-space agrees along the vertical axis with a one-form whose exterior derivative
is horizontal and does not depend on the height.  It also agrees with such a form at a single
point.

## Main definitions

* `FurtherProofs.TautFoliation.flat`: the projection to the horizontal plane.

## Main results

* `FurtherProofs.TautFoliation.exists_verticalForm`: the form for the axis;
* `FurtherProofs.TautFoliation.exists_verticalForm_at`: the form for a point.
-/

open Set
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The projection of three-space to the horizontal plane. -/
def flat : Space3 →L[ℝ] Space3 :=
  ContinuousLinearMap.id ℝ Space3 -
    (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)

theorem flat_apply (y : Space3) : flat y = y - y 2 • EuclideanSpace.single 2 1 := rfl

theorem flat_vertical : flat (EuclideanSpace.single 2 1) = 0 := by
  simp [flat_apply]

theorem flat_add_smul (y : Space3) (t : ℝ) : flat (y + t • EuclideanSpace.single 2 1) = flat y := by
  rw [map_add, map_smul, flat_vertical, smul_zero, add_zero]

/-- A smooth function on three-space has a primitive in the vertical direction. -/
theorem exists_verticalPrimitive {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ G : Space3 → ℝ, ContDiff ℝ ∞ G ∧ ∀ y, fderiv ℝ G y (EuclideanSpace.single 2 1) = f y := by
  set e : Space3 := EuclideanSpace.single 2 1 with he
  let G : Space3 → ℝ := fun y => y 2 * ∫ s in (0 : ℝ)..1, f (flat y + (y 2 * s) • e)
  have hp : ContDiff ℝ ∞ fun y : Space3 => y 2 := by fun_prop
  have hG : ContDiff ℝ ∞ G := by
    refine hp.mul (contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ
      (f := fun p : Space3 × ℝ => f (flat p.1 + (p.1 2 * p.2) • e)) (ContDiff.contDiffOn ?_)))
    exact hf.comp ((flat.contDiff.comp contDiff_fst).add
      (((hp.comp contDiff_fst).mul contDiff_snd).smul contDiff_const))
  have h1 : ∀ y, G y = ∫ s in (0 : ℝ)..y 2, f (flat y + s • e) := fun y => by
    have := intervalIntegral.smul_integral_comp_mul_left (fun s => f (flat y + s • e)) (y 2)
      (a := 0) (b := 1)
    rwa [mul_zero, mul_one, smul_eq_mul] at this
  refine ⟨G, hG, fun y => ?_⟩
  have h2 : HasDerivAt (fun t : ℝ => G (y + t • e)) (fderiv ℝ G y e) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    exact (hG.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 h3 (by simp)
  have h3 : (fun t : ℝ => G (y + t • e)) =
      fun t => ∫ s in (0 : ℝ)..y 2 + t, f (flat y + s • e) := by
    funext t
    rw [h1, flat_add_smul]
    simp [he]
  have hc : Continuous fun s : ℝ => f (flat y + s • e) := hf.continuous.comp (by fun_prop)
  have h4 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..y 2 + t, f (flat y + s • e)) (f y) 0 := by
    have h5 := (hc.integral_hasStrictDerivAt 0 (y 2)).hasDerivAt
    rw [flat_apply, sub_add_cancel, ← flat_apply, ← add_zero (y 2)] at h5
    exact h5.comp_const_add (y 2) 0
  rw [h3] at h2
  exact h2.unique h4

/-- The exterior derivative of a one-form on three-space in terms of its linear forms. -/
theorem extDeriv_apply_toLinear {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} (y u v : Space3) :
    extDeriv a y ![u, v] = fderiv ℝ (fun w => toLinear (a w)) y u v -
      fderiv ℝ (fun w => toLinear (a w)) y v u := by
  rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ,
    show (fun w => toLinear (a w)) = toLinear ∘ a from rfl, toLinear.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, toLinear_apply]

/-- A one-form on three-space agrees along the vertical axis with one whose exterior derivative is
horizontal and does not depend on the height. -/
theorem exists_verticalForm {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a) :
    ∃ m : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ ∞ m ∧
      (∀ y u v, extDeriv m y ![u, v] = extDeriv a (flat y) ![flat u, flat v]) ∧
      (∀ t : ℝ, m (t • EuclideanSpace.single 2 1) = a (t • EuclideanSpace.single 2 1)) ∧
      ∀ y, m y ![EuclideanSpace.single 2 1] = a y ![EuclideanSpace.single 2 1] +
        extDeriv a (y 2 • EuclideanSpace.single 2 1) ![EuclideanSpace.single 2 1, flat y] := by
  set e : Space3 := EuclideanSpace.single 2 1 with he
  have hA : ContDiff ℝ ∞ fun y => toLinear (a y) := toLinear.contDiff.comp ha
  obtain ⟨G, hG, hGe⟩ := exists_verticalPrimitive (hA.clm_apply contDiff_const (g := fun _ => e))
  have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  obtain ⟨A, hAd⟩ : ∃ A : Space3 → Space3 →L[ℝ] ℝ, A = fun y => toLinear (a y) - fderiv ℝ G y :=
    ⟨_, rfl⟩
  have hAs : ContDiff ℝ ∞ A := hAd ▸ hA.sub hG'
  have hAe : ∀ y, A y e = 0 := fun y => by
    rw [hAd, _root_.sub_apply, hGe, sub_self]
  have hsymm : ∀ {F : Space3 → ℝ}, ContDiff ℝ ∞ F → ∀ y u v,
      fderiv ℝ (fderiv ℝ F) y u v = fderiv ℝ (fderiv ℝ F) y v u := fun hF y u v =>
    hF.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out) u v
  have hAa : ∀ y u v, fderiv ℝ A y u v - fderiv ℝ A y v u = extDeriv a y ![u, v] := fun y u v => by
    rw [extDeriv_apply_toLinear, hAd, fderiv_fun_sub (hA.differentiable (by simp) y)
      (hG'.differentiable (by simp) y)]
    simp only [_root_.sub_apply]
    rw [hsymm hG y u v]
    ring
  have hp : ContDiff ℝ ∞ fun y : Space3 => y 2 • e := by fun_prop
  let h : Space3 → ℝ := fun y => A (y 2 • e) (flat y) - A 0 (flat y)
  have hh : ContDiff ℝ ∞ h := ((hAs.comp hp).clm_apply flat.contDiff).sub
    (contDiff_const.clm_apply flat.contDiff)
  have hh' : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  have hhv : ∀ y v, fderiv ℝ h y v = v 2 * fderiv ℝ A (y 2 • e) e (flat y) + A (y 2 • e) (flat v) -
      A 0 (flat v) := fun y v => by
    have h1 : HasFDerivAt (fun y : Space3 => y 2 • e)
        ((EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight e) y :=
      ((EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight e).hasFDerivAt
    have h2 := (((hAs.differentiable (by simp) (y 2 • e)).hasFDerivAt.comp y h1).clm_apply
      flat.hasFDerivAt).sub ((hasFDerivAt_const (A 0) y).clm_apply flat.hasFDerivAt)
    rw [show fderiv ℝ h y = _ from h2.fderiv]
    simp
    ring
  let B : Space3 → Space3 →L[ℝ] ℝ := fun y => (A (flat y)).comp flat + fderiv ℝ h y + fderiv ℝ G y
  have hB1 : ContDiff ℝ ∞ fun y => (A (flat y)).comp flat :=
    (hAs.comp flat.contDiff).clm_comp contDiff_const
  have hB : ContDiff ℝ ∞ B := (hB1.add hh').add hG'
  have hBd : ∀ y u v, fderiv ℝ B y u v = fderiv ℝ A (flat y) (flat u) (flat v) +
      fderiv ℝ (fderiv ℝ h) y u v + fderiv ℝ (fderiv ℝ G) y u v := fun y u v => by
    have h1 := ((hAs.differentiable (by simp) (flat y)).hasFDerivAt.comp y
      flat.hasFDerivAt).clm_comp (hasFDerivAt_const flat y)
    have h2 := (h1.add (hh'.differentiable (by simp) y).hasFDerivAt).add
      (hG'.differentiable (by simp) y).hasFDerivAt
    rw [show fderiv ℝ B y = _ from h2.fderiv]
    simp
  refine ⟨fun y => toLinear.symm (B y), toLinear.symm.contDiff.comp hB, fun y u v => ?_,
    fun t => ?_, fun y => ?_⟩
  · rw [extDeriv_apply_toLinear]
    simp only [toLinear.apply_symm_apply]
    rw [← hAa, hBd, hBd, hsymm hh y u v, hsymm hG y u v]
    ring
  · refine toLinear.symm_apply_eq.2 (ContinuousLinearMap.ext fun v => ?_)
    have h1 : flat (t • e) = 0 := by rw [map_smul, flat_vertical, smul_zero]
    have h2 : (t • e) 2 = t := by simp [he]
    have h3 : A (t • e) (flat v) = toLinear (a (t • e)) v - fderiv ℝ G (t • e) v := by
      rw [flat_apply, map_sub, map_smul, hAe, smul_zero, sub_zero, hAd]
      rfl
    change A (flat (t • e)) (flat v) + fderiv ℝ h (t • e) v + fderiv ℝ G (t • e) v = _
    rw [hhv, h1, h2, map_zero, h3]
    ring
  · have h1 : ∀ y v, fderiv ℝ A y v e = 0 := fun y v => by
      have h2 := ((hAs.differentiable (by simp) y).hasFDerivAt.clm_apply (hasFDerivAt_const e y))
      have h3 : (fun y => A y e) = fun _ => 0 := funext hAe
      rw [h3] at h2
      have h4 := DFunLike.congr_fun (h2.unique (hasFDerivAt_const 0 y)) v
      simpa using h4
    have h2 : e 2 = 1 := by simp [he]
    rw [← hAa, h1, ← toLinear_apply, toLinear.apply_symm_apply]
    change A (flat y) (flat e) + fderiv ℝ h y e + fderiv ℝ G y e = _
    rw [hhv, hGe, flat_vertical, map_zero, map_zero, map_zero, toLinear_apply, h2]
    ring

/-- A one-form on three-space agrees at each point with a form that has a constant horizontal
exterior derivative. -/
theorem exists_verticalForm_at {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : ∃ C, ∀ p, ∃ m : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ ∞ m ∧
      (∀ y u v, extDeriv m y ![u, v] = extDeriv a p ![flat u, flat v]) ∧
        ∀ y, ‖m y - a y‖ ≤ C * ‖y - p‖ := by
  have hA : ContDiff ℝ ∞ fun y => toLinear (a y) := toLinear.contDiff.comp ha
  have hAc : HasCompactSupport fun y => toLinear (a y) := hc.comp_left (map_zero toLinear)
  obtain ⟨C, hC⟩ := (hA.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hAc.fderiv ℝ)
  obtain ⟨C', hC'⟩ := (ha.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  let s : (Space3 →L[ℝ] ℝ) →L[ℝ] Space3 [⋀^Fin 1]→L[ℝ] ℝ := toLinear.symm
  refine ⟨‖s‖ * (C * ‖flat‖ * ‖flat‖) + C', fun p => ?_⟩
  let B : Space3 →L[ℝ] Space3 →L[ℝ] ℝ := ((ContinuousLinearMap.compL ℝ Space3 Space3 ℝ).flip
    flat).comp ((fderiv ℝ (fun y => toLinear (a y)) p).comp flat)
  have hB : ∀ u v, B u v = fderiv ℝ (fun y => toLinear (a y)) p (flat u) (flat v) := fun _ _ => rfl
  have hm : ContDiff ℝ ∞ fun y => toLinear (a p) + B (y - p) :=
    contDiff_const.add (B.contDiff.comp (contDiff_id.sub contDiff_const))
  have hmd : ∀ y, fderiv ℝ (fun y => toLinear (a p) + B (y - p)) y = B := fun y =>
    ((B.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)).const_add _).fderiv
  refine ⟨fun y => toLinear.symm (toLinear (a p) + B (y - p)), toLinear.symm.contDiff.comp hm,
    fun y u v => ?_, fun y => ?_⟩
  · rw [extDeriv_apply_toLinear, extDeriv_apply_toLinear]
    simp only [toLinear.apply_symm_apply]
    rw [hmd, hB, hB]
  · have h1 : ‖a p - a y‖ ≤ C' * ‖y - p‖ := by
      rw [norm_sub_rev y p]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => ha.differentiable (by simp) z) (fun z _ => hC' z) (mem_univ y) (mem_univ p)
    have h2 : ‖B (y - p)‖ ≤ C * ‖flat‖ * ‖flat‖ * ‖y - p‖ := by
      calc ‖B (y - p)‖ ≤ ‖fderiv ℝ (fun y => toLinear (a y)) p (flat (y - p))‖ * ‖flat‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * (‖flat‖ * ‖y - p‖) * ‖flat‖ := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hC p) (flat.le_opNorm _)
              (norm_nonneg _) ((norm_nonneg _).trans (hC p)))
        _ = _ := by ring
    have h3 : toLinear.symm (toLinear (a p) + B (y - p)) - a y = s (B (y - p)) + (a p - a y) := by
      rw [map_add, toLinear.symm_apply_apply]
      change a p + s (B (y - p)) - a y = _
      abel
    rw [h3, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((s.le_opNorm _).trans ?_) h1)
    rw [mul_assoc ‖s‖]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

end FurtherProofs.TautFoliation
