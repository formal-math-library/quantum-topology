/-
The capped shell is carried to the small two-sphere by a diffeomorphism of the unit ball.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.ShellProfile
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The capped shell is the small sphere

The capped shell is star-shaped in the hyperplane `x₂ = 0` seen from `eye`.  Pushing along the
rays and turning the hyperplane gives a diffeomorphism of four-space which preserves the unit
ball, is linear on the unit sphere and carries the capped shell onto the small two-sphere.

## Main results

* `Lasagna.CapChart.exists_diffeomorph_cappedShell`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter

noncomputable section

namespace Lasagna.CapChart

/-- Pushing along the rays from `eye` until time `s`. -/
def rayPush (s : ℝ) (y : E4) : E4 :=
  (1 - s) • y + (s * ((1 + shellEq y) / (2 * ‖y - eye‖))) • (y - eye)

/-- The domain of the push. -/
def pushDomain : Set E4 := {y | y ≠ eye ∧ -1 < shellEq y}

theorem isOpen_pushDomain : IsOpen pushDomain :=
  isOpen_ne.inter (isOpen_lt continuous_const continuous_shellEq)

theorem cappedShell_subset_pushDomain : cappedShell ⊆ pushDomain := fun _ hy =>
  ⟨fun h => eye_notMem (h ▸ hy), by rw [hy.2.1]; norm_num⟩

theorem contDiffOn_rayPush : ContDiffOn ℝ ∞ (uncurry rayPush) (univ ×ˢ pushDomain) := by
  rintro ⟨s, y⟩ ⟨-, hy, -⟩
  have hG : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => shellEq z.2) (s, y) :=
    ContDiffAt.comp (g := shellEq) (s, y) (contDiffAt_shellEq y) contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => ‖z.2 - eye‖) (s, y) :=
    (contDiffAt_snd.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hy)
  have hn : 2 * ‖y - eye‖ ≠ 0 := mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => (1 + shellEq z.2) / (2 * ‖z.2 - eye‖)) (s, y) :=
    (contDiffAt_const.add hG).div (contDiffAt_const.mul hd) hn
  exact (((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd).add
    ((contDiffAt_fst.mul h2).smul (contDiffAt_snd.sub contDiffAt_const))).contDiffWithinAt

theorem rayPush_zero (y : E4) : rayPush 0 y = y := by simp [rayPush]

theorem rayPush_two (s : ℝ) (y : E4) :
    rayPush s y 2 = ((1 - s) + s * ((1 + shellEq y) / (2 * ‖y - eye‖))) * y 2 := by
  simp [rayPush, eye]
  ring

theorem rayPush_of_mem (s : ℝ) {y : E4} (hy : y ∈ cappedShell) :
    rayPush s y = (1 - s) • eye + ((1 - s) + s / (2 * ‖y - eye‖)) • (y - eye) := by
  rw [rayPush, hy.2.1, add_zero, show s * (1 / (2 * ‖y - eye‖)) = s / (2 * ‖y - eye‖) by ring]
  module

/-- The radial coefficient is positive. -/
theorem push_coefficient_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : E4} (hy : y ∈ pushDomain) :
    0 < (1 - s) + s * ((1 + shellEq y) / (2 * ‖y - eye‖)) := by
  have hpos : 0 < (1 + shellEq y) / (2 * ‖y - eye‖) :=
    div_pos (by linarith [hy.2]) (mul_pos two_pos (norm_pos_iff.2 (sub_ne_zero.2 hy.1)))
  rcases eq_or_lt_of_le hs.2 with rfl | h
  · linarith
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hs.1 hpos.le)

theorem injOn_rayPush {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : InjOn (rayPush s) cappedShell := by
  intro y hy y' hy' h
  rw [rayPush_of_mem s hy, rayPush_of_mem s hy', add_right_inj] at h
  have hc : ∀ z ∈ cappedShell, 0 < (1 - s) + s / (2 * ‖z - eye‖) := fun z hz => by
    have := push_coefficient_pos hs (cappedShell_subset_pushDomain hz)
    rwa [hz.2.1, add_zero, mul_one_div] at this
  set a := (1 - s) + s / (2 * ‖y - eye‖)
  set b := (1 - s) + s / (2 * ‖y' - eye‖)
  refine (eq_of_same_ray hy hy' (div_pos (hc y hy) (hc y' hy')) ?_).symm
  rw [div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ (hc y' hy').ne', one_smul]

theorem bijective_fderiv_rayPush {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : E4}
    (hy : y ∈ cappedShell) : Bijective (fderiv ℝ (rayPush s) y) := by
  have hne : y - eye ≠ 0 := sub_ne_zero.2 fun h => eye_notMem (h ▸ hy)
  have hm : 0 < ‖y - eye‖ := norm_pos_iff.2 hne
  suffices hinj : Injective (fderiv ℝ (rayPush s) y) from
    ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (rayPush s) y : E4 →ₗ[ℝ] E4)) hinj⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hG : HasFDerivAt shellEq (fderiv ℝ shellEq y) y :=
    ((contDiffAt_shellEq y).differentiableAt (by simp)).hasFDerivAt
  set g := fderiv ℝ shellEq y v with hg
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hgd : HasDerivAt (fun t : ℝ => shellEq (y + t • v)) g 0 :=
    hG.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hnd : HasDerivAt (fun t : ℝ => ‖y + t • v - eye‖)
      (inner ℝ (y - eye) v / ‖y - eye‖) 0 := by
    have h2 := ((hl.sub_const eye).norm_sq).sqrt (by simpa using hne)
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (Real.sqrt_sq (norm_nonneg _)).symm)
    simp only [zero_smul, add_zero]
    rw [Real.sqrt_sq (norm_nonneg _)]
    field_simp
  have hcd := (hgd.const_add 1).fun_div (hnd.const_mul 2) (by simpa using hne)
  have hF : HasDerivAt (fun t : ℝ => rayPush s (y + t • v))
      ((1 - s) • v + ((s * (1 / (2 * ‖y - eye‖))) • v +
        (s * ((g * (2 * ‖y - eye‖) - 1 * (2 * (inner ℝ (y - eye) v / ‖y - eye‖))) /
          (2 * ‖y - eye‖) ^ 2)) • (y - eye))) 0 := by
    have h := (hl.const_smul (1 - s)).fun_add ((hcd.const_mul s).fun_smul (hl.sub_const eye))
    simpa [rayPush, hy.2.1] using h
  have hF' : HasDerivAt (fun t : ℝ => rayPush s (y + t • v)) (fderiv ℝ (rayPush s) y v) 0 := by
    have hd : DifferentiableAt ℝ (rayPush s) y :=
      ((contDiffOn_rayPush.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z hz => ⟨mem_univ s, hz⟩)).contDiffAt (isOpen_pushDomain.mem_nhds
          (cappedShell_subset_pushDomain hy))).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have e := hF'.unique hF
  rw [hv] at e
  set m := ‖y - eye‖
  set A := (1 - s) + s * (1 / (2 * m)) with hA
  set B := s * ((g * (2 * m) - 1 * (2 * (inner ℝ (y - eye) v / m))) / (2 * m) ^ 2) with hB
  have hApos : 0 < A := by
    have := push_coefficient_pos hs (cappedShell_subset_pushDomain hy)
    rwa [hy.2.1, add_zero] at this
  have e' : A • v + B • (y - eye) = 0 := by
    rw [e, hA]
    module
  obtain ⟨k, rfl⟩ : ∃ k : ℝ, v = k • (y - eye) := ⟨-B / A, by
    rw [div_eq_inv_mul, ← smul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left e', smul_smul,
      inv_mul_cancel₀ hApos.ne', one_smul]⟩
  have hin : inner ℝ (y - eye) (k • (y - eye)) = k * m ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hgk : g = k * fderiv ℝ shellEq y (y - eye) := by rw [hg, map_smul, smul_eq_mul]
  rw [smul_smul, ← add_smul, smul_eq_zero, or_iff_left hne, hA, hB, hin, hgk] at e'
  have e2 : k * ((1 - s) + s / (2 * m) * fderiv ℝ shellEq y (y - eye)) = 0 := by
    rw [← e']
    field_simp
    ring
  have hpos : 0 < (1 - s) + s / (2 * m) * fderiv ℝ shellEq y (y - eye) := by
    rcases eq_or_lt_of_le hs.2 with rfl | h
    · simpa using mul_pos (one_div_pos.2 (mul_pos two_pos hm)) (fderiv_shellEq_pos hy)
    · exact add_pos_of_pos_of_nonneg (by linarith)
        (mul_nonneg (div_nonneg hs.1 (by positivity)) (fderiv_shellEq_pos hy).le)
  rw [(mul_eq_zero.1 e2).resolve_right hpos.ne', zero_smul]

/-- The two-sphere of radius `1/2` in the hyperplane `x₂ = 0`. -/
def sideSphere : Set E4 := {x | ‖x‖ = 1 / 2 ∧ x 2 = 0}

theorem rayPush_image : rayPush 1 '' cappedShell = sideSphere := by
  refine subset_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hm : 0 < ‖y - eye‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => eye_notMem (h ▸ hy))
    refine ⟨?_, by rw [rayPush_two, hy.1, mul_zero]⟩
    rw [rayPush_of_mem 1 hy, sub_self, zero_smul, zero_add, zero_add, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  · obtain ⟨hxn, hx2⟩ := hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hxn
    obtain ⟨l, hl, hmem⟩ := exists_on_ray hx0 hx2
    refine ⟨_, hmem, ?_⟩
    rw [rayPush_of_mem 1 hmem, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl,
      hxn, sub_self, zero_smul, zero_add, zero_add, smul_smul]
    rw [show 1 / (2 * (l * (1 / 2))) * l = 1 by field_simp, one_smul]

/-- The turn of the last two coordinates. -/
def sideTurn : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearEquiv.isometryOfInner
    { toFun := fun x => !₂[x 0, x 1, -x 3, x 2]
      invFun := fun x => !₂[x 0, x 1, x 3, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }
    fun x y => by
      simp [PiLp.inner_apply, Fin.sum_univ_four]
      ring

theorem sideTurn_apply (x : E4) : sideTurn x = !₂[x 0, x 1, -x 3, x 2] := rfl

theorem sideTurn_mem_smallSphere (x : E4) : sideTurn x ∈ smallSphere ↔ x ∈ sideSphere := by
  simp only [smallSphere, sideSphere, mem_ofPred_eq, LinearIsometryEquiv.norm_map]
  simp [sideTurn_apply]

theorem det_sideTurn_pos : 0 < LinearMap.det (sideTurn.toLinearEquiv : E4 →ₗ[ℝ] E4) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  simp [-LinearMap.det_toMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    LinearMap.toMatrix_apply, sideTurn_apply, Fin.succAbove]

/-- **The capped shell is carried to the small sphere** by a diffeomorphism of the unit ball. -/
theorem exists_diffeomorph_cappedShell :
    ∃ (U : E4 ≃ₗᵢ[ℝ] E4) (Ψ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4),
      0 < LinearMap.det (U.toLinearEquiv : E4 →ₗ[ℝ] E4) ∧
      Ψ '' closedBall 0 1 = closedBall 0 1 ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Ψ ∧
      (∀ p ∈ sphere (0 : E4) 1, Ψ p = U p) ∧ ∀ x, Ψ x ∈ smallSphere ↔ x ∈ cappedShell := by
  obtain ⟨Θ, τ, hΘ, -, -, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (V := ∅) isCompact_cappedShell
      isOpen_pushDomain cappedShell_subset_pushDomain contDiffOn_rayPush
      (fun y _ => rayPush_zero y) (isOpen_ball (x := (0 : E4)) (ε := 1)) isOpen_empty
      (fun s y hy => hy.1.elim) (fun s hs => injOn_rayPush hs)
      (fun s hs y hy => bijective_fderiv_rayPush hs hy) fun s hs y hy => Or.inl (by
        rw [mem_ball_zero_iff, rayPush, hy.2.1, add_zero]
        have hm : 0 < ‖y - eye‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => eye_notMem (h ▸ hy))
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg (mul_nonneg hs.1 (by positivity)),
          mul_assoc, show 1 / (2 * ‖y - eye‖) * ‖y - eye‖ = 1 / 2 by field_simp]
        nlinarith [norm_le_of_mem hy, hs.1, hs.2])
  have h1 : ∀ y ∈ cappedShell, Θ 1 y = rayPush 1 y := fun y hy => by
    rw [hag.self_of_nhdsSet y hy 1, hτ1]
  have hS : ∀ x, Θ 1 x ∈ sideSphere ↔ x ∈ cappedShell := fun x => by
    rw [← rayPush_image, ← image_congr h1, (hΘ.bijective 1).1.mem_set_image]
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := contMDiff_iff_contDiff.2 (hΘ.contDiff 1)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hΘ'.contDiff 1) }
  have hout : ∀ x : E4, x ∉ ball (0 : E4) 1 → f x = x := fun x hx => hΘ.eq_of_notMem 1 hx
  let L : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 := sideTurn.toContinuousLinearEquiv.toDiffeomorph
  refine ⟨sideTurn, f.trans L, det_sideTurn_pos, ?_, ?_, fun p hp => ?_, fun x =>
    (sideTurn_mem_smallSphere _).trans (hS x)⟩
  · show (sideTurn ∘ Θ 1) '' _ = _
    rw [image_comp, show Θ 1 '' closedBall (0 : E4) 1 = closedBall 0 1 from ?_,
      sideTurn.image_closedBall, map_zero]
    refine subset_antisymm ?_ fun x hx => ⟨Θ' 1 x, ?_, (hinv 1 x).2⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hne
      have h := hout (Θ 1 x) fun h => hne (ball_subset_closedBall h)
      exact hne (by rw [(hΘ.bijective 1).1 h]; exact hx)
    · by_contra hne
      have h := hΘ.eq_of_notMem 1 (x := Θ' 1 x) fun h => hne (ball_subset_closedBall h)
      rw [(hinv 1 x).2] at h
      exact hne (h ▸ hx)
  · intro x
    have hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f :=
      Manifold.Orientation.preserves_diffeomorph_of_eq_off (by simp) _ f
        (D := univ) (C := closedBall 0 1) isPreconnected_univ isClosed_closedBall (subset_univ _)
        (fun x hx => hout x fun h => hx (ball_subset_closedBall h))
        (x₀ := EuclideanSpace.single (0 : Fin 4) (2 : ℝ)) (mem_univ _) (by simp)
    have h1 := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 (hf x)
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    refine lt_of_lt_of_eq ?_ (Manifold.Orientation.basisFun_det_apply_single
      (fderiv ℝ (f.trans L) x : E4 →ₗ[ℝ] E4)).symm
    have h2 := h1.trans_eq (Manifold.Orientation.basisFun_det_apply_single
      (fderiv ℝ f x : E4 →ₗ[ℝ] E4))
    have hL : DifferentiableAt ℝ L (f x) :=
      sideTurn.toContinuousLinearEquiv.differentiableAt
    rw [show ⇑(f.trans L) = L ∘ f from rfl,
      fderiv_comp x hL ((f.contMDiff_toFun.contDiff.differentiable (by simp)) x),
      show fderiv ℝ L (f x) = fderiv ℝ sideTurn.toContinuousLinearEquiv (f x) from rfl,
      ContinuousLinearEquiv.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos det_sideTurn_pos h2
  · show sideTurn (Θ 1 p) = _
    rw [show Θ 1 p = p from hout p fun h => by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hp] at h
      exact lt_irrefl _ h]

end Lasagna.CapChart

end
