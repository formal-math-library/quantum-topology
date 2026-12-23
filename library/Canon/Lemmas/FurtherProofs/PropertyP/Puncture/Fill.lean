/-
Connection forms on a punctured ball which are small in a gauge on a shell about the puncture extend
over the puncture.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Shell

/-!
# Filling a puncture

Let a connection form be defined off a small ball about the origin and small in a gauge on a shell
about it.  The gauge extends radially to the complement of the origin, and the transform of the
form, cut off on the shell, is a form on the whole space.

## Main definitions

* `FurtherProofs.PropertyP.filledForm χ v A`: the form `A` in the gauge `v`, cut off by `χ`.
* `FurtherProofs.PropertyP.fillingError χ v A w w'`: the error of its curvature.

## Main results

* `FurtherProofs.PropertyP.exists_radial_extension`: gauges on the shell extend.
* `FurtherProofs.PropertyP.exists_filling_of_gauges`: the form which fills the puncture, and its
  curvature.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Quaternion Topology

noncomputable section

namespace FurtherProofs.PropertyP

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedDivisionRing 𝔸] [NormedAlgebra ℝ 𝔸] {a : E → E →L[ℝ] 𝔸} {χ : E → ℝ} {x : E}

/-- **The curvature of a form which is cut off.** -/
theorem formCurvature_smul (hχ : DifferentiableAt ℝ χ x) (ha : DifferentiableAt ℝ a x) (v w : E) :
    Local.formCurvature (fun y => χ y • a y) x v w = χ x • Local.formCurvature a x v w +
      (fderiv ℝ χ x v • a x w - fderiv ℝ χ x w • a x v) + (χ x ^ 2 - χ x) • ⁅a x v, a x w⁆ := by
  simp only [Local.formCurvature, fderiv_fun_smul hχ ha, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Ring.lie_def, smul_mul_smul_comm]
  match_scalars <;> ring

end Curvature

/-- **Gauges on the shell extend** radially to the complement of the origin. -/
theorem exists_radial_extension {v₀ : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    (hv₀ : ContDiffOn ℝ ∞ v₀ thinShell) (h1 : ∀ x ∈ thinShell, ‖v₀ x‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], (∀ x ≠ 0, ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1) ∧
      ∀ x, 7 / 48 < ‖x‖ → ‖x‖ < 9 / 48 → v =ᶠ[𝓝 x] v₀ := by
  let β : ContDiffBump (1 / 6 : ℝ) := ⟨1 / 48, 1 / 32, by norm_num, by norm_num⟩
  set θ : ℝ → ℝ := fun s => 1 / 6 + β s * (s - 1 / 6) with hθ
  have hθs : ContDiff ℝ ∞ θ := contDiff_const.add (β.contDiff.mul (contDiff_id.sub contDiff_const))
  have hθm (s) : |θ s - 1 / 6| ≤ 1 / 32 := by
    rw [hθ, add_sub_cancel_left, abs_mul, abs_of_nonneg β.nonneg]
    rcases le_or_gt (1 / 32 : ℝ) |s - 1 / 6| with h | h
    · rw [β.zero_of_le_dist (by simpa [Real.dist_eq, β] using h), zero_mul]
      norm_num
    · exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans h.le
  set ρ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x => (θ ‖x‖ / ‖x‖) • x with hρ
  have hρn (x) (hx : x ≠ 0) : ρ x ∈ thinShell := by
    have h2 := abs_le.1 (hθm ‖x‖)
    have h3 : ‖ρ x‖ = θ ‖x‖ := by
      rw [hρ, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx), abs_of_nonneg (by linarith)]
    constructor <;> rw [h3] <;> linarith
  have hρs (x) (hx : x ≠ 0) : ContDiffAt ℝ ∞ ρ x := by
    have h2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖) x := contDiffAt_norm ℝ hx
    exact ((hθs.contDiffAt.comp x h2).div h2 (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
  refine ⟨v₀ ∘ ρ, fun x hx => ⟨?_, h1 _ (hρn x hx)⟩, fun x h2 h3 => ?_⟩
  · exact (hv₀.contDiffAt (isOpen_thinShell.mem_nhds (hρn x hx))).comp x (hρs x hx)
  · have h4 : ∀ᶠ y in 𝓝 x, 7 / 48 < ‖y‖ ∧ ‖y‖ < 9 / 48 :=
      (continuous_norm.continuousAt.eventually_const_lt h2).and
        (continuous_norm.continuousAt.eventually_lt_const h3)
    filter_upwards [h4] with y hy
    have h5 : β ‖y‖ = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      simp only [β]
      constructor <;> linarith [hy.1, hy.2])
    have h6 : ‖y‖ ≠ 0 := by linarith [hy.1]
    simp only [Function.comp_apply, hρ, hθ, h5, one_mul, add_sub_cancel, div_self h6, one_smul]

theorem re_gaugeForm {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} {x : EuclideanSpace ℝ (Fin 4)}
    (hA : ∀ w, (A x w).re = 0) (hu : DifferentiableAt ℝ u x) (h1 : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    (w : EuclideanSpace ℝ (Fin 4)) : (Local.gaugeForm u A x w).re = 0 := by
  have h := inner_leftCovDeriv_self hA hu h1 w
  have h2 : (u x)⁻¹ = star (u x) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1.self_of_nhds]
    simp
  rw [Local.gaugeForm_apply, mul_assoc, ← mul_add, add_comm, ← leftCovDeriv_apply, h2]
  rw [Quaternion.inner_def] at h
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] at h ⊢
  linarith

/-- The five balls do not come near the origin. -/
theorem norm_of_mem_vertexBall {i : Option (Fin 4)} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ vertexBall i) : x ∈ ball 0 2 ∧ 1 / 1000 < ‖x‖ := by
  have h1 := mem_ball.1 hx
  have h2 := norm_vertex i
  rw [dist_eq_norm] at h1
  have h3 := norm_sub_norm_le (vertex i) x
  have h4 := norm_sub_norm_le x (vertex i)
  rw [norm_sub_rev] at h3
  exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith⟩

/-- The size of the form `A` in the gauges `u i` on the five balls. -/
def vertexSize (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (u : Option (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i, (vertexBall i).indicator (fun x => ‖Local.gaugeForm (u i) A x‖) x

/-- `χ` is a smooth cut-off which is zero near the hole about `c` and one off the ball of
radius `r`. -/
structure IsHoleCutoff (c : EuclideanSpace ℝ (Fin 4)) (r : ℝ) (χ : EuclideanSpace ℝ (Fin 4) → ℝ) :
    Prop where
  contDiff : ContDiff ℝ ∞ χ
  mem_Icc (x : EuclideanSpace ℝ (Fin 4)) : χ x ∈ Icc 0 1
  eq_zero (x : EuclideanSpace ℝ (Fin 4)) : dist x c ≤ r / 2 → χ x = 0
  eq_one (x : EuclideanSpace ℝ (Fin 4)) : r ≤ dist x c → χ x = 1

/-- The form `A` in the gauge `v`, cut off by `χ`. -/
def filledForm (χ : EuclideanSpace ℝ (Fin 4) → ℝ) (v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ])
    (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
  χ x • Local.gaugeForm v A x

/-- The difference between the curvature of `filledForm χ v A` and the curvature of `A` in the gauge
`v`, cut off by `χ`. -/
def fillingError (χ : EuclideanSpace ℝ (Fin 4) → ℝ) (v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ])
    (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (w w' x : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] :=
  Local.formCurvature (filledForm χ v A) x w w' -
    χ x • ((v x)⁻¹ * Local.formCurvature A x w w' * v x)

set_option maxSynthPendingDepth 3 in
/-- **Filling a puncture** by a form which is small in gauges on the five balls. -/
theorem exists_filling_of_gauges : ∃ (C κ : ℝ) (χ : EuclideanSpace ℝ (Fin 4) → ℝ), 0 < C ∧ 0 < κ ∧
    IsHoleCutoff 0 (1 / 4) χ ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {W : Set (EuclideanSpace ℝ (Fin 4))}
      {u : Option (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} {K : ℝ}, ball 0 2 ⊆ W →
    (∀ x ∈ W, 1 / 1000 < ‖x‖ → ContDiffAt ℝ ∞ A x ∧ ∀ w, (A x w).re = 0) →
    0 ≤ K → K ≤ κ → (∀ i, IsMorreyGauge A (vertexBall i) K (u i)) →
    ∃ v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], (∀ x ≠ 0, ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1) ∧
      ∀ x ∈ W, (ContDiffAt ℝ ∞ (filledForm χ v A) x ∧ ∀ w, (filledForm χ v A x w).re = 0) ∧
        ∀ w w', ‖fillingError χ v A w w' x‖ ≤
          C * thinShell.indicator (fun x => K + vertexSize A u x + (K + vertexSize A u x) ^ 2) x *
            ‖w‖ * ‖w'‖ := by
  obtain ⟨C, κ, hC, hκ, hmain⟩ := exists_gauge_on_shell
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) :=
    ⟨15 / 96, 17 / 96, by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (b.contDiff.continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hin (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ < 15 / 96) : b =ᶠ[𝓝 x] 1 :=
    b.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 hx)
  have hout (x : EuclideanSpace ℝ (Fin 4)) (hx : 17 / 96 < ‖x‖) : b =ᶠ[𝓝 x] 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hx] with y hy
    exact b.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
  refine ⟨2 * M * C + 2 * C ^ 2, κ, fun x => 1 - b x, by positivity, hκ, ⟨contDiff_const.sub
    b.contDiff, fun x => ⟨sub_nonneg.2 b.le_one, sub_le_self _ b.nonneg⟩, fun x hx => ?_,
    fun x hx => ?_⟩, ?_⟩
  · rw [(hin x (by rw [dist_zero_right] at hx; linarith)).self_of_nhds, Pi.one_apply, sub_self]
  · rw [(hout x (by rw [dist_zero_right] at hx; linarith)).self_of_nhds, Pi.zero_apply, sub_zero]
  intro A W u K hW hA hK hKκ hu
  have hball {i} {x} (hx : x ∈ vertexBall i) := hA x (hW (norm_of_mem_vertexBall hx).1)
    (norm_of_mem_vertexBall hx).2
  obtain ⟨v₀, hv₀, hv₀1, hv₀D⟩ := hmain
    (fun i x hx => (hball hx).1.continuousAt.continuousWithinAt) (fun i x hx => (hball hx).2)
    hK hKκ hu
  obtain ⟨v, hv, hvv⟩ := exists_radial_extension hv₀ hv₀1
  refine ⟨v, hv, fun x hxW => ?_⟩
  set a := Local.gaugeForm v A with ha
  simp only [fillingError, show filledForm (fun x => 1 - b x) v A = fun x => (1 - b x) • a x from
    rfl, smul_apply]
  set S := vertexSize A u x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => by positivity) _
  have h0 (w w' : EuclideanSpace ℝ (Fin 4)) : 0 ≤ (2 * M * C + 2 * C ^ 2) * thinShell.indicator
      (fun x => K + vertexSize A u x + (K + vertexSize A u x) ^ 2) x * ‖w‖ * ‖w'‖ := by
    by_cases h : x ∈ thinShell
    · rw [indicator_of_mem h]
      positivity
    · rw [indicator_of_notMem h]
      simp
  rcases lt_or_ge ‖x‖ (15 / 96) with h | h
  · have h1 : (fun x => (1 - b x) • a x) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hin x h] with y hy
      rw [hy, Pi.one_apply, sub_self, zero_smul, Pi.zero_apply]
    refine ⟨⟨contDiffAt_const.congr_of_eventuallyEq h1, fun w => ?_⟩, fun w w' => ?_⟩
    · rw [(hin x h).self_of_nhds, Pi.one_apply, sub_self, zero_smul, Quaternion.re_zero]
    · rw [Local.formCurvature, h1.fderiv_eq, h1.eq_of_nhds, (hin x h).self_of_nhds]
      simpa [Ring.lie_def] using h0 w w'
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hAx := hA x hxW (by linarith)
  have hv0 : v x ≠ 0 := norm_pos_iff.1 (by rw [(hv x hx0).2]; exact one_pos)
  have hax : ContDiffAt ℝ ∞ a x :=
    Local.contDiffAt_gaugeForm ((hv x hx0).1.of_le (by simp)) hv0 hAx.1
  have hbx : ContDiffAt ℝ ∞ (fun x => 1 - b x) x := contDiffAt_const.sub b.contDiffAt
  have hre (w) : (a x w).re = 0 := re_gaugeForm hAx.2 ((hv x hx0).1.differentiableAt (by simp))
    ((isOpen_ne.eventually_mem hx0).mono fun y hy => (hv y hy).2) w
  refine ⟨⟨hbx.smul hax, fun w => by rw [Quaternion.re_smul, hre, smul_zero]⟩, fun w w' => ?_⟩
  rw [← Local.formCurvature_gaugeForm (mod_cast contDiffAt_infty.1 (hv x hx0).1 2) hv0
    (mod_cast contDiffAt_infty.1 hAx.1 1), formCurvature_smul (hbx.differentiableAt (by simp))
    (hax.differentiableAt (by simp)), add_assoc, add_sub_cancel_left]
  rcases lt_or_ge (17 / 96) ‖x‖ with h' | h'
  · have h1 : (fun x => 1 - b x) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hout x h'] with y hy
      rw [hy, Pi.zero_apply, sub_zero]
    rw [h1.fderiv_eq, h1.eq_of_nhds]
    simpa using h0 w w'
  have hxs : x ∈ thinShell := ⟨by linarith, by linarith⟩
  have hvx := hvv x (by linarith) (by linarith)
  have hsize : ‖a x‖ ≤ C * (K + S) := by
    rw [ha, norm_gaugeForm (hv x hx0).2, leftCovDeriv, hvx.fderiv_eq, hvx.eq_of_nhds]
    refine (hv₀D x hxs).trans_eq ?_
    rw [hS, vertexSize]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x ∈ vertexBall i
    · rw [indicator_of_mem hi, indicator_of_mem hi, norm_gaugeForm ((hu i).norm_eq_one x hi)]
    · rw [indicator_of_notMem hi, indicator_of_notMem hi]
  have hb0 := b.nonneg (x := x)
  have hb1 := b.le_one (x := x)
  have hdb (w) : ‖fderiv ℝ (fun y => 1 - b y) x w‖ ≤ M * ‖w‖ := by
    rw [fderiv_const_sub, neg_apply, norm_neg]
    exact (fderiv ℝ b x).le_of_opNorm_le (hM x) w
  have haw (w) : ‖a x w‖ ≤ C * (K + S) * ‖w‖ := (a x).le_of_opNorm_le hsize w
  have hT : 0 ≤ C * (K + S) := by positivity
  have t2 : ‖fderiv ℝ (fun y => 1 - b y) x w • a x w' - fderiv ℝ (fun y => 1 - b y) x w' • a x w‖ ≤
      2 * M * (C * (K + S)) * ‖w‖ * ‖w'‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := mul_le_mul (hdb w) (haw w') (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hdb w') (haw w) (norm_nonneg _) (by positivity)
    linarith
  have t3 : ‖((1 - b x) ^ 2 - (1 - b x)) • ⁅a x w, a x w'⁆‖ ≤
      2 * (C * (K + S)) ^ 2 * ‖w‖ * ‖w'‖ := by
    rw [norm_smul, Ring.lie_def]
    have h1 := mul_le_mul (haw w) (haw w') (norm_nonneg _) (by positivity)
    have h2 : ‖a x w * a x w' - a x w' * a x w‖ ≤ 2 * (‖a x w‖ * ‖a x w'‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      linarith
    have h3 : ‖(1 - b x) ^ 2 - (1 - b x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    refine (mul_le_of_le_one_left (norm_nonneg _) h3).trans (h2.trans ?_)
    linarith
  refine (norm_add_le _ _).trans ((add_le_add t2 t3).trans ?_)
  rw [indicator_of_mem hxs, ← hS]
  have hww : 0 ≤ ‖w‖ * ‖w'‖ := by positivity
  have hKS : 0 ≤ K + S := by positivity
  have h1 : 0 ≤ 2 * M * C * (K + S) ^ 2 + 2 * C ^ 2 * (K + S) := by positivity
  have h2 := mul_nonneg h1 hww
  linarith

end FurtherProofs.PropertyP
