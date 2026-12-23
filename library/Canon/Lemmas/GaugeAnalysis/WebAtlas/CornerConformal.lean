/-
The corner map is conformal on spheres, and so are its composites with Lorentz maps.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Mathlib.Analysis.Calculus.Deriv.Prod
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Rays

/-!
# The corner map is conformal on spheres

The corner map carries the tangent vectors of a sphere about the origin to vectors of the same
direction of stretching: it is a square across three axes.  The same is true after the radial
extension of a Lorentz map, so that every vertex of a web has a chart in normal coordinates.

## Main results

* `GaugeAnalysis.WebAtlas.isSquareAcross_radial_corner`
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- A future null vector in the direction of `corner x`. -/
def cornerNull (x : E3) : ℝ × E3 :=
  (cW x, pt (2 * cA x * cB x) (-8 * ‖x‖ * (x 0 * x 1 * x 2)) (cW x - 2 * cq x ^ 2))

theorem corner_eq_smul (x : E3) : corner x = (sq3 x / cW x) • (cornerNull x).2 := rfl

theorem norm_corner_eq_smul {x : E3} (hx : x ≠ 0) :
    (‖corner x‖, corner x) = (sq3 x / cW x) • cornerNull x := by
  refine Prod.ext ?_ rfl
  rw [norm_corner]
  exact (div_mul_cancel₀ _ (cW_pos hx).ne').symm

/-- The corner map after the radial extension of a linear map. -/
theorem radial_corner (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)) {x : E3} (hx : x ≠ 0) :
    radial L (corner x) = (sq3 x / (L (cornerNull x)).1) • (L (cornerNull x)).2 := by
  have h : sq3 x / cW x ≠ 0 := div_ne_zero (sq3_pos hx).ne' (cW_pos hx).ne'
  rw [radial, norm_corner_eq_smul hx, map_smul, Prod.smul_fst, Prod.smul_snd, smul_smul,
    norm_corner, smul_eq_mul]
  congr 1
  by_cases h0 : (L (cornerNull x)).1 = 0
  · simp [h0]
  · have := (cW_pos hx).ne'
    field_simp

/-- The quotient of a path of null vectors by their times moves with the Lorentz length of the
derivative. -/
theorem norm_sq_deriv_of_null {n : ℝ → ℝ × E3} {n' : ℝ × E3} {ρ : ℝ → ℝ}
    (hn : HasDerivAt n n' 0) (hρ : HasDerivAt ρ 0 0) (h0 : 0 < (n 0).1)
    (hnull : ∀ᶠ t in 𝓝 0, ‖(n t).2‖ = (n t).1) {q' : E3}
    (hq : HasDerivAt (fun t => (ρ t / (n t).1) • (n t).2) q' 0) :
    ‖q'‖ ^ 2 = (ρ 0 / (n 0).1) ^ 2 * lorentz n' n' := by
  have h1 : HasDerivAt (fun t => (n t).1) n'.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ E3).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hn
  have h2 : HasDerivAt (fun t => (n t).2) n'.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ E3).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hn
  have h3 : ⟪(n 0).2, n'.2⟫ = (n 0).1 * n'.1 := by
    have a := h2.norm_sq
    have b := h1.pow 2
    have e : (fun t => ‖(n t).2‖ ^ 2) =ᶠ[𝓝 0] fun t => (n t).1 ^ 2 := by
      filter_upwards [hnull] with t ht using by rw [ht]
    have := (a.congr_of_eventuallyEq e.symm).unique b
    simp at this
    linarith
  have h4 := ((hρ.div h1 h0.ne').smul h2).unique hq
  have h5 : ‖(n 0).2‖ = (n 0).1 := hnull.self_of_nhds
  rw [← h4, lorentz_apply, zero_mul, zero_sub, norm_add_sq_real, norm_smul, norm_smul,
    inner_smul_left, inner_smul_right, real_inner_comm, h3, h5, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  have := h0.ne'
  simp
  field_simp
  ring

/-- The null vector moves at a right angle to the radius with a Lorentz length that does not depend
on the direction. -/
theorem exists_hasDerivAt_cornerNull {v w : E3} (hv : v ≠ 0) (hvw : ⟪v, w⟫ = 0) :
    ∃ n', HasDerivAt (fun t : ℝ => cornerNull (v + t • w)) n' 0 ∧ lorentz n' n' =
      64 * (cq v * (v 0 ^ 2 + v 1 ^ 2) * (v 0 ^ 2 + v 2 ^ 2)) * ‖w‖ ^ 2 := by
  have hc (i : Fin 3) : HasDerivAt (fun t : ℝ => (v + t • w) i) (w i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (v i)
  have hm : HasDerivAt (fun t : ℝ => sq3 (v + t • w)) 0 0 := by
    refine ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).congr_deriv ?_
    simp [PiLp.inner_apply, Fin.sum_univ_three] at hvw ⊢
    linarith
  have hr : HasDerivAt (fun t : ℝ => ‖v + t • w‖) 0 0 := by
    have h1 := hm.sqrt (by simpa using (sq3_pos hv).ne')
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [← norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have hA : HasDerivAt (fun t : ℝ => cA (v + t • w)) (2 * v 0 * w 0) 0 :=
    (hm.add ((hc 0).pow 2)).congr_deriv (by simp)
  have hB : HasDerivAt (fun t : ℝ => cB (v + t • w)) (2 * v 1 * w 1 - 2 * v 2 * w 2) 0 :=
    (((hc 1).pow 2).sub ((hc 2).pow 2)).congr_deriv (by simp)
  have hq : HasDerivAt (fun t : ℝ => cq (v + t • w)) (2 * v 1 * w 1 + 2 * v 2 * w 2) 0 :=
    (((hc 1).pow 2).add ((hc 2).pow 2)).congr_deriv (by simp)
  have hW : HasDerivAt (fun t : ℝ => cW (v + t • w))
      (2 * cA v * (2 * v 0 * w 0) + 2 * cB v * (2 * v 1 * w 1 - 2 * v 2 * w 2)) 0 :=
    ((hA.pow 2).add (hB.pow 2)).congr_deriv (by simp)
  have hp : HasDerivAt (fun t : ℝ => -8 * ‖v + t • w‖ *
      ((v + t • w) 0 * (v + t • w) 1 * (v + t • w) 2))
      (-8 * ‖v‖ * (w 0 * v 1 * v 2 + v 0 * w 1 * v 2 + v 0 * v 1 * w 2)) 0 :=
    ((hr.const_mul (-8)).mul (((hc 0).mul (hc 1)).mul (hc 2))).congr_deriv (by
      simp only [Pi.mul_apply, zero_smul, add_zero]
      ring)
  have h2 : HasDerivAt (fun t : ℝ => (cornerNull (v + t • w)).2)
      (pt (2 * (2 * v 0 * w 0) * cB v + 2 * cA v * (2 * v 1 * w 1 - 2 * v 2 * w 2))
        (-8 * ‖v‖ * (w 0 * v 1 * v 2 + v 0 * w 1 * v 2 + v 0 * v 1 * w 2))
        (2 * cA v * (2 * v 0 * w 0) + 2 * cB v * (2 * v 1 * w 1 - 2 * v 2 * w 2) -
          2 * (2 * cq v * (2 * v 1 * w 1 + 2 * v 2 * w 2)))) 0 := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact ((hA.const_mul 2).mul hB).congr_deriv (by simp)
    · exact hp
    · exact (hW.sub ((hq.pow 2).const_mul 2)).congr_deriv (by simp)
  refine ⟨_, HasDerivAt.prodMk hW h2, ?_⟩
  have hv2 := (sq3_pos hv).ne'
  -- a vector at a right angle to `v` is a vector product with `v`
  obtain ⟨a, h0, h1, h2⟩ : ∃ a : E3, w 0 = v 1 * a 2 - v 2 * a 1 ∧ w 1 = v 2 * a 0 - v 0 * a 2 ∧
      w 2 = v 0 * a 1 - v 1 * a 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hvw
    refine ⟨(sq3 v)⁻¹ • pt (w 1 * v 2 - w 2 * v 1) (w 2 * v 0 - w 0 * v 2) (w 0 * v 1 - w 1 * v 0),
      ?_, ?_, ?_⟩ <;> simp <;> field_simp <;> simp only [sq3]
    · linear_combination (v 0) * hvw
    · linear_combination (v 1) * hvw
    · linear_combination (v 2) * hvw
  rw [lorentz_apply, norm_sq_eq w]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, pt_zero,
    pt_one, pt_two, h0, h1, h2, cA, cB, cq, sq3]
  have hn := norm_sq_eq v
  simp only [sq3] at hn
  linear_combination (64 * ((v 1 * a 2 - v 2 * a 1) * v 1 * v 2 + v 0 * (v 2 * a 0 - v 0 * a 2) *
    v 2 + v 0 * v 1 * (v 0 * a 1 - v 1 * a 0)) ^ 2) * hn

theorem corner_smul {r : ℝ} (hr : 0 ≤ r) (x : E3) : corner (r • x) = r ^ 2 • corner x := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [corner_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [corner_zero]
  have h1 : cW (r • x) = r ^ 4 * cW x := by simp [cW, cA, cB, sq3]; ring
  have hW := (cW_pos hx).ne'
  have h2 : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [corner, h1, h2, sq3, cA, cB, cq] <;> field_simp

theorem radial_smul (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)) {r : ℝ} (hr : 0 ≤ r) (x : E3) :
    radial L (r • x) = r • radial L x := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [radial]
  have e : ((‖r • x‖, r • x) : ℝ × E3) = r • (‖x‖, x) := by
    simp [norm_smul, abs_of_pos hr]
  rw [radial, e, map_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, radial, smul_smul, smul_smul, smul_eq_mul]
  by_cases h : (L (‖x‖, x)).1 = 0
  · simp [h]
  · congr 1
    field_simp

/-- The null vector of the corner map after a Lorentz map. -/
theorem map_cornerNull_pos {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}
    (h : ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) {x : E3}
    (hx : x ≠ 0) : 0 < (L (cornerNull x)).1 ∧ ‖(L (cornerNull x)).2‖ = (L (cornerNull x)).1 := by
  have hp : 0 < sq3 x / cW x := div_pos (sq3_pos hx) (cW_pos hx)
  obtain ⟨h1, h2⟩ := h (corner x) fun e => (sq3_pos hx).ne' (by rw [← norm_corner, e, norm_zero])
  rw [norm_corner_eq_smul hx, map_smul] at h1 h2
  rw [Prod.smul_fst, smul_eq_mul] at h1 h2
  rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at h2
  exact ⟨pos_of_mul_pos_right h1 hp.le, mul_left_cancel₀ hp.ne' h2⟩

/-- **Vertices in normal coordinates.**  The corner map, followed by the radial extension of a
Lorentz map, is a square across the three axes. -/
theorem isSquareAcross_radial_corner {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}
    (hL : ∀ a b, lorentz (L a) (L b) = lorentz a b)
    (h : ∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) :
    IsSquareAcross (Finset.univ : Finset (Fin 3)) fun x => radial L (corner x) := by
  have hs (r : ℝ) (v : E3) : stretch Finset.univ r v = r • v := coord_ext fun k => by simp [stretch]
  refine ⟨fun v => by simp [hs], fun r hr v => ?_, fun v => ?_, fun h => absurd h (by decide),
    fun _ v hv => ?_⟩
  · beta_reduce
    rw [hs, hs, corner_smul hr, radial_smul L (by positivity)]
  · rw [hs, zero_smul, sub_zero, sub_zero, norm_radial h, norm_corner, norm_sq_eq]
  · rw [hs, zero_smul] at hv
    have hc : corner v ≠ 0 := fun e => (sq3_pos hv.symm).ne' (by rw [← norm_corner, e, norm_zero])
    have hd : DifferentiableAt ℝ (fun x => radial L (corner x)) v :=
      (smoothNear_radial h hc).differentiableAt.comp v (smoothNear_corner hv.symm).differentiableAt
    refine ⟨hd, sq3 v / (L (cornerNull v)).1 *
      √(64 * (cq v * (v 0 ^ 2 + v 1 ^ 2) * (v 0 ^ 2 + v 2 ^ 2))), fun w _ hvw => ?_⟩
    obtain ⟨n', hn, hl⟩ := exists_hasDerivAt_cornerNull hv.symm hvw
    have hline : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hline0 : Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) := by
      simpa using hline.continuousAt.tendsto
    have hne : ∀ᶠ t : ℝ in 𝓝 0, v + t • w ≠ 0 := hline0.eventually_ne hv.symm
    have hn1 : HasDerivAt (fun t : ℝ => L (cornerNull (v + t • w))) (L n') 0 :=
      (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hn
    have hρ : HasDerivAt (fun t : ℝ => sq3 (v + t • w)) 0 0 := by
      have h1 := hline.norm_sq
      simp only [zero_smul, add_zero, hvw, mul_zero] at h1
      exact h1.congr_of_eventuallyEq (.of_forall fun t => (norm_sq_eq _).symm)
    have hq := (show HasFDerivAt (fun x => radial L (corner x)) _ (v + (0 : ℝ) • w) by
      simpa using hd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
    obtain ⟨hp, -⟩ := map_cornerNull_pos h hv.symm
    have key := norm_sq_deriv_of_null hn1 hρ (by simpa using hp)
      (by filter_upwards [hne] with t ht using (map_cornerNull_pos h ht).2)
      (hq.congr_of_eventuallyEq (by
        filter_upwards [hne] with t ht using (radial_corner L ht).symm))
    rw [hL, hl] at key
    simp only [zero_smul, add_zero] at key
    refine (sq_eq_sq₀ (norm_nonneg _) (by have := (sq3_pos hv.symm).le; positivity)).1 ?_
    rw [key, mul_pow, mul_pow, Real.sq_sqrt (by simp only [cq]; positivity)]
    ring

end GaugeAnalysis.WebAtlas
