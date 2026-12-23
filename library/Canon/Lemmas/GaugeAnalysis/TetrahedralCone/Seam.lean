/-
Normal coordinates of the quotient map of four-space at the points of seams.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.SeamMap
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.SquareNear
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Seams

At a point with three coordinates equal to zero the quotient map is, up to smooth coordinates, the
product of a line with the conformal corner map of a web.

## Main results

* `GaugeAnalysis.TetrahedralCone.isSquareNear_seam`
-/

open Finset Function Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open StatementNotions.ConicalBifold GaugeAnalysis.WebAtlas
open scoped Manifold ContDiff Topology

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

variable {v x : Coord 4}

/-- The factor near a seam. -/
def seamFactor (v : Coord 4) : ℝ :=
  ‖v‖ ^ 2 / √(3 * along v ^ 2 + 8 / 3 * (‖spaceProj v‖ ^ 2) ^ 2)

/-- The smooth coordinates near a seam. -/
def seamChart (v : Coord 4) : Coord 4 :=
  joinTime (seamFactor v * along v) (√(seamFactor v) • spaceProj v)

theorem along_smul (r : ℝ) (v : Coord 4) : along (r • v) = r ^ 2 * along v := by
  rw [along, along, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, PiLp.smul_apply,
    smul_eq_mul]
  ring

theorem seamFactor_smul {r : ℝ} (hr : 0 < r) (v : Coord 4) : seamFactor (r • v) = seamFactor v := by
  have h : 3 * along (r • v) ^ 2 + 8 / 3 * (‖spaceProj (r • v)‖ ^ 2) ^ 2 =
      (r ^ 2) ^ 2 * (3 * along v ^ 2 + 8 / 3 * (‖spaceProj v‖ ^ 2) ^ 2) := by
    rw [along_smul, map_smul, norm_smul, Real.norm_of_nonneg hr.le]
    ring
  rw [seamFactor, h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_smul,
    mul_pow, Real.norm_of_nonneg hr.le, mul_div_mul_left _ _ (by positivity), seamFactor]

theorem norm_seamMap (x : E3) : ‖seamMap x‖ = ‖x‖ ^ 2 := by
  rw [seamMap, norm_radial (boost_future (by norm_num)), norm_corner, norm_sq_eq]

theorem seamMap_smul {r : ℝ} (hr : 0 ≤ r) (x : E3) : seamMap (r • x) = r ^ 2 • seamMap x := by
  rw [seamMap, corner_smul hr, radial_smul _ (by positivity), seamMap]

theorem blend_eq_on_axis (h0 : spaceProj v = 0) : ∃ c : ℝ, 0 < c ∧ blend v =
    c • unfoldSeam (joinTime (along v) (seamMap (spaceProj v))) := by
  have ha := squares_nonneg v
  have h1 (k : Fin 3) : v k.succ = 0 := by
    rw [← spaceProj_apply, h0]
    rfl
  have h2 (k : Fin 3) : squares v k.succ = 0 := by simp [squares, h1]
  have h3 (k : Fin 4) : share (squares v) (univ.erase k) = 0 := by
    obtain ⟨m, hm⟩ : ∃ m : Fin 3, m.succ ≠ k := by
      by_cases h : (0 : Fin 3).succ = k
      · exact ⟨1, fun h' => absurd (h.trans h'.symm) (by decide)⟩
      · exact ⟨0, h⟩
    rw [share, prod_eq_zero (mem_erase.2 ⟨hm, mem_univ _⟩) (h2 m), zero_div]
  have h4 : coef (squares v) 0 = v 0 ^ 2 := by
    have : near (squares v) 0 = 0 := by
      by_contra h
      have := (rest_lt_of_near ha h).1
      rw [rest, Fin.sum_univ_succ, sum_eq_zero fun k _ => h2 k] at this
      linarith
    rw [coef, this, level, h3, squares]
    ring
  have h5 (k : Fin 3) : coef (squares v) k.succ = 0 := by
    rw [coef_of_eq_zero ha (h2 k), h3, neg_zero]
  have h6 : seamMap 0 = 0 := norm_eq_zero.1 (by rw [norm_seamMap]; simp)
  have h7 : height v = 0 := by
    rw [height, prod_eq_zero (mem_univ (0 : Fin 3).succ) (h1 0), zero_div]
  refine ⟨2 / 3, by norm_num, ?_⟩
  rw [h0, h6, unfoldSeam_joinTime, blend, h7, along, h0]
  have h8 : coef (squares v) 1 = 0 := h5 0
  have h9 : coef (squares v) 2 = 0 := h5 1
  have h10 : coef (squares v) 3 = 0 := h5 2
  refine coord_ext fun k => ?_
  fin_cases k <;> simp [h4, h8, h9, h10] <;> ring

theorem fold_eq_unfoldSeam (hv : 0 < v 0) (h : 1260 * ‖spaceProj v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    fold v = unfoldSeam (overTime seamMap (seamChart v)) := by
  obtain ⟨c, hc, hb⟩ : ∃ c : ℝ, 0 < c ∧ blend v =
      c • unfoldSeam (joinTime (along v) (seamMap (spaceProj v))) := by
    by_cases h0 : spaceProj v = 0
    · exact blend_eq_on_axis h0
    · exact blend_eq_near_axis hv h0 h
  have hn : ‖unfoldSeam (joinTime (along v) (seamMap (spaceProj v)))‖ =
      √(3 * along v ^ 2 + 8 / 3 * (‖spaceProj v‖ ^ 2) ^ 2) := by
    rw [← norm_seamMap, ← norm_unfoldSeam_sq, Real.sqrt_sq (norm_nonneg _)]
  have hg : 0 ≤ seamFactor v := by unfold seamFactor; positivity
  have h1 : overTime seamMap (seamChart v) =
      seamFactor v • joinTime (along v) (seamMap (spaceProj v)) := by
    have h2 : spaceProj (seamChart v) = √(seamFactor v) • spaceProj v := rfl
    rw [overTime, h2, seamMap_smul (Real.sqrt_nonneg _), Real.sq_sqrt hg]
    exact coord_ext fun k => by cases k using Fin.cases <;> rfl
  rw [h1, map_smul, fold, hb, norm_smul, hn, smul_smul, Real.norm_of_nonneg hc.le, seamFactor]
  congr 1
  field_simp

theorem contDiff_normSq : ContDiff ℝ ∞ fun v : Coord 4 => ‖spaceProj v‖ ^ 2 :=
  (contDiff_norm_sq ℝ).comp spaceProj.contDiff

theorem contDiff_along : ContDiff ℝ ∞ along :=
  (contDiff_const.mul ((contDiff_piLp_apply (p := 2)).pow 2)).sub (contDiff_normSq.div_const 3)

theorem contDiffAt_seamFactor (hv : 0 < along v) : ContDiffAt ℝ ∞ seamFactor v := by
  have h : 0 < 3 * along v ^ 2 + 8 / 3 * (‖spaceProj v‖ ^ 2) ^ 2 := by positivity
  exact (contDiff_norm_sq ℝ).contDiffAt.div ((((contDiff_const.mul (contDiff_along.pow 2)).add
    (contDiff_const.mul (contDiff_normSq.pow 2))).contDiffAt).sqrt h.ne') (Real.sqrt_pos.2 h).ne'

theorem seamFactor_pos (hv : 0 < along v) : 0 < seamFactor v := by
  have h0 : v ≠ 0 := by
    rintro rfl
    simp [along] at hv
  unfold seamFactor
  positivity

theorem contDiffAt_seamChart (hv : 0 < along v) : ContDiffAt ℝ ∞ seamChart v :=
  contDiff_joinTime.contDiffAt.comp v
    (((contDiffAt_seamFactor hv).mul contDiff_along.contDiffAt).prodMk
      (((contDiffAt_seamFactor hv).sqrt (seamFactor_pos hv).ne').smul
        spaceProj.contDiff.contDiffAt))

/-- **Seams in normal coordinates.** -/
theorem isSquareNear_seam (h0 : 0 < x 0) (hx : spaceProj x = 0) : IsSquareNear fold x := by
  have hax : 0 < along x := by
    rw [along, hx]
    simpa using pow_pos h0 2
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h0.ne rfl
  have hc : Continuous fun v : Coord 4 => 1260 * ‖spaceProj v‖ ^ 2 :=
    continuous_const.mul contDiff_normSq.continuous
  have hgood : ∀ᶠ v in 𝓝 x, 0 < v 0 ∧ 0 < along v ∧ 1260 * ‖spaceProj v‖ ^ 2 < ‖v‖ ^ 2 := by
    filter_upwards [continuousAt_const.eventually_lt (PiLp.continuous_apply 2 _ 0).continuousAt h0,
      continuousAt_const.eventually_lt contDiff_along.continuous.continuousAt hax,
      hc.continuousAt.eventually_lt (continuous_norm.pow 2).continuousAt (by
        rw [hx, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact pow_pos (norm_pos_iff.2 hx0) 2)] with v a b c using ⟨a, b, c⟩
  have hd := (contDiffAt_seamChart hax).differentiableAt (by simp)
  have hcx : seamChart x = joinTime (seamFactor x * along x) 0 := by rw [seamChart, hx, smul_zero]
  have hinj : Injective (fderiv ℝ seamChart x) := (injective_iff_map_eq_zero _).2 fun w hw => by
    have hk (k : Fin 3) : x k.succ = 0 := by
      rw [← spaceProj_apply, hx]
      rfl
    have h1 (k : Fin 3) : w k.succ = 0 := by
      have := fderiv_mul_of_eq_zero (((contDiffAt_seamFactor hax).sqrt
        (seamFactor_pos hax).ne').differentiableAt (by simp)) (hk k) hd (fun v => mul_comm _ _) w
      rw [hw] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (Real.sqrt_pos.2 (seamFactor_pos hax)).ne'
    have h2 : w = (w 0 / x 0) • x := coord_ext fun k => by
      cases k using Fin.cases with
      | zero => simp [h0.ne']
      | succ k => simp [h1, hk]
    have h3 : ∀ r : ℝ, 0 < r → seamChart (r • x) = r ^ 2 • seamChart x := fun r hr => by
      rw [seamChart, seamChart, seamFactor_smul hr, along_smul, map_smul, hx, mul_left_comm]
      exact coord_ext fun k => by cases k using Fin.cases <;> simp [joinTime]
    rw [h2, map_smul, fderiv_self_eq hd h3] at hw
    have h4 : w 0 / x 0 * (2 * (seamFactor x * along x)) = 0 := congrArg (fun z : Coord 4 => z 0) hw
    rw [h2, (mul_eq_zero.1 h4).resolve_right (by have := seamFactor_pos hax; positivity), zero_smul]
  refine ⟨fun v => seamChart v - seamChart x, fun z => unfoldSeam (seamChart x + z),
    overTime seamMap, sub_self _, Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_
      (hd.hasFDerivAt.sub_const _) ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩,
    (isLocalDiffeomorphAt_add _ 0).comp _ _ (unfoldSeam.toDiffeomorph.isLocalDiffeomorph _), ?_,
    ?_, ?_, ?_⟩
  · filter_upwards [hgood] with v ⟨a, b, c⟩ using (contDiffAt_seamChart b).sub contDiffAt_const
  · rw [show ({k | x k = 0} : Finset (Fin 4)) = univ.map (Fin.succEmb 3) by
      ext k
      cases k using Fin.cases with
      | zero => simp [h0.ne']
      | succ k =>
        have : x k.succ = 0 := by
          rw [← spaceProj_apply, hx]
          rfl
        simp [this]]
    exact isSquareAcross_overTime isSquareAcross_seamMap
  · rw [overTime_eq]
    exact timeEquiv.continuous.comp ((continuous_id.prodMap continuous_seamMap).comp
      timeEquiv.symm.continuous)
  · rw [overTime_eq]
    exact timeEquiv.toHomeomorph.isOpenMap.comp ((IsOpenMap.id.prodMap isOpenMap_seamMap).comp
      timeEquiv.symm.toHomeomorph.isOpenMap)
  · filter_upwards [hgood] with v ⟨a, b, c⟩
    rw [fold_eq_unfoldSeam a c.le, hcx]
    have h : spaceProj (joinTime (seamFactor x * along x) 0) = 0 := rfl
    rw [overTime, overTime, map_sub, h, sub_zero]
    congr 1
    exact coord_ext fun k => by cases k using Fin.cases <;> simp [joinTime]

end GaugeAnalysis.TetrahedralCone
