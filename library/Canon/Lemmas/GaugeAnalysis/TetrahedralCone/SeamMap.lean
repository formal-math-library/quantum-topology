/-
The quotient map of four-space near an axis.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Symmetry
import Canon.Lemmas.GaugeAnalysis.WebAtlas.CornerConformal
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# The quotient map near an axis

Near an axis the image of a point is, up to a positive factor, a linear function of a number along
the axis and of the image of the other coordinates under the conformal corner map of a web, followed
by a Lorentz map that puts the three rays at equal angles.

## Main definitions

* `GaugeAnalysis.TetrahedralCone.seamMap`: the corner map with the rays at equal angles.

## Main results

* `GaugeAnalysis.TetrahedralCone.blend_eq_near_axis`
-/

open Finset Function Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open StatementNotions.ConicalBifold FarTopology.Excision GaugeAnalysis.WebAtlas
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

/-- A Lorentz map along the third axis. -/
def boost (ε : ℝ) : (ℝ × E3) →ₗ[ℝ] (ℝ × E3) where
  toFun p := ((2 / √3) * (p.1 - ε * p.2 2), pt (p.2 0) (p.2 1) ((2 / √3) * (p.2 2 - ε * p.1)))
  map_add' p q := by
    refine Prod.ext ?_ (coord_ext fun k => ?_)
    · simp
      ring
    · fin_cases k <;> simp
      ring
  map_smul' r p := by
    refine Prod.ext ?_ (coord_ext fun k => ?_)
    · simp
      ring
    · fin_cases k <;> simp
      ring

theorem boost_apply (ε : ℝ) (p : ℝ × E3) : boost ε p =
    ((2 / √3) * (p.1 - ε * p.2 2), pt (p.2 0) (p.2 1) ((2 / √3) * (p.2 2 - ε * p.1))) := rfl

theorem sq_two_div : (2 / √3) ^ 2 = 4 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem lorentz_boost {ε : ℝ} (hε : ε ^ 2 = 1 / 4) (a b : ℝ × E3) :
    lorentz (boost ε a) (boost ε b) = lorentz a b := by
  simp only [lorentz_apply, boost_apply, PiLp.inner_apply, Fin.sum_univ_three, pt_zero, pt_one,
    pt_two, RCLike.inner_apply, conj_trivial]
  linear_combination (a.2 2 * b.2 2 - a.1 * b.1) * (1 - ε ^ 2) * sq_two_div -
    (4 / 3) * (a.2 2 * b.2 2 - a.1 * b.1) * hε

theorem boost_boost {ε : ℝ} (hε : ε ^ 2 = 1 / 4) (a : ℝ × E3) : boost (-ε) (boost ε a) = a := by
  refine Prod.ext ?_ (coord_ext fun k => ?_)
  · simp only [boost_apply, pt_two]
    linear_combination a.1 * (1 - ε ^ 2) * sq_two_div - (4 / 3) * a.1 * hε
  · fin_cases k
    · rfl
    · rfl
    · simp only [boost_apply, pt_two, Fin.reduceFinMk]
      linear_combination a.2 2 * (1 - ε ^ 2) * sq_two_div - (4 / 3) * a.2 2 * hε

theorem boost_future {ε : ℝ} (hε : ε ^ 2 = 1 / 4) (x : E3) (hx : x ≠ 0) :
    0 < (boost ε (‖x‖, x)).1 ∧ ‖(boost ε (‖x‖, x)).2‖ = (boost ε (‖x‖, x)).1 := by
  have h1 : 0 < (boost ε (‖x‖, x)).1 := by
    have h0 := norm_pos_iff.2 hx
    have h2 := norm_sq_eq x
    rw [sq3] at h2
    refine mul_pos (by positivity) (sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 h0.le ?_))
    rw [mul_pow, hε]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  refine ⟨h1, ?_⟩
  have h2 := lorentz_boost hε (‖x‖, x) (‖x‖, x)
  rw [lorentz_null (a := (‖x‖, x)) (by simp), lorentz_apply, real_inner_self_eq_norm_sq] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) h1.le).1 (by linear_combination h2)

/-- The conformal corner map with the three rays at equal angles. -/
def seamMap (x : E3) : E3 := radial (boost (1 / 2)) (corner x)

theorem isSquareAcross_seamMap : IsSquareAcross (univ : Finset (Fin 3)) seamMap :=
  isSquareAcross_radial_corner (lorentz_boost (by norm_num)) (boost_future (by norm_num))

theorem continuous_seamMap : Continuous seamMap :=
  (continuous_radial (boost_future (by norm_num))).comp continuous_corner

theorem isOpenMap_seamMap : IsOpenMap seamMap := by
  have h1 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  have h2 : (-((1 : ℝ) / 2)) ^ 2 = 1 / 4 := by norm_num
  let e : E3 ≃ₜ E3 :=
    { toFun := radial (boost (1 / 2))
      invFun := radial (boost (-(1 / 2)))
      left_inv := radial_left_inverse (boost_boost h1) (boost_future h1)
      right_inv := radial_left_inverse (fun a => by simpa using boost_boost h2 a) (boost_future h2)
      continuous_toFun := continuous_radial (boost_future h1)
      continuous_invFun := continuous_radial (boost_future h2) }
  exact e.isOpenMap.comp isOpenMap_corner

/-- The quotient map from the product of the line with the corner map. -/
def unfoldSeam : Coord 4 ≃L[ℝ] Coord 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => PlaneModel.pt (-(√2 * (2 / √3)) * z 2) (z 0 + 4 / 3 * z 3)
        (z 0 - 2 / 3 * z 3 + 2 / √3 * z 1) (z 0 - 2 / 3 * z 3 - 2 / √3 * z 1)
      map_add' := fun z w => coord_ext fun k => by fin_cases k <;> simp <;> ring
      map_smul' := fun r z => coord_ext fun k => by fin_cases k <;> simp <;> ring
      invFun := fun z => PlaneModel.pt ((z 1 + z 2 + z 3) / 3) (√3 / 4 * (z 2 - z 3))
        (-(√3 / (2 * √2)) * z 0) ((2 * z 1 - z 2 - z 3) / 4)
      left_inv := fun z => coord_ext fun k => by
        fin_cases k <;> simp <;> field_simp <;> ring
      right_inv := fun z => coord_ext fun k => by
        fin_cases k <;> simp <;> field_simp <;> ring }

theorem unfoldSeam_joinTime (t : ℝ) (x : E3) : unfoldSeam (joinTime t x) =
    PlaneModel.pt (-(√2 * (2 / √3)) * x 1) (t + 4 / 3 * x 2) (t - 2 / 3 * x 2 + 2 / √3 * x 0)
      (t - 2 / 3 * x 2 - 2 / √3 * x 0) := rfl

theorem norm_unfoldSeam_sq (t : ℝ) (x : E3) :
    ‖unfoldSeam (joinTime t x)‖ ^ 2 = 3 * t ^ 2 + 8 / 3 * ‖x‖ ^ 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, norm_sq_eq, sq3]
  simp only [Fin.sum_univ_four, unfoldSeam_joinTime, Real.norm_eq_abs, sq_abs, PlaneModel.pt_0,
    PlaneModel.pt_1, PlaneModel.pt_2, PlaneModel.pt_3]
  linear_combination (√2 ^ 2 * x 1 ^ 2 + 2 * x 0 ^ 2) * sq_two_div + 4 / 3 * x 1 ^ 2 * h2

/-- The corner map in terms of the squares of the coordinates. -/
theorem seamMap_eq {x : E3} (hx : x ≠ 0) {d : ℝ}
    (hd : d = sq3 x ^ 2 - (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2)) :
    0 < d ∧ seamMap x = (sq3 x / d) • pt (√3 / 2 * (cA x * cB x))
      (-(2 * √3) * (‖x‖ * (x 0 * x 1 * x 2))) ((cW x - 4 * cq x ^ 2) / 4) := by
  have h0 : 0 < d := by
    have := pow_pos (sq3_pos hx) 2
    rw [hd]
    simp only [sq3] at this ⊢
    nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 0 ^ 2 - x 2 ^ 2),
      sq_nonneg (x 1 ^ 2 - x 2 ^ 2)]
  have h1 : cW x - 1 / 2 * (cW x - 2 * cq x ^ 2) = 2 * d := by
    simp only [hd, cW, cA, cB, cq, sq3]
    ring
  refine ⟨h0, ?_⟩
  rw [seamMap, radial_corner _ hx, boost_apply]
  simp only [cornerNull, pt_two, h1]
  refine coord_ext fun k => ?_
  fin_cases k <;> simp <;> field_simp <;> ring

variable {a : Fin 4 → ℝ} {v x : Coord 4}

/-- The levels near an axis. -/
theorem coef_eq_near_axis (ha : ∀ k, 0 ≤ a k) (h0 : 0 < rest a 0)
    (h : 1260 * rest a 0 ≤ ∑ l, a l) :
    coef a 0 = 3 / 2 * a 0 * (1 - (a 1 * a 2 + a 1 * a 3 + a 2 * a 3) / rest a 0 ^ 2) ∧
      coef a 1 = a 1 - a 2 * a 3 / rest a 0 ∧ coef a 2 = a 2 - a 1 * a 3 / rest a 0 ∧
        coef a 3 = a 3 - a 1 * a 2 / rest a 0 := by
  have h70 : 70 * rest a 0 ≤ ∑ l, a l := by linarith
  have hn : near a 0 = 1 := ramp_eq_one (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hl {k : Fin 4} (hk : k ≠ 0) : coef a k =
      a k - (∏ l ∈ (univ.erase k).erase 0, a l) / rest a 0 := by
    rw [coef, near_eq_zero ha (by rw [hn]; exact one_ne_zero) hk, zero_mul, add_zero, level,
      share_eq_of_small ha h0 h70 (mem_erase.2 ⟨hk.symm, mem_univ 0⟩)]
  have e1 : ((univ : Finset (Fin 4)).erase 1).erase 0 = {2, 3} := by decide
  have e2 : ((univ : Finset (Fin 4)).erase 2).erase 0 = {1, 3} := by decide
  have e3 : ((univ : Finset (Fin 4)).erase 3).erase 0 = {1, 2} := by decide
  refine ⟨?_, by rw [hl (by decide), e1]; simp, by rw [hl (by decide), e2]; simp,
    by rw [hl (by decide), e3]; simp⟩
  have e : pairs (update a 0 0) = a 1 * a 2 + a 1 * a 3 + a 2 * a 3 := by simp [pairs, update]
  rw [coef, hn, sum_level_eq ha h0 h70, e]
  field_simp
  ring

/-- The coordinate along a seam, up to a factor. -/
def along (v : Coord 4) : ℝ := 3 / 2 * v 0 ^ 2 - ‖spaceProj v‖ ^ 2 / 3

/-- The image near an axis, up to a positive factor. -/
theorem blend_eq_near_axis (hv : 0 < v 0) (h0 : spaceProj v ≠ 0)
    (h : 1260 * ‖spaceProj v‖ ^ 2 ≤ ‖v‖ ^ 2) : ∃ c : ℝ, 0 < c ∧
      blend v = c • unfoldSeam (joinTime (along v) (seamMap (spaceProj v))) := by
  unfold along
  have ha := squares_nonneg v
  have hS := norm_pos_iff.2 h0
  have hσ : rest (squares v) 0 = ‖spaceProj v‖ ^ 2 := by
    rw [norm_sq_eq, sq3, rest, Fin.sum_univ_four]
    change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
    ring
  have hs : ∑ l, squares v l = ‖v‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, squares]
  have hr : 0 < rest (squares v) 0 := by rw [hσ]; positivity
  have hr' : 1260 * rest (squares v) 0 ≤ ∑ l, squares v l := by rwa [hσ, hs]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := coef_eq_near_axis ha hr hr'
  obtain ⟨hd, hm⟩ := seamMap_eq h0 rfl
  have hh : height v = v 1 * v 2 * v 3 / ‖spaceProj v‖ := by
    have hp : pairSum (squares v) = (v 0 * ‖spaceProj v‖) ^ 2 := by
      rw [mul_pow, ← hσ]
      exact pairSum_eq_of_small ha (m := 0) (by rw [rest] at hr hr'; linarith)
    rw [height, hp, Real.sqrt_sq (by positivity), Fin.prod_univ_four]
    field_simp
  set S := ‖spaceProj v‖
  have hS2 : S ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := norm_sq_eq (spaceProj v)
  have e0 : spaceProj v 0 = v 1 := rfl
  have e1 : spaceProj v 1 = v 2 := rfl
  have e2 : spaceProj v 2 = v 3 := rfl
  have e3 : sq3 (spaceProj v) = S ^ 2 := (norm_sq_eq _).symm
  simp only [e0, e1, e2, e3] at hm hd
  set d := (S ^ 2) ^ 2 - (v 1 ^ 2 * v 2 ^ 2 + v 1 ^ 2 * v 3 ^ 2 + v 2 ^ 2 * v 3 ^ 2) with hd'
  refine ⟨d / S ^ 4, by positivity, ?_⟩
  rw [hm, unfoldSeam_joinTime, blend]
  have hS4 : S ^ 4 = (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 := by
    rw [← hS2]
    ring
  refine coord_ext fun k => ?_
  fin_cases k
  · simp [hh]
    field_simp
    ring
  all_goals
    simp [hc0, hc1, hc2, hc3, hσ, cW, cA, cB, cq, e0, e1, e2, e3]
    field_simp
    simp only [squares, hd', hS4, hS2]
    ring

end GaugeAnalysis.TetrahedralCone
