/-
The quotient map of four-space by the even sign changes of its four axes.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Regular
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Tetrahedral

/-!
# Folding four-space

The map `fold` carries four-space to itself, with height and levels as coordinates and with the
square of the norm of a point as the norm of its image.  It is a local diffeomorphism at the points
with at most one coordinate equal to zero.

## Main definitions

* `GaugeAnalysis.TetrahedralCone.fold`

## Main results

* `GaugeAnalysis.TetrahedralCone.eq_zero_of_fderiv_fold`: the derivative is injective along strata.
-/

open Finset Function Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FoamBifolds (tetrahedronVertex)
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

/-- The point of four-space with a given height and given levels. -/
def place (t : ℝ) (c : Fin 4 → ℝ) : Coord 4 := joinTime t (∑ k, c k • tetrahedronVertex k)

@[simp] theorem place_zero (t : ℝ) (c : Fin 4 → ℝ) : place t c 0 = t := rfl

@[simp] theorem place_one (t : ℝ) (c : Fin 4 → ℝ) : place t c 1 = c 0 + c 1 - c 2 - c 3 := by
  change (∑ k, c k • tetrahedronVertex k) 0 = _
  simp [Fin.sum_univ_four, tetrahedronVertex]
  ring

@[simp] theorem place_two (t : ℝ) (c : Fin 4 → ℝ) : place t c 2 = c 0 - c 1 + c 2 - c 3 := by
  change (∑ k, c k • tetrahedronVertex k) 1 = _
  simp [Fin.sum_univ_four, tetrahedronVertex]
  ring

@[simp] theorem place_three (t : ℝ) (c : Fin 4 → ℝ) : place t c 3 = c 0 - c 1 - c 2 + c 3 := by
  change (∑ k, c k • tetrahedronVertex k) 2 = _
  simp [Fin.sum_univ_four, tetrahedronVertex]
  ring

/-- Height and levels up to a common constant are determined. -/
theorem eq_of_place_eq_zero {t : ℝ} {c : Fin 4 → ℝ} (h : place t c = 0) :
    t = 0 ∧ ∀ k, c k = c 0 := by
  have h1 := congrArg (fun z : Coord 4 => z 1) h
  have h2 := congrArg (fun z : Coord 4 => z 2) h
  have h3 := congrArg (fun z : Coord 4 => z 3) h
  simp at h1 h2 h3
  refine ⟨congrArg (fun z : Coord 4 => z 0) h, fun k => ?_⟩
  fin_cases k <;> simp <;> linarith

/-- The image of a point, up to a positive factor. -/
def blend (v : Coord 4) : Coord 4 := place (4 * √2 * height v) (coef (squares v))

/-- The quotient map. -/
def fold (v : Coord 4) : Coord 4 := (‖v‖ ^ 2 / ‖blend v‖) • blend v

variable {a : Fin 4 → ℝ} {v x w : Coord 4} {k m : Fin 4} {r : ℝ}

/-! ### Homogeneity -/

theorem level_smul (hr : r ≠ 0) (a : Fin 4 → ℝ) (k : Fin 4) :
    level (r • a) k = r * level a k := by
  have h : ∏ l ∈ univ.erase k, (r • a) l = r ^ 3 * ∏ l ∈ univ.erase k, a l := by
    simp [prod_mul_distrib, card_erase_of_mem]
  rw [level, level, share, share, h, pairSum_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem rest_smul (r : ℝ) (a : Fin 4 → ℝ) (k : Fin 4) : rest (r • a) k = r * rest a k := by
  simp [rest, mul_sum, mul_sub]

theorem near_smul (hr : r ≠ 0) (a : Fin 4 → ℝ) (k : Fin 4) : near (r • a) k = near a k := by
  rw [near, near, rest_smul, mul_left_comm]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_mul_left _ _ hr]

theorem coef_smul (hr : r ≠ 0) (a : Fin 4 → ℝ) : coef (r • a) = r • coef a := funext fun k => by
  simp only [coef, level_smul hr, near_smul hr, rest_smul, ← mul_sum, mul_div_mul_left _ _ hr,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem place_smul (r t : ℝ) (c : Fin 4 → ℝ) : place (r * t) (r • c) = r • place t c :=
  coord_ext fun k => by fin_cases k <;> simp <;> ring

theorem blend_smul (hr : 0 < r) (v : Coord 4) : blend (r • v) = r ^ 2 • blend v := by
  rw [blend, blend, ← place_smul, squares_smul, coef_smul (by positivity), height_smul hr,
    smul_eq_mul]
  ring_nf

/-! ### The levels at points of height zero -/

theorem near_of_eq_zero (ha : ∀ k, 0 ≤ a k) (hm : a m = 0) : near a m = 0 := by
  by_contra h
  obtain ⟨h0, h1⟩ := rest_lt_of_near ha h
  rw [sum_eq_rest_add a m, hm] at h1
  linarith

theorem coef_of_eq_zero (ha : ∀ k, 0 ≤ a k) (hm : a m = 0) :
    coef a m = -share a (univ.erase m) := by
  rw [coef, near_of_eq_zero ha hm, level, hm]
  ring

theorem le_coef (ha : ∀ k, 0 ≤ a k) (hm : a m = 0) (hk : k ≠ m) : a k ≤ coef a k := by
  have hl : level a k = a k := by
    rw [level, share, prod_eq_zero (mem_erase.2 ⟨hk.symm, mem_univ m⟩) hm, zero_div, sub_zero]
  rw [coef, hl]
  by_cases h : near a k = 0
  · rw [h, zero_mul, add_zero]
  · obtain ⟨h0, h1⟩ := rest_lt_of_near ha h
    have h2 := le_sum_level ha h0 h1.le
    have h3 : a k ≤ 3 / 2 * a k * ((∑ l ∈ univ.erase k, level a l) / rest a k) := by
      nlinarith [ha k]
    have := mul_nonneg (near_nonneg a k) (sub_nonneg.2 h3)
    linarith

theorem blend_ne_zero (hv : v ≠ 0) : blend v ≠ 0 := fun h => by
  obtain ⟨h0, h1⟩ := eq_of_place_eq_zero h
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    exact hv (coord_ext fun l => by_contra fun hl => h ⟨l, hl⟩)
  by_cases hz : ∃ m, v m = 0
  · obtain ⟨m, hm⟩ := hz
    have ha := squares_nonneg v
    have hm' : squares v m = 0 := by simp [squares, hm]
    have h2 := le_coef ha hm' (k := k) (by rintro rfl; exact hk hm)
    rw [h1 k, ← h1 m, coef_of_eq_zero ha hm'] at h2
    have := share_nonneg ha (univ.erase m)
    have : 0 < squares v k := sq_pos_of_ne_zero hk
    linarith
  · push Not at hz
    have : height v ≠ 0 := div_ne_zero (prod_ne_zero_iff.2 fun l _ => hz l)
      (Real.sqrt_pos.2 (pairSum_squares_pos ⟨0, 1, by decide, hz 0, hz 1⟩)).ne'
    simp [this] at h0

theorem norm_fold (v : Coord 4) : ‖fold v‖ = ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [fold]
  · rw [fold, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (blend_ne_zero hv))]

theorem fold_smul (hr : 0 ≤ r) (v : Coord 4) : fold (r • v) = r ^ 2 • fold v := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [fold]
  · rw [fold, blend_smul hr, norm_smul, norm_smul, smul_smul, fold, smul_smul]
    congr 1
    rw [Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)]
    field_simp

/-! ### Derivatives -/

/-- The point with a given height and given levels, as a linear map. -/
def placeMap : (ℝ × (Fin 4 → ℝ)) →L[ℝ] Coord 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => place p.1 p.2
      map_add' := fun p q => coord_ext fun k => by fin_cases k <;> simp <;> ring
      map_smul' := fun r p => coord_ext fun k => by fin_cases k <;> simp <;> ring }

theorem hasFDerivAt_blend (hx : x ∈ offAxes) : HasFDerivAt blend
    (placeMap.comp (((4 * √2) • fderiv ℝ height x).prod
      (ContinuousLinearMap.pi fun k => fderiv ℝ (fun v => coef (squares v) k) x))) x :=
  placeMap.hasFDerivAt.comp x (((((contDiffAt_height hx).differentiableAt (by simp)).hasFDerivAt
    |>.const_smul (4 * √2)).prodMk (hasFDerivAt_pi.2 fun k =>
      ((contDiffAt_coef hx k).differentiableAt (by simp)).hasFDerivAt)))

theorem contDiffAt_blend (hx : x ∈ offAxes) : ContDiffAt ℝ ∞ blend x :=
  placeMap.contDiff.contDiffAt.comp x ((contDiffAt_const.mul (contDiffAt_height hx)).prodMk
    (contDiffAt_pi.2 fun k => contDiffAt_coef hx k))

/-- The factor between the image and its coordinates. -/
theorem contDiffAt_factor (hx : x ∈ offAxes) :
    ContDiffAt ℝ ∞ (fun v : Coord 4 => ‖v‖ ^ 2 / ‖blend v‖) x := by
  have h0 := blend_ne_zero (ne_zero_of_offAxes hx)
  exact ((contDiffAt_id.norm ℝ (ne_zero_of_offAxes hx)).pow 2).div
    ((contDiffAt_blend hx).norm ℝ h0) (norm_ne_zero_iff.2 h0)

theorem contDiffAt_fold (hx : x ∈ offAxes) : ContDiffAt ℝ ∞ fold x :=
  (contDiffAt_factor hx).smul (contDiffAt_blend hx)

theorem differentiableAt_fold (hx : x ∈ offAxes) : DifferentiableAt ℝ fold x :=
  (contDiffAt_fold hx).differentiableAt (by simp)

/-- A vector in the kernel of the derivative changes the coordinates by a common factor. -/
theorem exists_fderiv_blend_eq (hx : x ∈ offAxes) (h : fderiv ℝ fold x w = 0) :
    ∃ μ : ℝ, fderiv ℝ blend x w = μ • blend x := by
  have h0 : ‖x‖ ^ 2 / ‖blend x‖ ≠ 0 := div_ne_zero
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (ne_zero_of_offAxes hx)))
    (norm_ne_zero_iff.2 (blend_ne_zero (ne_zero_of_offAxes hx)))
  have h1 : HasFDerivAt fold _ x :=
    ((contDiffAt_factor hx).differentiableAt (by simp)).hasFDerivAt.smul
      ((contDiffAt_blend hx).differentiableAt (by simp)).hasFDerivAt
  rw [h1.fderiv] at h
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h
  refine ⟨(‖x‖ ^ 2 / ‖blend x‖)⁻¹ * -fderiv ℝ (fun v : Coord 4 => ‖v‖ ^ 2 / ‖blend v‖) x w, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ h0, neg_smul, eq_neg_iff_add_eq_zero, h]

theorem fold_ne_zero (hx : x ≠ 0) : fold x ≠ 0 :=
  norm_ne_zero_iff.1 (norm_fold x ▸ pow_ne_zero 2 (norm_ne_zero_iff.2 hx))

/-- **The derivative is injective along strata.** -/
theorem eq_zero_of_fderiv_fold (hx : x ∈ offAxes) (hz : ∀ k, x k = 0 → w k = 0)
    (h : fderiv ℝ fold x w = 0) : w = 0 := by
  obtain ⟨μ, hμ⟩ := exists_fderiv_blend_eq hx h
  have h1 : fderiv ℝ blend x (w - (μ / 2) • x) = 0 := by
    rw [map_sub, map_smul, fderiv_self_eq (hasFDerivAt_blend hx).differentiableAt
      fun r hr => blend_smul hr x, hμ, smul_smul, div_mul_cancel₀ _ two_ne_zero, sub_self]
  rw [(hasFDerivAt_blend hx).fderiv] at h1
  obtain ⟨h2, h3⟩ := eq_of_place_eq_zero h1
  have h4 := sub_eq_zero.1
    (eq_zero_of_fderiv hx (fun k hk => by simp [hz k hk, hk]) (by simpa using h2) h3)
  rw [h4, map_smul, fderiv_self_eq (differentiableAt_fold hx) fun r hr => fold_smul hr.le x] at h
  rw [h4]
  simpa [fold_ne_zero (ne_zero_of_offAxes hx), ne_zero_of_offAxes hx] using h

/-- At a point with one coordinate equal to zero the derivative moves the height. -/
theorem fderiv_height_of_eq_zero (hx : x ∈ offAxes) (hm : x m = 0) : fderiv ℝ height x w =
    w m * ((∏ l ∈ univ.erase m, x l) / √(pairSum (squares x))) := by
  have h1 : ContDiffAt ℝ ∞
      (fun v : Coord 4 => (∏ l ∈ univ.erase m, v l) / √(pairSum (squares v))) x :=
    (contDiffAt_prod fun _ _ => contDiffAt_piLp_apply (p := 2)).div
      ((contDiffAt_pairSum (ne_zero_of_offAxes hx)).sqrt (pairSum_squares_pos hx).ne')
      (Real.sqrt_pos.2 (pairSum_squares_pos hx)).ne'
  have h2 := ((EuclideanSpace.proj m : Coord 4 →L[ℝ] ℝ).hasFDerivAt (x := x)).mul
    (h1.differentiableAt (by simp)).hasFDerivAt
  rw [(h2.congr_of_eventuallyEq (f₁ := height) (.of_forall fun v => by
    simp [height, mul_div_assoc', mul_prod_erase univ (fun l => v l) (mem_univ m)])).fderiv]
  simp [hm]
  ring

/-- **The map is a local diffeomorphism at free points.** -/
theorem bijective_fderiv_fold (hx : ∀ i j, x i = 0 → x j = 0 → i = j) :
    x ∈ offAxes ∧ Bijective (fderiv ℝ fold x) := by
  have h0 : x ∈ offAxes := by
    by_cases h0 : x 0 = 0
    · exact ⟨1, 2, by decide, fun h => absurd (hx _ _ h0 h) (by decide),
        fun h => absurd (hx _ _ h0 h) (by decide)⟩
    · by_cases h1 : x 1 = 0
      · exact ⟨0, 2, by decide, h0, fun h => absurd (hx _ _ h1 h) (by decide)⟩
      · exact ⟨0, 1, by decide, h0, h1⟩
  have hi : Injective (fderiv ℝ fold x) := (injective_iff_map_eq_zero _).2 fun w hw =>
    eq_zero_of_fderiv_fold h0 (fun m hm => by
      obtain ⟨μ, hμ⟩ := exists_fderiv_blend_eq h0 hw
      have h1 := congrArg (fun z : Coord 4 => z 0) hμ
      rw [(hasFDerivAt_blend h0).fderiv] at h1
      have h2 : height x = 0 := by
        rw [height, prod_eq_zero (mem_univ m) hm, zero_div]
      have h3 : (∏ l ∈ univ.erase m, x l) / √(pairSum (squares x)) ≠ 0 :=
        div_ne_zero (prod_ne_zero_iff.2 fun l hl h => ne_of_mem_erase hl (hx _ _ h hm))
          (Real.sqrt_pos.2 (pairSum_squares_pos h0)).ne'
      change 4 * √2 * fderiv ℝ height x w = μ * (4 * √2 * height x) at h1
      rw [h2, fderiv_height_of_eq_zero h0 hm] at h1
      simpa [h3] using h1) hw
  exact ⟨h0, hi, LinearMap.injective_iff_surjective.1 hi⟩

end GaugeAnalysis.TetrahedralCone
