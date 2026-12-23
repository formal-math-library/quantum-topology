/-
The band of the meridian ball as a cone over two circles.
-/
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.Twist.Handle.MeridianBall
import Canon.Lemmas.Lasagna.Twist.Handle.BaseField
import Canon.Lemmas.Lasagna.Twist.Handle.TwistedCircles

/-!
# The band around a meridian

The meridian ball meets the handle near its sphere in the cone over two circles.  It carries the
vectors of the slice into the slice and `e₃` off it.

## Main definitions and results

* `Lasagna.StandardHandle.IsBand`: what is used of the meridian ball.
* `Lasagna.StandardHandle.exists_band`: it exists.
* `Lasagna.StandardHandle.bandShell`, `Lasagna.StandardHandle.bandCircles`: the cone and circles.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna.StandardHandle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- What is used of the ball around a meridian. -/
structure IsBand (b : Ball (Manifold.Orientation.euclidean 4)) : Prop where
  /-- The ball is small. -/
  image_subset : b.image ⊆ Metric.ball 0 (1 / 10)
  /-- It meets the handle in the band. -/
  mem_iff : ∀ x : E4, ‖x‖ ≤ 1 →
    (b.toFun x ∈ carrier ↔ x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = bandSq (x 0))
  /-- It lies on one side of the axis. -/
  horiz_neg : ∀ x : E4, ‖x‖ ≤ 1 → (horiz (uninvert (b.toFun x))).re < 0
  /-- Its meridional part is across. -/
  merid_eq : ∀ x : E4, ‖x‖ ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ merid (uninvert (b.toFun x)) = c • across x
  /-- Its first coordinate runs along the torus. -/
  along_eq : ∀ x : E4, ‖x‖ ≤ 1 → alongTorus (uninvert (b.toFun x)) = x 0
  /-- It holds the handle near the meridian. -/
  exists_preimage : ∀ z ∈ carrier, uninvert z 0 < 0 → |alongTorus (uninvert z)| < 4 / 5 →
    z ∈ b.toFun '' Metric.ball 0 1
  /-- It keeps the slice to first order. -/
  fderiv_three : ∀ x : E4, ‖x‖ ≤ 1 → x 3 = 0 →
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ v, fderiv ℝ b.toFun x v 3 = κ * v 3

/-- The meridian ball exists. -/
theorem exists_band : ∃ b : Ball (Manifold.Orientation.euclidean 4), IsBand b := by
  obtain ⟨Y, S, b, hS, hb, him, hsurj, hY⟩ := exists_meridianBall
  have hc : ∀ (x : E4) (j : Fin 4), j ≠ 3 → S x j = x j := fun x j hj => by
    rcases hS with rfl | rfl
    · rfl
    · rw [flipCoord_apply, if_neg hj]
  obtain ⟨σ, hσ, hc3⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x : E4, S x 3 = σ * x 3 := by
    rcases hS with rfl | rfl
    · exact ⟨1, one_ne_zero, fun x => by simp⟩
    · exact ⟨-1, by norm_num, fun x => by simp [flipCoord_apply]⟩
  have hlt : ∀ x : E4, ‖x‖ ≤ 1 → |S x 0| < 2 := fun x hx => by
    have h : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    rw [hc x 0 (by decide)]
    linarith
  have hun : ∀ x : E4, ‖x‖ ≤ 1 → uninvert (b.toFun x) = Y (S x) := fun x hx => by
    rw [hb, uninvert_invert (hY _ (hlt x hx)).2.2.1]
  have hacr : ∀ x, across (S x) = across x := fun x => by
    simp [across, hc x 1 (by decide), hc x 2 (by decide)]
  refine ⟨b, him, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun z hz h0 ha => ?_, fun x hx h3 => ?_⟩
  · rw [hb, (hY _ (hlt x hx)).2.2.2.2.1, hc3, mul_eq_zero, or_iff_right hσ, hc x 0 (by decide),
      hc x 1 (by decide), hc x 2 (by decide)]
  · rw [hun x hx]
    exact (hY _ (hlt x hx)).2.2.2.2.2.1
  · obtain ⟨c, hc', e⟩ := (hY _ (hlt x hx)).2.2.2.2.2.2
    exact ⟨c, hc', by rw [hun x hx, e, hacr]⟩
  · rw [hun x hx, (hY _ (hlt x hx)).2.2.2.1, hc x 0 (by decide)]
  · obtain ⟨hz0, -, hzt⟩ := mem_carrier_iff.1 hz
    obtain ⟨x, hx, hx3, e⟩ := hsurj _ hzt h0 ha
    refine ⟨x, mem_ball_zero_iff.2 hx, ?_⟩
    have hSx : S x = x := by
      ext j
      by_cases hj : j = 3
      · subst hj
        rw [hc3, hx3, mul_zero]
      · exact hc x j hj
    rw [hb, hSx, e, invert_uninvert hz0]
  · obtain ⟨hYs, hY3, hne, -⟩ := hY _ (hlt x hx)
    have h30 : Y (S x) 3 = 0 := by rw [hY3, hc3, h3, mul_zero]
    have hd : DifferentiableAt ℝ (fun u => Y (S u)) x :=
      (hYs.differentiableAt (by simp)).comp x S.differentiableAt
    have hfun : b.toFun = invert ∘ fun u => Y (S u) := funext hb
    have hn : ‖Y (S x) - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
    refine ⟨(10 * ‖Y (S x) - spot‖ ^ 2)⁻¹ * σ, mul_ne_zero (by positivity) hσ, fun v => ?_⟩
    rw [hfun, fderiv_comp x ((contDiffAt_invert hne).differentiableAt (by simp)) hd,
      ContinuousLinearMap.comp_apply, fderiv_invert_three hne h30, mul_assoc]
    congr 1
    have hd3 : HasFDerivAt (fun u => Y (S u) 3)
        ((EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).comp (fderiv ℝ (fun u => Y (S u)) x)) x :=
      (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt
    have hlin : HasFDerivAt (fun u : E4 => Y (S u) 3)
        (σ • (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ)) x := by
      refine (((EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul
        σ).congr_of_eventuallyEq ?_
      have ho : IsOpen {u : E4 | |S u 0| < 2} :=
        isOpen_lt ((contDiff_coord 0).continuous.comp S.continuous).abs continuous_const
      filter_upwards [ho.mem_nhds (hlt x hx)] with u hu
      simp [(hY _ hu).2.1, hc3]
    exact DFunLike.congr_fun (hd3.unique hlin) v

/-! ### The cone near the sphere -/

/-- The part of the band between the spheres of radius `4/5` and `1`. -/
def bandShell : Set E4 :=
  {x | x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = 9 / 16 * x 0 ^ 2 ∧ 4 / 5 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

theorem norm_sq_of_three {x : E4} (h : x 3 = 0) : ‖x‖ ^ 2 = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [h]
  ring

/-- On the shell the band is the cone. -/
theorem mem_bandShell_iff {x : E4} (h1 : 4 / 5 ≤ ‖x‖) (h2 : ‖x‖ ≤ 1) :
    x ∈ bandShell ↔ x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = bandSq (x 0) := by
  have hn : 16 / 25 ≤ ‖x‖ ^ 2 := by nlinarith
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_, h1, h2⟩⟩
  · rw [h.2.1, bandSq_of_le]
    nlinarith [norm_sq_of_three h.1, h.2.1]
  · rw [h.2, bandSq_of_le]
    by_contra hlt
    nlinarith [norm_sq_of_three h.1, h.2, (bandSq_bounds (x 0)).2]

theorem bandShell_facts {x : E4} (hx : x ∈ bandShell) :
    x 0 ≠ 0 ∧ across x ≠ 0 ∧ ‖x‖ = 5 / 4 * |x 0| := by
  obtain ⟨h3, hr, h1, -⟩ := hx
  have hn := norm_sq_of_three h3
  have e : ‖x‖ = 5 / 4 * |x 0| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hn, hr, mul_pow, sq_abs]
    ring
  have h0 : x 0 ≠ 0 := fun h => by
    rw [h] at e
    norm_num at e
    rw [e, norm_zero] at h1
    norm_num at h1
  refine ⟨h0, fun h => ?_, e⟩
  have h' := norm_across_sq x
  rw [h, norm_zero, hr] at h'
  have : 0 < x 0 ^ 2 := by positivity
  linarith

theorem isCompact_bandShell : IsCompact bandShell := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => hx.2.2.2⟩)
  exact (isClosed_eq (contDiff_coord 3).continuous continuous_const).inter
    ((isClosed_eq (((contDiff_coord 1).continuous.pow 2).add ((contDiff_coord 2).continuous.pow 2))
      (continuous_const.mul ((contDiff_coord 0).continuous.pow 2))).inter
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)))

/-- The two circles, run in the senses `e`. -/
def bandCircles (e : Fin 2 → Bool) : AxisCircles 2 where
  height := ![4 / 5, -(4 / 5)]
  radius _ := 3 / 5
  sense i := if e i then 1 else -1
  field _ := 1
  radius_pos' _ := by norm_num
  sense_eq' i := by cases e i <;> simp
  field_ne' _ := one_ne_zero
  sq_add_sq' i := by fin_cases i <;> norm_num
  height_injective' i j h := by fin_cases i <;> fin_cases j <;> norm_num at h <;> rfl

theorem point_mem_bandShell (e : Fin 2 → Bool) (i : Fin 2) (t : ℝ) {ρ : ℝ} (h1 : 4 / 5 ≤ ρ)
    (h2 : ρ ≤ 1) : ρ • (bandCircles e).point i t ∈ bandShell := by
  have hn : ‖(bandCircles e).point i t‖ = 1 := by
    have := (bandCircles e).norm_sq_point i t
    nlinarith [norm_nonneg ((bandCircles e).point i t)]
  have hρ : ‖ρ • (bandCircles e).point i t‖ = ρ := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith)]
  refine ⟨by simp [AxisCircles.point], ?_, hρ.symm ▸ h1, hρ.symm ▸ h2⟩
  simp only [PiLp.smul_apply, AxisCircles.point, smul_eq_mul]
  generalize (bandCircles e).sense i * t = a
  have := Real.cos_sq_add_sin_sq a
  fin_cases i <;> simp [bandCircles] <;> linear_combination (ρ ^ 2 * 9 / 25) * this

/-- Every point of the shell is on a ray through a circle. -/
theorem exists_point_of_bandShell (e : Fin 2 → Bool) {x : E4} (hx : x ∈ bandShell) :
    ∃ i t, x = ‖x‖ • (bandCircles e).point i t := by
  obtain ⟨h0, -, hn⟩ := bandShell_facts hx
  have hp : 0 < ‖x‖ := by have := hx.2.2.1; linarith
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, x 0 / ‖x‖ = (bandCircles e).height i := by
    rcases lt_or_gt_of_ne h0 with h | h
    · refine ⟨1, ?_⟩
      rw [hn, abs_of_neg h]
      show _ = (-(4 / 5) : ℝ)
      field_simp
    · refine ⟨0, ?_⟩
      rw [hn, abs_of_pos h]
      show _ = (4 / 5 : ℝ)
      field_simp
  obtain ⟨t, ht⟩ := (bandCircles e).exists_point_eq i (x := ‖x‖⁻¹ • x)
    (by rw [← hi]; simp [div_eq_inv_mul]) (by simp [hx.1]) (by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
      rw [← mul_add, hx.2.1, show (bandCircles e).radius i = (3 / 5 : ℝ) from rfl, hn, mul_inv,
        mul_pow, inv_pow, inv_pow, sq_abs]
      field_simp
      ring)
  exact ⟨i, t, by rw [← ht, smul_inv_smul₀ hp.ne']⟩

end Lasagna.StandardHandle

end
