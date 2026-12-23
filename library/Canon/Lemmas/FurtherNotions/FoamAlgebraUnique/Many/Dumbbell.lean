/-
The unit ball of four-space put around two small balls and a thin neck between them.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.FreeLine

/-!
# A thin neck between two balls

Two balls about points of an axis have collars in which a surface is a cone over points on the far
sides.  A line parallel to the axis misses the surface, so a thin neck along it joins the two balls
off the surface.  The unit ball is mapped around the balls and the neck by a diffeomorphism of
four-space that is a similarity near the balls.

## Main results

* `Lasagna.Surface.exists_dumbbell`: the diffeomorphism.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The unit vector of the axis. -/
private abbrev axis : E4 := EuclideanSpace.single 0 1

namespace Dumbbell

/-- Points of the axis at a distance from the middle are brought to the ends of the neck. -/
def place (t : ℝ) : ℝ := t / 12 + 5 / 24 * (2 * Real.smoothTransition (4 * t + 1 / 2) - 1)

theorem place_of_ge {t : ℝ} (h : 1 / 8 ≤ t) : place t = t / 12 + 5 / 24 := by
  rw [place, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem place_of_le {t : ℝ} (h : t ≤ -(1 / 8)) : place t = t / 12 - 5 / 24 := by
  rw [place, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem abs_place_sub_le (t : ℝ) : |place t - t / 12| ≤ 5 / 24 := by
  have h0 := Real.smoothTransition.nonneg (4 * t + 1 / 2)
  have h1 := Real.smoothTransition.le_one (4 * t + 1 / 2)
  rw [place, abs_le]
  constructor <;> linarith

theorem contDiff_place : ContDiff ℝ ∞ place := by
  unfold place
  have := (Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_const (c := (4 : ℝ))).mul contDiff_id).add (contDiff_const (c := (1 / 2 : ℝ))))
  exact (contDiff_id.div_const _).add
    (contDiff_const.mul ((contDiff_const.mul this).sub contDiff_const))

theorem strictMono_place : StrictMono place := fun s t h => by
  have := Real.smoothTransition.monotone (show 4 * s + 1 / 2 ≤ 4 * t + 1 / 2 by linarith)
  unfold place
  linarith

theorem deriv_place_pos (t : ℝ) : 0 < deriv place t := by
  have h : HasDerivAt (fun s => place s - s / 12) (deriv place t - 1 / 12) t :=
    ((contDiff_place.differentiable (by simp)) t).hasDerivAt.sub ((hasDerivAt_id t).div_const 12)
  have hm : Monotone fun s => place s - s / 12 := fun a b hab => by
    have := Real.smoothTransition.monotone (show 4 * a + 1 / 2 ≤ 4 * b + 1 / 2 by linarith)
    simp only [place]
    linarith
  have := hm.deriv_nonneg (x := t)
  rw [h.deriv] at this
  linarith

theorem surjective_place : Surjective place := fun y =>
  mem_range_of_exists_le_of_exists_ge contDiff_place.continuous
    ⟨12 * y - 5 / 2, by linarith [(abs_le.1 (abs_place_sub_le (12 * y - 5 / 2))).2]⟩
    ⟨12 * y + 5 / 2, by linarith [(abs_le.1 (abs_place_sub_le (12 * y + 5 / 2))).1]⟩

theorem bijective_fderiv_place (t : ℝ) : Bijective (fderiv ℝ place t) := by
  have h : Injective (fderiv ℝ place t : ℝ →ₗ[ℝ] ℝ) :=
    (injective_iff_map_eq_zero _).2 fun u hu => by
      have e : fderiv ℝ place t u = u * deriv place t := by
        rw [fderiv_eq_smul_deriv, smul_eq_mul]
      exact (mul_eq_zero.1 (e.symm.trans hu)).resolve_right (deriv_place_pos t).ne'
  exact ⟨h, LinearMap.surjective_of_injective h⟩

/-- The places as a diffeomorphism of the axis. -/
theorem exists_diffeomorph_place : ∃ φ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, ⇑φ = place :=
  Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) contDiff_place.contMDiff
    ⟨strictMono_place.injective, surjective_place⟩ fun t => by
      rw [mfderiv_eq_fderiv]
      exact bijective_fderiv_place t

/-- The part of the whole width at a point of the axis: none in the neck, all of it at the balls. -/
def width (t : ℝ) : ℝ := Real.smoothTransition ((64 * t ^ 2 - 1) / 3)

theorem width_of_ge {t : ℝ} (h : 1 / 4 ≤ |t|) : width t = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs t])

theorem width_of_le {t : ℝ} (h : |t| ≤ 1 / 8) : width t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t, abs_nonneg t])

theorem contDiff_width : ContDiff ℝ ∞ width := by
  have := (Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_const (c := (64 : ℝ))).mul (contDiff_id.pow 2)).sub
      (contDiff_const (c := (1 : ℝ))) |>.div_const 3)
  exact this

/-- The unit ball around the two balls and the neck along the line through `v`, of width `ε`. -/
theorem exists_diffeomorph {v : E4} (hv : v 0 = 0) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) :
    ∃ J : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, ∀ x, J x = place (x 0) • axis +
      ((ε + (1 / 12 - ε) * width (x 0)) • (x - x 0 • axis) + (1 - width (x 0)) • v) := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_place
  have hφ' : ∀ t, φ.symm (place t) = t := fun t => hφ ▸ φ.symm_apply_apply t
  have hφ'' : ∀ t, place (φ.symm t) = t := fun t => hφ ▸ φ.apply_symm_apply t
  have hw : ∀ t, 0 < ε + (1 / 12 - ε) * width t := fun t => by
    have := Real.smoothTransition.nonneg ((64 * t ^ 2 - 1) / 3)
    have : 0 ≤ (1 / 12 - ε) * width t := mul_nonneg (by linarith) this
    linarith
  have h0 : ContDiff ℝ ∞ fun x : E4 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hb : ContDiff ℝ ∞ fun t => ε + (1 / 12 - ε) * width t :=
    contDiff_const.add (contDiff_const.mul contDiff_width)
  have hs : ContDiff ℝ ∞ fun x : E4 => φ.symm (x 0) := φ.symm.contDiff.comp h0
  refine ⟨⟨⟨fun x => place (x 0) • axis +
      ((ε + (1 / 12 - ε) * width (x 0)) • (x - x 0 • axis) + (1 - width (x 0)) • v),
    fun z => φ.symm (z 0) • axis + (ε + (1 / 12 - ε) * width (φ.symm (z 0)))⁻¹ •
      (z - z 0 • axis - (1 - width (φ.symm (z 0))) • v), fun x => ?_, fun z => ?_⟩, ?_, ?_⟩,
    fun x => rfl⟩
  · have e : (place (x 0) • axis + ((ε + (1 / 12 - ε) * width (x 0)) • (x - x 0 • axis) +
        (1 - width (x 0)) • v)) 0 = place (x 0) := by simp [hv]
    simp only [e, hφ']
    rw [add_sub_cancel_left, add_sub_cancel_right, inv_smul_smul₀ (hw _).ne', add_sub_cancel]
  · have e : (φ.symm (z 0) • axis + (ε + (1 / 12 - ε) * width (φ.symm (z 0)))⁻¹ •
        (z - z 0 • axis - (1 - width (φ.symm (z 0))) • v)) 0 = φ.symm (z 0) := by simp [hv]
    simp only [e, hφ'']
    rw [add_sub_cancel_left, smul_inv_smul₀ (hw _).ne', sub_add_cancel, add_sub_cancel]
  · exact (((contDiff_place.comp h0).smul contDiff_const).add (((hb.comp h0).smul
      (contDiff_id.sub (h0.smul contDiff_const))).add
        ((contDiff_const.sub (contDiff_width.comp h0)).smul contDiff_const))).contMDiff
  · exact ((hs.smul contDiff_const).add (((hb.comp hs).inv fun z => (hw _).ne').smul
      ((contDiff_id.sub (h0.smul contDiff_const)).sub
        ((contDiff_const.sub (contDiff_width.comp hs)).smul contDiff_const)))).contMDiff

theorem inner_splitCentre (b : Bool) (x : E4) :
    inner ℝ (splitCentre b) x = (if b then (1 / 2 : ℝ) else -(1 / 2)) * x 0 := by
  cases b <;> simp [splitCentre, EuclideanSpace.inner_single_left]

theorem splitCentre_eq (b : Bool) :
    splitCentre b = (if b then (1 / 2 : ℝ) else -(1 / 2)) • axis := by
  ext i
  cases b <;> by_cases h : i = 0 <;> simp [splitCentre, h]

/-- A point beside a ball, on the near side of its centre, is off the surface. -/
theorem notMem_of_near {S : Surface (𝓡 4) E4} {M : Set S3} {b : Bool}
    (hM : ∀ p ∈ M, InSplitHemisphere b p)
    (hS : ∀ (p : S3), ∀ t ∈ Icc (1 / 48 : ℝ) (1 / 8),
      (1 / 2 : ℝ) • splitCentre b + t • (p : E4) ∈ S.carrier ↔ p ∈ M) {u : E4}
    (h1 : 1 / 48 ≤ ‖u‖) (h2 : ‖u‖ ≤ 1 / 8) (h3 : inner ℝ (splitCentre b) u ≤ 0) :
    (1 / 2 : ℝ) • splitCentre b + u ∉ S.carrier := fun h => by
  have ht : 0 < ‖u‖ := by linarith
  have hp : ‖u‖⁻¹ • u ∈ sphere (0 : E4) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht.ne']
  have := hM _ ((hS ⟨_, hp⟩ ‖u‖ ⟨h1, h2⟩).1 (by rwa [smul_inv_smul₀ ht.ne']))
  rw [InSplitHemisphere, real_inner_smul_right] at this
  exact absurd this (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) h3))

end Dumbbell

open Dumbbell

/-- **A thin neck between two balls.**  The unit ball is put around two small balls, about points
of an axis, and a neck between them that misses a surface, if the surface consists near the balls of
segments from their far sides. -/
theorem Surface.exists_dumbbell (S : Surface (𝓡 4) E4) {M : Bool → Set S3}
    (hM : ∀ b, ∀ p ∈ M b, InSplitHemisphere b p)
    (hS : ∀ b (p : S3), ∀ t ∈ Icc (1 / 48 : ℝ) (1 / 8),
        (1 / 2 : ℝ) • splitCentre b + t • (p : E4) ∈ S.carrier ↔ p ∈ M b) :
    ∃ J : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) J ∧
      J '' closedBall 0 1 ⊆ ball 0 (1 / 2) ∧
      (∀ b x, 1 / 4 ≤ 2 * inner ℝ (splitCentre b) x →
        J x = (1 / 2 : ℝ) • splitCentre b + (1 / 12 : ℝ) • (x - splitCentre b)) ∧
      ∀ x ∈ closedBall (0 : E4) 1, (∀ b, 2 * inner ℝ (splitCentre b) x < 1 / 4) →
        J x ∉ S.carrier := by
  obtain ⟨v, hv0, hv, δ, hδ, hδS⟩ := S.exists_tube_disjoint (ε := 1 / 100) (by norm_num)
  set ε := min (δ / 2) (1 / 12)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε ≤ 1 / 12 := min_le_right _ _
  obtain ⟨J, hJ⟩ := exists_diffeomorph hv0 hε hε1
  have hw : ∀ t, 0 ≤ width t ∧ width t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb : ∀ t, 0 ≤ ε + (1 / 12 - ε) * width t ∧ ε + (1 / 12 - ε) * width t ≤ 1 / 12 := fun t =>
    ⟨by nlinarith [hw t], by nlinarith [hw t]⟩
  have hx0 : ∀ x : E4, ‖x‖ ≤ 1 → ‖x - x 0 • axis‖ ≤ 1 := fun x hx => by
    have e : ‖x - x 0 • axis‖ ^ 2 = ‖x‖ ^ 2 - x 0 ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
      simp
      ring
    have := norm_nonneg x
    have := norm_nonneg (x - x 0 • axis)
    nlinarith [sq_nonneg (x 0)]
  -- the part across the axis is small
  have hacross : ∀ x : E4, ‖x‖ ≤ 1 → ‖(ε + (1 / 12 - ε) * width (x 0)) • (x - x 0 • axis) +
      (1 - width (x 0)) • v‖ ≤ 1 / 12 + 1 / 100 := fun x hx => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hb _).1]
      nlinarith [hb (x 0), hx0 x hx, norm_nonneg (x - x 0 • axis)]
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [hw (x 0)])]
      nlinarith [hw (x 0), norm_nonneg v]
  have hax : ‖axis‖ = 1 := by simp
  have hx0' : ∀ x : E4, ‖x‖ ≤ 1 → |x 0| ≤ 1 := fun x hx => (PiLp.norm_apply_le x 0).trans hx
  have hsim : ∀ b x, 1 / 4 ≤ 2 * inner ℝ (splitCentre b) x →
      J x = (1 / 2 : ℝ) • splitCentre b + (1 / 12 : ℝ) • (x - splitCentre b) := fun b x hx => by
    rw [inner_splitCentre] at hx
    rw [hJ, splitCentre_eq]
    cases b
    · simp only [Bool.false_eq_true, if_false] at hx ⊢
      rw [width_of_ge (by rw [abs_of_nonpos] <;> linarith), place_of_le (by linarith)]
      module
    · simp only [if_true] at hx ⊢
      rw [width_of_ge (by rw [abs_of_nonneg] <;> linarith), place_of_ge (by linarith)]
      module
  refine ⟨J, ?_, ?_, hsim, fun x hx hxb => ?_⟩
  · have h : HasFDerivAt J ((1 / 12 : ℝ) • ContinuousLinearMap.id ℝ E4) axis := by
      have h1 : HasFDerivAt (fun x : E4 => (1 / 2 : ℝ) • splitCentre true +
          (1 / 12 : ℝ) • (x - splitCentre true)) ((1 / 12 : ℝ) • ContinuousLinearMap.id ℝ E4) axis :=
        (((hasFDerivAt_id (𝕜 := ℝ) (axis : E4)).sub_const (splitCentre true)).const_smul
          (1 / 12 : ℝ)).const_add ((1 / 2 : ℝ) • splitCentre true)
      refine h1.congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun x : E4 => 2 * inner ℝ (splitCentre true) x) axis := by fun_prop
      have h0 : 1 / 4 < 2 * inner ℝ (splitCentre true) axis := by
        rw [inner_splitCentre]
        norm_num
      filter_upwards [hc.eventually_const_lt h0] with x hx using hsim true x hx.le
    refine fun x => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (x₀ := axis) (by simp) isPreconnected_univ
      (fun y _ => J.isLocalDiffeomorph y) (mem_univ _) ?_ (mem_univ x)
    rw [Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos, h.fderiv]
    simp [ContinuousLinearMap.det]
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    have h1 := abs_place_sub_le (x 0)
    have h2 := hx0' x hx
    rw [mem_ball_zero_iff, hJ]
    refine (norm_add_le _ _).trans_lt ?_
    have h3 := hacross x hx
    have h4 : ‖place (x 0) • axis‖ ≤ 1 / 12 + 5 / 24 := by
      rw [norm_smul, hax, mul_one, Real.norm_eq_abs]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    linarith
  · rw [mem_closedBall_zero_iff] at hx
    have ht := hxb true
    have hf := hxb false
    rw [inner_splitCentre] at ht hf
    simp only [Bool.false_eq_true, if_false, if_true] at ht hf
    rcases le_or_gt |x 0| (1 / 8) with h | h
    · have e : J x = EuclideanSpace.single 0 (place (x 0)) + (ε • (x - x 0 • axis) + v) := by
        have : (EuclideanSpace.single 0 (place (x 0)) : E4) = place (x 0) • axis := by
          ext i
          by_cases hi : i = 0 <;> simp [hi]
        rw [hJ, width_of_le h, this]
        module
      rw [e]
      refine hδS _ _ ?_
      rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
      have := min_le_left (δ / 2) (1 / 12)
      nlinarith [hx0 x hx]
    · have key : ∀ (b : Bool) (r : ℝ), place (x 0) = (if b then (1 / 4 : ℝ) else -(1 / 4)) + r →
          1 / 48 ≤ |r| → |r| ≤ 1 / 32 → (if b then (1 / 2 : ℝ) else -(1 / 2)) * r ≤ 0 →
            J x ∉ S.carrier := fun b r hr h1 h2 h3 => by
        set w := (ε + (1 / 12 - ε) * width (x 0)) • (x - x 0 • axis) + (1 - width (x 0)) • v
          with hw
        have e : J x = (1 / 2 : ℝ) • splitCentre b + (r • axis + w) := by
          rw [hJ, splitCentre_eq, hr]
          cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> module
        have e0 : (r • axis + w) 0 = r := by simp [hw, hv0]
        rw [e]
        refine notMem_of_near (hM b) (hS b) ?_ ?_ ?_
        · exact h1.trans ((congrArg abs e0).symm.trans_le (PiLp.norm_apply_le (r • axis + w) 0))
        · refine (norm_add_le _ _).trans ?_
          rw [norm_smul, hax, mul_one, Real.norm_eq_abs]
          linarith [hacross x hx]
        · rw [inner_splitCentre, e0]
          exact h3
      rcases le_total 0 (x 0) with h0 | h0
      · rw [abs_of_nonneg h0] at h
        have hr : x 0 / 12 - 1 / 24 ≤ 0 := by linarith
        refine key true (x 0 / 12 - 1 / 24) (by rw [place_of_ge h.le, if_pos rfl]; ring) ?_ ?_ ?_
        · rw [abs_of_nonpos hr]
          linarith
        · rw [abs_of_nonpos hr]
          linarith
        · rw [if_pos rfl]
          linarith
      · rw [abs_of_nonpos h0] at h
        have hr : 0 ≤ x 0 / 12 + 1 / 24 := by linarith
        refine key false (x 0 / 12 + 1 / 24) (by
          rw [place_of_le (by linarith), if_neg Bool.false_ne_true]
          ring) ?_ ?_ ?_
        · rw [abs_of_nonneg hr]
          linarith
        · rw [abs_of_nonneg hr]
          linarith
        · rw [if_neg Bool.false_ne_true]
          linarith

end Lasagna

end
