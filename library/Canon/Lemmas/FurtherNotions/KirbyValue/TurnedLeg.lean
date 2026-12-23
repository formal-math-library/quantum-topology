/-
Legs of coupons that are turned in the tube of a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.RadialLegs
import Canon.Lemmas.FurtherNotions.KirbyValue.TubeFrames

/-!
# Turning a leg in the tube of a handle

Bands that run straight down from the centre of a foot are turned upwards by an isotopy in the tube
of the handle: the spheres round the centre are rotated in the plane of the picture, each by an
angle of its own.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsTurnAngle β b`: angles for such a turn.
* `FurtherNotions.RelativeHandlebody.turnLower β`: the turn of the lower half of a foot.
* `FurtherNotions.RelativeHandlebody.turnedLeg β`: the leg after the turn.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_turn`: the isotopy that turns the legs.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open Real (sin cos)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Rotations of spheres -/

/-- The rotation of the sphere of radius `r` by the angle `β r` in the plane of the picture, which
turns the lowest point towards the negative first axis. -/
def turnBy (β : ℝ → ℝ) (v : Space) : Space :=
  !₂[cos (β ‖v‖) * v 0 + sin (β ‖v‖) * v 2, v 1, cos (β ‖v‖) * v 2 - sin (β ‖v‖) * v 0]

variable {β : ℝ → ℝ} {v : Space}

/-- The rotations of the spheres keep the length of a vector. -/
theorem norm_turnBy (β : ℝ → ℝ) (v : Space) : ‖turnBy β v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  show (cos (β ‖v‖) * v 0 + sin (β ‖v‖) * v 2) ^ 2 + v 1 ^ 2 +
    (cos (β ‖v‖) * v 2 - sin (β ‖v‖) * v 0) ^ 2 = _
  linear_combination (v 0 ^ 2 + v 2 ^ 2) * Real.sin_sq_add_cos_sq (β ‖v‖)

/-- The rotations by the opposite angles undo the rotations of the spheres. -/
theorem turnBy_neg_turnBy (β : ℝ → ℝ) (v : Space) : turnBy (-β) (turnBy β v) = v := by
  have h := Real.sin_sq_add_cos_sq (β ‖v‖)
  have h0 : turnBy β v 0 = cos (β ‖v‖) * v 0 + sin (β ‖v‖) * v 2 := rfl
  have h2 : turnBy β v 2 = cos (β ‖v‖) * v 2 - sin (β ‖v‖) * v 0 := rfl
  rw [turnBy, norm_turnBy, Pi.neg_apply, Real.cos_neg, Real.sin_neg, h0, h2]
  ext j
  fin_cases j
  · show cos (β ‖v‖) * (cos (β ‖v‖) * v 0 + sin (β ‖v‖) * v 2) +
      -sin (β ‖v‖) * (cos (β ‖v‖) * v 2 - sin (β ‖v‖) * v 0) = v 0
    linear_combination v 0 * h
  · rfl
  · show cos (β ‖v‖) * (cos (β ‖v‖) * v 2 - sin (β ‖v‖) * v 0) -
      -sin (β ‖v‖) * (cos (β ‖v‖) * v 0 + sin (β ‖v‖) * v 2) = v 2
    linear_combination v 2 * h

/-- A vector whose sphere is rotated by the angle zero stays in its place. -/
theorem turnBy_of_eq_zero (h : β ‖v‖ = 0) : turnBy β v = v := by
  rw [turnBy, h, Real.cos_zero, Real.sin_zero]
  ext j
  fin_cases j <;> simp

/-- The rotations depend smoothly on the angles. -/
theorem contDiffOn_turnBy (hβ : ContDiff ℝ ∞ β) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Space => turnBy (fun r => q.1 * β r) q.2) (univ ×ˢ {0}ᶜ) := by
  have h1 : ∀ j, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 j := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × Space => q.1 * β ‖q.2‖) (univ ×ˢ {0}ᶜ) :=
    contDiffOn_fst.mul (hβ.comp_contDiffOn (contDiffOn_snd.norm ℝ fun q hq => hq.2))
  refine contDiffOn_euclidean.2 fun j => ?_
  fin_cases j
  · exact (h2.cos.mul (h1 0).contDiffOn).add (h2.sin.mul (h1 2).contDiffOn)
  · exact (h1 1).contDiffOn
  · exact (h2.cos.mul (h1 2).contDiffOn).sub (h2.sin.mul (h1 0).contDiffOn)

/-- For smooth angles the rotations of the spheres form a smooth map off the origin. -/
theorem contDiffAt_turnBy (hβ : ContDiff ℝ ∞ β) (hv : v ≠ 0) : ContDiffAt ℝ ∞ (turnBy β) v := by
  have h := ((contDiffOn_turnBy hβ).contDiffAt ((isOpen_univ.prod isOpen_compl_singleton).mem_nhds
    (x := ((1 : ℝ), v)) ⟨mem_univ _, hv⟩)).comp v (contDiffAt_const.prodMk contDiffAt_id)
  simpa [comp_def] using h

/-- For smooth angles the derivative of the rotations of the spheres is bijective off the origin. -/
theorem bijective_fderiv_turnBy (hβ : ContDiff ℝ ∞ β) (hv : v ≠ 0) :
    Bijective (fderiv ℝ (turnBy β) v) := by
  have hv' : turnBy β v ≠ 0 := norm_ne_zero_iff.1 (by rwa [norm_turnBy, norm_ne_zero_iff])
  have h1 : (fderiv ℝ (turnBy (-β)) (turnBy β v)).comp (fderiv ℝ (turnBy β) v) =
      ContinuousLinearMap.id ℝ Space := by
    rw [← fderiv_comp _ ((contDiffAt_turnBy (β := -β) hβ.neg hv').differentiableAt (by simp))
      ((contDiffAt_turnBy hβ hv).differentiableAt (by simp)),
      show turnBy (-β) ∘ turnBy β = id from funext (turnBy_neg_turnBy β), fderiv_id]
  have hi : Injective (fderiv ℝ (turnBy β) v) := LeftInverse.injective fun w =>
    DFunLike.congr_fun h1 w
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (turnBy β) v).toLinearMap) rfl).1 hi⟩

/-- The rotations by `5 / 12` of a turn do not reach the cone round the upward direction. -/
theorem neg_cos_lt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 5 * π / 6) : -cos x < 4 * |sin x| := by
  have h2 := Real.pi_pos
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
  rcases le_total x (π / 2) with h | h
  · have h3 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h
    have h4 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have h5 := Real.sin_sq_add_cos_sq x
    by_contra! h6
    have h7 : cos x = 0 := by linarith
    have h8 : sin x = 0 := by linarith
    rw [h7, h8] at h5
    norm_num at h5
  · have h3 : sin (π / 6) ≤ sin x := by
      rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_six] at h3
    linarith [Real.neg_one_le_cos x]

/-- Rotations of the lower half space only. -/
def turnLower (β : ℝ → ℝ) (v : Space) : Space :=
  if v 2 < 0 then turnBy β v else v

/-- The rotations of the lower half space keep the length of a vector. -/
theorem norm_turnLower (β : ℝ → ℝ) (v : Space) : ‖turnLower β v‖ = ‖v‖ := by
  rw [turnLower]
  split_ifs
  exacts [norm_turnBy β v, rfl]

/-- The turn of the lower half of a foot looks the same from the other foot of the handle. -/
theorem toFirst_turnLower (hβ : ∀ x, β x⁻¹ = β x) (e : Bool) (v : Space) :
    toFirst e (turnLower β (toFirst e v)) = turnLower β v := by
  cases e
  · rfl
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : toFirst true 0 = 0 := by
      ext j
      simp [toFirst, invert_apply]
    rw [h0, turnLower, if_neg (by simp), h0]
  have h1 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have h2 : ∀ j, toFirst true v j = (‖v‖ ^ 2)⁻¹ * v j := invert_apply v
  have h3 : toFirst true v 2 < 0 ↔ v 2 < 0 := by
    rw [h2]
    exact smul_neg_iff_of_pos_left (inv_pos.2 h1)
  by_cases h : v 2 < 0
  · rw [turnLower, turnLower, if_pos h, if_pos (h3.2 h)]
    have h4 : ∀ w : Space, ‖w‖ = ‖v‖⁻¹ → ∀ j, toFirst true w j = ‖v‖ ^ 2 * w j := fun w hw j => by
      rw [show toFirst true w j = _ from invert_apply w j, hw, inv_pow, inv_inv]
    have h5 : ‖turnBy β (toFirst true v)‖ = ‖v‖⁻¹ := (norm_turnBy _ _).trans (norm_invert v)
    have h6 : ‖v‖ ^ 2 * (‖v‖ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
    ext j
    rw [h4 _ h5, turnBy, turnBy, show ‖toFirst true v‖ = ‖v‖⁻¹ from norm_invert v, h2, h2, h2, hβ]
    fin_cases j
    · show ‖v‖ ^ 2 * (cos (β ‖v‖) * ((‖v‖ ^ 2)⁻¹ * v 0) + sin (β ‖v‖) * ((‖v‖ ^ 2)⁻¹ * v 2)) =
        cos (β ‖v‖) * v 0 + sin (β ‖v‖) * v 2
      linear_combination (cos (β ‖v‖) * v 0 + sin (β ‖v‖) * v 2) * h6
    · show ‖v‖ ^ 2 * ((‖v‖ ^ 2)⁻¹ * v 1) = v 1
      linear_combination v 1 * h6
    · show ‖v‖ ^ 2 * (cos (β ‖v‖) * ((‖v‖ ^ 2)⁻¹ * v 2) - sin (β ‖v‖) * ((‖v‖ ^ 2)⁻¹ * v 0)) =
        cos (β ‖v‖) * v 2 - sin (β ‖v‖) * v 0
      linear_combination (cos (β ‖v‖) * v 2 - sin (β ‖v‖) * v 0) * h6
  · rw [turnLower, turnLower, if_neg h, if_neg (h3.not.2 h), toFirst_toFirst]

/-! ### Angles -/

/-- The angles `β x` by which a lower leg is turned at the distance `x` from the centre of a foot:
the leg is turned to the upper side of the coupon of radius `1`, and from the distance `b` on it is
not turned.  The angles at the two feet of a handle are the same. -/
structure IsTurnAngle (β : ℝ → ℝ) (b : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ β
  one_lt : 1 < b
  lt_two : b < 2
  eventually_eq : ∀ᶠ x in 𝓝 1, β x = 5 * π / 6
  antitoneOn : AntitoneOn β (Ici 1)
  tsupport_subset : tsupport β ⊆ Ioo b⁻¹ b
  inv (x : ℝ) : β x⁻¹ = β x

namespace IsTurnAngle

variable {b x : ℝ}

/-- From the distance `b` on a leg is not turned. -/
theorem eq_zero (h : IsTurnAngle β b) (hx : b ≤ x) : β x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => (h.tsupport_subset h').2.not_ge hx

/-- The angles of a turn lie between `0` and `5 * π / 6`. -/
theorem mem_Icc (h : IsTurnAngle β b) (x : ℝ) : β x ∈ Icc 0 (5 * π / 6) := by
  have key : ∀ x, 1 ≤ x → β x ∈ Icc 0 (5 * π / 6) := fun x hx =>
    ⟨(h.eq_zero (le_max_right x b)).symm.trans_le
      (h.antitoneOn hx (hx.trans (le_max_left x b)) (le_max_left x b)),
      (h.antitoneOn self_mem_Ici hx hx).trans_eq h.eventually_eq.self_of_nhds⟩
  rcases le_or_gt 1 x with hx | hx
  · exact key x hx
  rcases le_or_gt x 0 with h0 | h0
  · rw [image_eq_zero_of_notMem_tsupport fun h' =>
      (inv_pos.2 (zero_lt_one.trans h.one_lt)).not_ge ((h.tsupport_subset h').1.le.trans h0)]
    exact ⟨le_rfl, by positivity⟩
  · rw [← h.inv]
    exact key _ ((one_le_inv₀ h0).2 hx.le)

end IsTurnAngle

/-! ### The leg after the turn -/

/-- The lower leg of a coupon after the turn, in the coordinates of the foot. -/
def turnedLeg (β : ℝ → ℝ) (x : ℝ) : Space :=
  !₂[-(x * sin (β x)), 0, -(x * cos (β x))]

variable {x : ℝ}

/-- The point at the distance `x` below the centre of a foot goes to the point `x` of the turned
leg. -/
theorem turnLower_single (β : ℝ → ℝ) (hx : 0 < x) :
    turnLower β (EuclideanSpace.single 2 (-x)) = turnedLeg β x := by
  rw [turnLower, if_pos (by simpa using hx), turnBy, PiLp.norm_single, norm_neg,
    Real.norm_of_nonneg hx.le, turnedLeg]
  ext j
  fin_cases j <;> simp <;> ring

/-- For smooth angles the rotations of the lower half space are differentiable there. -/
theorem differentiableAt_turnLower (hβ : ContDiff ℝ ∞ β) (hv : v 2 < 0) :
    DifferentiableAt ℝ (turnLower β) v := by
  have h0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  refine ((contDiffAt_turnBy hβ h0).differentiableAt (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [(EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.continuousAt.eventually
    (gt_mem_nhds hv)] with w hw using if_pos hw

/-- The turn carries the velocity of a lower leg along. -/
theorem fderiv_turnLower_single_two (hβ : ContDiff ℝ ∞ β) (hx : 0 < x) :
    fderiv ℝ (turnLower β) (EuclideanSpace.single 2 (-x)) (EuclideanSpace.single 2 1) =
      -deriv (turnedLeg β) x := by
  have h1 : HasDerivAt (fun t : ℝ => (EuclideanSpace.single 2 (-t) : Space))
      (-EuclideanSpace.single 2 1) x := by
    have h2 := (hasDerivAt_neg x).smul_const (EuclideanSpace.single 2 1 : Space)
    rw [neg_one_smul] at h2
    exact h2.congr_of_eventuallyEq (.of_forall fun t => by ext j; fin_cases j <;> simp)
  have h2 := ((differentiableAt_turnLower hβ (v := EuclideanSpace.single 2 (-x))
    (by simpa using hx)).hasFDerivAt.comp_hasDerivAt x h1).congr_of_eventuallyEq
      (f₁ := turnedLeg β) (by
        filter_upwards [lt_mem_nhds hx] with t ht using (turnLower_single β ht).symm)
  rw [h2.deriv, map_neg, neg_neg]

/-- The turn does not change the framing vectors of a lower leg. -/
theorem fderiv_turnLower_single_one (hβ : ContDiff ℝ ∞ β) (hx : 0 < x) :
    fderiv ℝ (turnLower β) (EuclideanSpace.single 2 (-x)) (EuclideanSpace.single 1 1) =
      EuclideanSpace.single 1 1 := by
  let c (w : Space) (t : ℝ) : Space := (x * sin t) • EuclideanSpace.single 1 1 + (x * cos t) • w
  have h1 : ∀ w, HasDerivAt (c w) (x • EuclideanSpace.single 1 1) 0 := fun w =>
    ((((Real.hasDerivAt_sin 0).const_mul x).smul_const _).fun_add
      (((Real.hasDerivAt_cos 0).const_mul x).smul_const w)).congr_deriv (by simp)
  have h0 : c (EuclideanSpace.single 2 (-1)) 0 = EuclideanSpace.single 2 (-x) := by
    ext j
    fin_cases j <;> simp [c]
  have h2 := (differentiableAt_turnLower hβ (v := EuclideanSpace.single 2 (-x))
    (by simpa using hx)).hasFDerivAt
  rw [← h0] at h2
  have h3 := (h2.comp_hasDerivAt 0 (h1 _)).congr_of_eventuallyEq
      (f₁ := c !₂[-sin (β x), 0, -cos (β x)]) (by
    filter_upwards [Real.continuous_cos.continuousAt.eventually
      (lt_mem_nhds (show 0 < cos 0 by simp))] with t ht
    have h4 : ‖c (EuclideanSpace.single 2 (-1)) t‖ = x := by
      have h5 : c (EuclideanSpace.single 2 (-1)) t = !₂[0, x * sin t, -(x * cos t)] := by
        ext j
        fin_cases j <;> simp [c]
      rw [h5, ← sq_eq_sq₀ (norm_nonneg _) hx.le, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      show 0 ^ 2 + (x * sin t) ^ 2 + (-(x * cos t)) ^ 2 = x ^ 2
      linear_combination x ^ 2 * Real.sin_sq_add_cos_sq t
    have h5 : 0 < x * cos t := mul_pos hx ht
    rw [comp_apply, turnLower, if_pos (by simpa [c] using h5), turnBy, h4]
    ext j
    fin_cases j <;> simp [c] <;> ring)
  have h4 := h3.unique (h1 _)
  rw [h0, map_smul] at h4
  exact smul_right_injective _ hx.ne' h4

namespace OneHandlebody

/-- **Turning the legs of a coupon.**  Bands that run straight down from the feet of a handle are
turned in the plane of the picture by an isotopy in the tube of the handle.  Bands that run upwards
there, close to the vertical direction, stay where they are. -/
theorem exists_turn {s t n : ℕ} {V : OneHandlebody s t} {g : Fin n → ℝ × ℝ → V.region.Front}
    (hg : IsBandGerm (𝓡 3) g) {φ : AttachingMap} (hφ : φ ∈ V.handles) {β : ℝ → ℝ} {b : ℝ}
    (hβ : IsTurnAngle β b) (hleg : ∀ v τ ν, ‖v‖ ∈ Icc b⁻¹ b →
      V.region.IsFrame (φ false) g v τ ν → v 1 = 0 ∧ (v 0 = 0 ∧ v 2 < 0 ∨ 4 * |v 0| < v 2)) :
    ∃ f, IsIsotopyEnd (𝓡 3) univ f ∧
      (∀ (F : Space → Space) (v τ ν : Space), ContinuousAt F v →
        (∀ e, F v ∉ φ e '' {w | ‖w‖ ∈ Ioo b⁻¹ b}) →
          (V.region.IsFrame F (fun i => f ∘ g i) v τ ν ↔ V.region.IsFrame F g v τ ν)) ∧
      ∀ e, ∀ v ∈ shell, ∀ τ ν, V.region.IsFrame (φ e) (fun i => f ∘ g i) v τ ν ↔
        ∃ w τ' ν', V.region.IsFrame (φ e) g w τ' ν' ∧ v = turnLower β w ∧
          τ = fderiv ℝ (turnLower β) w τ' ∧ ν = fderiv ℝ (turnLower β) w ν' := by
  have hb0 : 0 < b := zero_lt_one.trans hβ.one_lt
  have ha : 1 / 2 < b⁻¹ := by
    rw [one_div]
    exact (inv_lt_inv₀ two_pos hb0).2 hβ.lt_two
  have hcont : ∀ j, Continuous fun w : Space => w j := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous
  let O : Set Space := {v | ‖v‖ ∈ Ioo b⁻¹ b ∧ v 2 < 4 * |v 0|}
  have hO : IsOpen O := (isOpen_Ioo.preimage continuous_norm).inter
    (isOpen_lt (hcont 2) (continuous_const.mul (hcont 0).abs))
  have hs : ∀ v : Space, ‖v‖ ∈ Ioo b⁻¹ b → v ∈ shell := fun v hv =>
    ⟨ha.trans hv.1, hv.2.trans hβ.lt_two⟩
  have hOs : O ⊆ shell := fun v hv => hs v hv.1
  let K : Set Space := {v | ‖v‖ ∈ Icc b⁻¹ b ∧ v 0 = 0 ∧ v 1 = 0 ∧ v 2 ≤ 0}
  have hKc : IsCompact K := (isCompact_closedBall (0 : Space) b).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_norm).inter <|
      (isClosed_eq (hcont 0) continuous_const).inter <|
        (isClosed_eq (hcont 1) continuous_const).inter (isClosed_le (hcont 2) continuous_const))
    fun v hv => mem_closedBall_zero_iff.2 hv.1.2
  have hK2 : ∀ v ∈ K, v 2 = -‖v‖ := fun v ⟨_, h0, h1, h2⟩ => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, h0, h1]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos h2]
  have hK0 : K ⊆ {0}ᶜ := fun v hv h => by
    have h1 := hv.1.1
    rw [mem_singleton_iff.1 h, norm_zero] at h1
    linarith
  -- the rotations near the lower ray are extended to diffeomorphisms of the shell
  obtain ⟨Θ, σ, hΘ, -, -, -, hσ, -, hag⟩ := Manifold.exists_supportedFamily_extending hKc
    isOpen_compl_singleton hK0 (f := fun s => turnBy fun r => s * β r)
    (contDiffOn_turnBy hβ.contDiff) (fun y _ => turnBy_of_eq_zero (zero_mul _)) hO
    (V := {v | ‖v‖ ∉ tsupport β}) ((isClosed_tsupport β).isOpen_compl.preimage continuous_norm)
    (fun s y hy => turnBy_of_eq_zero (by rw [image_eq_zero_of_notMem_tsupport hy.1, mul_zero]))
    (fun s _ => (LeftInverse.injective (turnBy_neg_turnBy _)).injOn)
    (fun s _ y hy => bijective_fderiv_turnBy (contDiff_const.mul hβ.contDiff) (hK0 hy))
    fun s hs y hy => by
      by_cases h : ‖y‖ ∈ tsupport β
      · left
        have h1 := hβ.tsupport_subset h
        have h2 : 0 < ‖y‖ := by linarith [h1.1]
        have h3 := neg_cos_lt (mul_nonneg hs.1 (hβ.mem_Icc ‖y‖).1)
          ((mul_le_of_le_one_left (hβ.mem_Icc ‖y‖).1 hs.2).trans (hβ.mem_Icc ‖y‖).2)
        refine ⟨by rwa [norm_turnBy], ?_⟩
        show cos (s * β ‖y‖) * y 2 - sin (s * β ‖y‖) * y 0 <
          4 * |cos (s * β ‖y‖) * y 0 + sin (s * β ‖y‖) * y 2|
        rw [hy.2.1, hK2 y hy, mul_zero, mul_zero, sub_zero, zero_add, abs_mul, abs_neg, abs_norm]
        nlinarith
      · exact Or.inr h
  obtain ⟨x₀⟩ : Nonempty V.region.Front := inferInstance
  obtain ⟨f, hf, hfΘ⟩ := exists_isIsotopyEnd_tube hφ x₀ hO hOs hΘ
  refine ⟨f, hf.mono (subset_univ _), fun F v τ ν hF hv =>
    Region.isFrame_comp_iff_of_notMem hf hF ?_, fun e v hv τ ν => ?_⟩
  · rintro ⟨h1, w, hw, h2⟩
    have h3 := apply_mem_outside_of_mem_handles hφ false (hOs hw)
    rw [← Region.point_of_mem (x₀ := x₀) h1] at h2
    obtain h4 | ⟨ψ, hψ, d, u, hu, h4, h5⟩ := (Region.point_eq_point_iff h3 h1).1 h2
    · exact hv false ⟨w, hw.1, h4⟩
    · obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective φ (Or.inl (Or.inr hφ)) ψ hψ false d w
        (mem_closedBall_of_mem_shell (hOs hw)) u (mem_closedBall_of_mem_shell hu) h4
      refine hv true ⟨_, ?_, h5.symm⟩
      have h6 : 0 < ‖w‖ := by linarith [hw.1.1]
      rw [mem_ofPred_eq, norm_invert]
      exact ⟨(inv_lt_inv₀ hb0 h6).2 hw.1.2, by rw [inv_lt_comm₀ h6 hb0]; exact hw.1.1⟩
  -- they are the turn of the lower half near all bands
  have hkey : ∀ w ∈ shell, ∀ τ' ν', V.region.IsFrame (φ e) g w τ' ν' →
      (fun z => toFirst e (Θ 1 (toFirst e z))) =ᶠ[𝓝 w] turnLower β := by
    intro w hw τ' ν' h
    obtain ⟨τ₀, ν₀, h1⟩ : ∃ τ₀ ν₀, V.region.IsFrame (φ false) g (toFirst e w) τ₀ ν₀ := by
      cases e
      · exact ⟨_, _, h⟩
      · exact exists_isFrame_invert hg (Or.inl (Or.inr hφ)) hw h
    have h2 : Θ 1 =ᶠ[𝓝 (toFirst e w)] turnLower β := by
      by_cases h3 : ‖toFirst e w‖ ∈ Icc b⁻¹ b
      · obtain ⟨h4, ⟨h5, h6⟩ | h4⟩ := hleg _ _ _ h3 h1
        · filter_upwards [hag.filter_mono (nhds_le_nhdsSet (s := K) ⟨h3, h5, h4, h6.le⟩),
            (hcont 2).continuousAt.eventually_lt_const h6] with z h7 h8
          rw [h7, hσ, turnLower, if_pos h8]
          simp only [one_mul]
        · filter_upwards [(isOpen_lt (continuous_const.mul (hcont 0).abs) (hcont 2)).mem_nhds h4]
            with z h5
          have h6 : 4 * |z 0| < z 2 := h5
          rw [hΘ.eq_of_notMem 1 fun h => h6.not_gt h.2, turnLower, if_neg]
          linarith [abs_nonneg (z 0)]
      · filter_upwards [(isClosed_Icc.preimage continuous_norm).isOpen_compl.mem_nhds h3] with z h4
        have h5 : ‖z‖ ∉ Icc b⁻¹ b := h4
        rw [hΘ.eq_of_notMem 1 fun h => h5 (Ioo_subset_Icc_self h.1), turnLower,
          turnBy_of_eq_zero (image_eq_zero_of_notMem_tsupport fun h =>
            h5 (Ioo_subset_Icc_self (hβ.tsupport_subset h))), ite_self]
    filter_upwards [(contDiffAt_toFirst e (ne_zero_of_mem_shell hw)).continuousAt.eventually h2]
      with z hz
    rw [hz, toFirst_turnLower hβ.inv]
  rw [isFrame_comp_tube_iff hφ hOs hΘ hf hfΘ e hv]
  constructor
  · rintro ⟨w, hw, τ', ν', h, rfl, rfl, rfl⟩
    have h1 := hkey w hw _ _ h
    exact ⟨w, τ', ν', h, h1.eq_of_nhds, by rw [h1.fderiv_eq], by rw [h1.fderiv_eq]⟩
  · rintro ⟨w, τ', ν', h, rfl, rfl, rfl⟩
    have hw : w ∈ shell := by rwa [shell, mem_ofPred_eq, norm_turnLower] at hv
    have h1 := hkey w hw _ _ h
    exact ⟨w, hw, τ', ν', h, h1.eq_of_nhds.symm, by rw [h1.fderiv_eq], by rw [h1.fderiv_eq]⟩

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
