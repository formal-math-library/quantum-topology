/-
The coupons of a picture are made smaller.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Contraction
import Canon.Lemmas.FurtherNotions.KirbyValue.Ends
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameMap
import Canon.Lemmas.FurtherNotions.KirbyValue.OffCut
import Canon.Lemmas.FurtherNotions.KirbyValue.RadialZone

/-!
# Pictures with small coupons

The picture of a straight family of bands is deformed: the coupon of one upright foot is contracted
along the rays from its centre, and its legs grow accordingly.

## Main definitions

* `FurtherNotions.RelativeHandlebody.SameRibbon`: vectors that describe the same ribbon at a point.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.shrunkPicture`: the picture with smaller coupons.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_picture_ray`: near the sphere of an
  upright foot the picture consists of rays.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsDrawn.exists_shrunk`: the deformation.
-/

open Set Function Metric Topology TopologicalSpace Skein RibbonGraphB CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The derivative of the coordinates of the cube is bijective at every point of space. -/
theorem bijective_fderiv_toCube {h : ℝ} (hh : 0 < h) (p : Space) :
    Bijective (fderiv ℝ (toCube h) p) := by
  have hi : Injective (fderiv ℝ (toCube h) p) := LeftInverse.injective fun v =>
    DFunLike.congr_fun (fderiv_fromCube_comp_fderiv_toCube hh p) v
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (toCube h) p).toLinearMap) (by simp)).1 hi⟩

/-- A frame in the ball of a foot is read in the coordinates of the ball. -/
theorem Region.IsFrame.exists_ball {R : Region} {n : ℕ} {g : Fin n → ℝ × ℝ → R.Front}
    {φ : AttachingMap} {e : Bool} {v τ ν : Space} (hφ : φ ∈ R.feet)
    (hv : v ∈ closedBall (0 : Space) 2) (h : R.IsFrame id g (φ e v) τ ν) :
    ∃ τ' ν', R.IsFrame (φ e) g v τ' ν' ∧ fderiv ℝ (φ e) v τ' = τ ∧ fderiv ℝ (φ e) v ν' = ν := by
  obtain ⟨i, x, k, hk, hkg, hkv, rfl, rfl⟩ := h
  obtain ⟨κ, h1, rfl, h3⟩ := exists_ball_lift hφ e hv hk hkv
  have h4 : φ e ∘ κ =ᶠ[𝓝 (x, 0)] k := h3
  refine ⟨_, _, ⟨i, x, κ, h1, ?_, rfl, rfl, rfl⟩, ?_⟩
  · filter_upwards [h3, hkg] with z h5 h6
    rwa [h5]
  · rw [← h4.fderiv_eq, fderiv_comp _
      ((R.isFeet.contDiff φ hφ e).contDiffAt.differentiableAt (by simp))
      (h1.differentiableAt (by simp))]
    exact ⟨rfl, rfl⟩

/-- The coupon inside the sphere of radius `l * r` is `l` times the coupon inside the sphere of
radius `r`. -/
theorem couponSquare_mul (l r : ℝ) (e : Bool) (q : ℝ × ℝ) :
    couponSquare (l * r) e q = l • couponSquare r e q := by
  rw [couponSquare, couponSquare, ← mirror_smul]
  congr 1
  ext j
  fin_cases j <;> simp <;> ring

namespace IsUprightFoot

variable {φ : AttachingMap} {e : Bool} {r₀ : ℝ} {v p : Space}

/-- Distances from the centre of an upright foot. -/
theorem norm_sub (h : IsUprightFoot φ e r₀) (hv : ‖v‖ ≤ 2) : ‖φ e v - φ e 0‖ = r₀ * ‖v‖ := by
  rw [h.2 v (mem_closedBall_zero_iff.2 hv), add_sub_cancel_left, norm_smul, norm_mirror,
    Real.norm_of_nonneg h.1.le]

/-- Rays in the ball of an upright foot. -/
theorem apply_smul (h : IsUprightFoot φ e r₀) (hv : ‖v‖ ≤ 2) {l : ℝ} (hl : ‖l • v‖ ≤ 2) :
    φ e (l • v) = φ e 0 + l • (φ e v - φ e 0) := by
  rw [h.2 v (mem_closedBall_zero_iff.2 hv), h.2 _ (mem_closedBall_zero_iff.2 hl),
    add_sub_cancel_left, mirror_smul, smul_comm]

/-- The ball of an upright foot is round. -/
theorem exists_eq (h : IsUprightFoot φ e r₀) {r : ℝ} (hr : r ≤ 2) (hp : ‖p - φ e 0‖ ≤ r₀ * r) :
    ∃ v, ‖v‖ ≤ r ∧ φ e v = p := by
  have h1 : ‖mirror e (r₀⁻¹ • (p - φ e 0))‖ ≤ r := by
    rwa [norm_mirror, norm_smul, norm_inv, Real.norm_of_nonneg h.1.le, inv_mul_le_iff₀ h.1]
  refine ⟨_, h1, ?_⟩
  rw [h.2 _ (mem_closedBall_zero_iff.2 (h1.trans hr)), mirror_mirror, smul_smul,
    mul_inv_cancel₀ h.1.ne', one_smul, add_sub_cancel]

/-- The balls of the other feet are disjoint from that of an upright foot. -/
theorem lt_norm_sub (h : IsUprightFoot φ e r₀) {R : Region} (hφ : φ ∈ R.feet) {ψ : AttachingMap}
    (hψ : ψ ∈ R.feet) {d : Bool} (hne : (ψ, d) ≠ (φ, e)) (hv : ‖v‖ ≤ 2) {r : ℝ} (hr : r ≤ 2) :
    r₀ * r < ‖ψ d v - φ e 0‖ := by
  refine not_le.1 fun h1 => hne ?_
  obtain ⟨w, hw, h2⟩ := h.exists_eq hr h1
  obtain ⟨rfl, rfl, -⟩ := R.isFeet.injective ψ hψ φ hφ d e v (mem_closedBall_zero_iff.2 hv) w
    (mem_closedBall_zero_iff.2 (hw.trans hr)) h2.symm
  rfl

end IsUprightFoot

/-! ### Ribbons with the same direction and the same sides -/

/-- The velocities `τ` and `τ'` have the same direction, and the framing vectors `ν` and `ν'` point
to the same side of it. -/
def SameRibbon (τ ν τ' ν' : Space) : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ, τ' = a • τ ∧ ν' = b • ν + k • τ

namespace SameRibbon

variable {τ ν τ' ν' τ'' ν'' : Space}

/-- Every ribbon has the direction and the sides of itself. -/
theorem refl (τ ν : Space) : SameRibbon τ ν τ ν :=
  ⟨1, one_pos, 1, one_pos, 0, by simp⟩

/-- To have the same direction and the same sides is a symmetric relation between ribbons. -/
theorem symm (h : SameRibbon τ ν τ' ν') : SameRibbon τ' ν' τ ν := by
  obtain ⟨a, ha, b, hb, k, rfl, rfl⟩ := h
  refine ⟨a⁻¹, inv_pos.2 ha, b⁻¹, inv_pos.2 hb, -(b⁻¹ * k * a⁻¹), ?_, ?_⟩
  · rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hb.ne', one_smul, add_assoc,
      ← add_smul, neg_mul, inv_mul_cancel_right₀ ha.ne', add_neg_cancel, zero_smul, add_zero]

/-- To have the same direction and the same sides is a transitive relation between ribbons. -/
theorem trans (h : SameRibbon τ ν τ' ν') (h' : SameRibbon τ' ν' τ'' ν'') :
    SameRibbon τ ν τ'' ν'' := by
  obtain ⟨a, ha, b, hb, k, rfl, rfl⟩ := h
  obtain ⟨a', ha', b', hb', k', rfl, rfl⟩ := h'
  refine ⟨a' * a, mul_pos ha' ha, b' * b, mul_pos hb' hb, b' * k + k' * a, ?_, ?_⟩
  · rw [smul_smul]
  · module

end SameRibbon

/-- The contractions of a ball preserve the ribbons that run along rays. -/
theorem sameRibbon_fderiv_contraction {κ a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hκ : κ ∈ Ico (0 : ℝ) 1) {c p τ ν : Space} (hτ : ∃ x ≠ (0 : ℝ), τ = x • (p - c)) :
    SameRibbon τ ν (fderiv ℝ (KirbyValue.contraction c κ a b 1) p τ)
      (fderiv ℝ (KirbyValue.contraction c κ a b 1) p ν) := by
  obtain ⟨β, hβ, h⟩ := KirbyValue.exists_fderiv_contraction (c := c) ha hab hκ.1 zero_le_one p
  have h1 := KirbyValue.factor_pos hκ ⟨zero_le_one, le_rfl⟩ a b (p - c)
  obtain ⟨x, hx, rfl⟩ := hτ
  refine ⟨_ + β * ‖p - c‖ ^ 2, add_pos_of_pos_of_nonneg h1 (by positivity), _, h1,
    β * inner ℝ (p - c) ν / x, ?_, ?_⟩
  · rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, add_smul]
    congr 1
    module
  · rw [h, smul_smul, div_mul_cancel₀ _ hx]

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {ρ ρ' : AttachingMap → Bool → ℝ} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {φ : AttachingMap} {e : Bool} {r₀ : ℝ} {p v τ ν : Space}

/-- The points of an outer leg in the coordinates of its foot. -/
theorem outerPoint_mul (l : OuterLeg s t) (a z : ℝ) : V.outerPoint l (a * z) =
    (V.legFoot l).1.1 (V.legFoot l).2 (a • EuclideanSpace.single 2 (8 * z)) := by
  refine (raise_standardFoot_zero _ _ _ _).trans (congrArg ((V.legFoot l).1.1 (V.legFoot l).2) ?_)
  ext j
  fin_cases j <;> simp
  ring

/-- The length of the vertical vector with third coordinate `8 * z`, for `z` of the sign
`outward top`. -/
theorem norm_single_outward {top : Bool} {z : ℝ} (hz : 0 < outward top * z) :
    ‖(EuclideanSpace.single 2 (8 * z) : Space)‖ = 8 * (outward top * z) := by
  rw [PiLp.norm_single, norm_mul, ← abs_of_pos hz, abs_mul]
  cases top <;> simp [outward]

/-- A point of an outer leg in the ball of a foot lies over or below this foot. -/
theorem eq_of_outerPoint_eq (l : OuterLeg s t) {z : ℝ} (hz : 0 < outward l.1.1 * z)
    (hφ : φ ∈ V.region.feet) (hv : v ∈ closedBall (0 : Space) 2) (h : φ e v = V.outerPoint l z) :
    φ = (V.legFoot l).1 ∧ e = (V.legFoot l).2 ∧ v = EuclideanSpace.single 2 (8 * z) ∧
      ‖v‖ = 8 * (outward l.1.1 * z) ∧ ∀ a : ℝ, φ e (a • v) = V.outerPoint l (a * z) := by
  have h1 : φ = (V.legFoot l).1 ∧ e = (V.legFoot l).2 := by
    obtain ⟨⟨top, i, d⟩, hi⟩ := l
    simp only [outerPoint, legFoot] at h hz ⊢
    obtain ⟨j, rfl⟩ : ∃ j, φ = standardFoot j (if top then V.height else 0) := by
      have h2 := congrArg (fun p : Space => p 2) h
      simp only [raise_apply_two, standardFoot_zero_two] at h2
      by_contra hj
      cases top
      · have h3 := apply_two_pos hφ (fun h => hj (h.imp fun _ h => h.2)) e hv
        simp [outward] at hz h2
        linarith
      · have h3 := apply_two_lt hφ (fun h => hj (h.imp fun _ h => h.2)) e hv
        simp [outward] at hz h2
        linarith
    have h3 := congrArg (fun p : Space => p 0) h
    simp only [raise_apply_zero] at h3
    obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hv 0).trans (by norm_num))
      (by simp) h3
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h1
  rw [← one_mul z, outerPoint_mul, one_smul] at h
  obtain rfl := standardFoot_injective _ _ _ h
  exact ⟨rfl, rfl, rfl, norm_single_outward hz, fun a => (outerPoint_mul l a z).symm⟩

/-- The points of a picture lie on cores or on outer legs. -/
theorem isPicturePoint_iff : V.IsPicturePoint ρ g p τ ν ↔ (V.region.IsFrame id g p τ ν ∧
    ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 (ρ φ e)) ∨ ∃ (l : OuterLeg s t) (z : ℝ),
      outward l.1.1 * z ∈ Icc (ρ (V.legFoot l).1 (V.legFoot l).2 / 8) 1 ∧ p = V.outerPoint l z ∧
        τ = EuclideanSpace.single 2 1 ∧ ν = EuclideanSpace.single 1 (-1) := by
  constructor
  · rintro (⟨h, hp⟩ | ⟨hi, hz, hz'⟩ | ⟨hi, hz, hz'⟩)
    · exact Or.inl ⟨h, hp⟩
    · refine Or.inr ⟨⟨(false, _, _), hi⟩, _, ?_, rfl, rfl, rfl⟩
      simp [outward, legFoot]
      constructor <;> linarith
    · refine Or.inr ⟨⟨(true, _, _), hi⟩, _, ?_, rfl, rfl, rfl⟩
      simp [outward, legFoot]
      constructor <;> linarith
  · rintro (⟨h, hp⟩ | ⟨l, z, hz, rfl, rfl, rfl⟩)
    exacts [.outside h hp, V.isPicturePoint_outerPoint ρ g l hz]

/-- The points outside the sphere of a foot do not lie in the open balls of the cut. -/
theorem apply_notMem_balls (hρ : V.IsCut ρ) (hφ : φ ∈ V.region.feet)
    (hv : v ∈ closedBall (0 : Space) 2) (h : ρ φ e ≤ ‖v‖) :
    ∀ ψ ∈ V.region.feet, ∀ d, φ e v ∉ ψ d '' ball 0 (ρ ψ d) := by
  rintro ψ hψ d ⟨w, hw, h'⟩
  obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective ψ hψ φ hφ d e w
    (ball_subset_closedBall (ball_subset_ball (hρ.mem ψ hψ d).2.le hw)) v hv h'
  exact h.not_gt (mem_ball_zero_iff.1 hw)

/-- **Rays of the picture.**  Near the sphere of an upright foot the ribbons of the picture run
along rays. -/
theorem IsStraight.exists_picture_ray (hg : V.IsStraight ρ g) (hφ : φ ∈ V.region.feet)
    (hup : IsUprightFoot φ e r₀) : ∃ δ > 0, ρ φ e + δ ≤ 2 ∧ ∀ v τ ν, ‖v‖ < ρ φ e + δ →
      V.IsPicturePoint ρ g (φ e v) τ ν → ρ φ e ≤ ‖v‖ ∧
        (∃ a ≠ (0 : ℝ), τ = a • (φ e v - φ e 0)) ∧ ∀ l > 0, ρ φ e ≤ l * ‖v‖ → l * ‖v‖ < ρ φ e + δ →
          ∃ τ' ν', SameRibbon τ ν τ' ν' ∧ V.IsPicturePoint ρ g (φ e (l • v)) τ' ν' := by
  have hr := hg.isCut.mem φ hφ e
  obtain ⟨δ₀, hδ₀, h⟩ := hg.exists_zone
  refine ⟨min δ₀ (2 - ρ φ e), lt_min hδ₀ (sub_pos.2 hr.2),
    by linarith [min_le_right δ₀ (2 - ρ φ e)], fun v τ ν hv hp => ?_⟩
  have hδ : min δ₀ (2 - ρ φ e) ≤ δ₀ := min_le_left _ _
  have hδ' : min δ₀ (2 - ρ φ e) ≤ 2 - ρ φ e := min_le_right _ _
  set δ := min δ₀ (2 - ρ φ e)
  have hv2 : v ∈ closedBall (0 : Space) 2 := mem_closedBall_zero_iff.2 (by linarith)
  have hsub : ∀ w ∈ closedBall (0 : Space) 2, φ e w - φ e 0 = r₀ • mirror e w := fun w hw => by
    rw [hup.2 w hw, add_sub_cancel_left]
  obtain ⟨hf, hp⟩ | ⟨l, z, hz, hl, rfl, rfl⟩ := isPicturePoint_iff.1 hp
  · have hρv : ρ φ e ≤ ‖v‖ := not_lt.1 fun h => hp φ hφ e (mem_image_of_mem _
      (mem_ball_zero_iff.2 h))
    have hd : ∀ v : Space, ‖v‖ < 2 → ∀ w, fderiv ℝ (φ e) v w = r₀ • mirror e w :=
      fun v hv => hup.fderiv_apply hv
    obtain ⟨τ', ν', hf', rfl, rfl⟩ := hf.exists_ball hφ hv2
    obtain ⟨⟨-, -, ⟨a, ha, rfl⟩, -⟩, h2⟩ :=
      (h φ hφ e).2 v _ _ (by rw [abs_of_nonneg (by linarith)]; linarith) hf'
    refine ⟨hρv, ⟨a, ha, ?_⟩, fun l hl h3 h4 => ?_⟩
    · rw [hd v (by linarith), hsub v hv2, mirror_smul, smul_comm]
    · have hl2 : ‖l • v‖ = l * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
      obtain ⟨A, hA, B, hB, k, h5⟩ := h2 l hl (by
        rw [hl2, abs_of_nonneg (by linarith)]
        linarith)
      refine ⟨_, _, ⟨A, hA, B, hB, k, ?_, ?_⟩, .outside (Region.IsFrame.apply (a := id) h5
        (V.region.isFeet.contDiff φ hφ e)) (apply_notMem_balls hg.isCut hφ
          (mem_closedBall_zero_iff.2 (by linarith)) (by linarith))⟩
      · rw [map_smul, hd _ (by linarith), hd _ (by linarith)]
      · rw [map_add, map_smul, map_smul, hd _ (by linarith), hd _ (by linarith),
          hd _ (by linarith), hd _ (by linarith)]
  · have hpos : 0 < outward l.1.1 * z := by
      linarith [hz.1, (hg.isCut.mem _ (V.legFoot l).1.2 (V.legFoot l).2).1]
    obtain ⟨h1, h2, h5, hn, hl'⟩ := eq_of_outerPoint_eq l hpos hφ hv2 hl
    rw [← h1, ← h2] at hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hpos
    refine ⟨by linarith [hz.1], ⟨(r₀ * (8 * z))⁻¹, ?_, ?_⟩,
      fun a ha h3 h4 => ⟨_, _, .refl _ _, ?_⟩⟩
    · exact inv_ne_zero (mul_ne_zero hup.1.ne' (mul_ne_zero (by norm_num) hz0))
    · rw [hsub _ hv2, h5]
      have hr₀ := hup.1.ne'
      ext j
      fin_cases j <;> simp [mirror]
      field_simp
    · rw [hl' a]
      refine V.isPicturePoint_outerPoint ρ g l ?_
      rw [← h1, ← h2, mul_left_comm]
      rw [hn] at h3 h4
      constructor <;> linarith

/-! ### Pictures with small coupons -/

variable (V ρ ρ' g) in
/-- The points of the ribbons of the picture at the cut `ρ`, when its coupons are contracted to the
radii `ρ'` and their legs are continued along rays. -/
inductive IsShrunkPoint : Space → Space → Space → Prop
  /-- The part of the cores outside the spheres of the cut. -/
  | outside {p τ ν : Space} (h : V.region.IsFrame id g p τ ν)
      (hp : ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 (ρ φ e)) : IsShrunkPoint p τ ν
  /-- The rays that continue the cores inside the spheres. -/
  | radial {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v τ ν : Space}
      (h : V.region.IsFrame (φ e) g v τ ν) (hv : ‖v‖ = ρ φ e) {a : ℝ} (ha : ρ' φ e ≤ a * ρ φ e)
      (ha' : a ≤ 1) : IsShrunkPoint (φ e (a • v)) (fderiv ℝ (φ e) v τ) (fderiv ℝ (φ e) v ν)
  /-- The legs from the bottom of the cube to the coupons of the handles on the floor. -/
  | floor {i : ℕ} (hi : i < s) {e : Bool} {z : ℝ} (hz : -1 ≤ z)
      (hz' : z ≤ -(ρ' (standardFoot i 0) e / 8)) :
      IsShrunkPoint (raise z (standardFoot i 0 e 0)) (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 1 (-1))
  /-- The legs from the coupons of the handles on the ceiling to the top of the cube. -/
  | ceiling {i : ℕ} (hi : i < t) {e : Bool} {z : ℝ}
      (hz : ρ' (standardFoot i V.height) e / 8 ≤ z) (hz' : z ≤ 1) :
      IsShrunkPoint (raise z (standardFoot i V.height e 0)) (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 1 (-1))

/-- The points of the outer legs up to the small coupons. -/
theorem isShrunkPoint_outerPoint (l : OuterLeg s t) {z : ℝ}
    (hz : outward l.1.1 * z ∈ Icc (ρ' (V.legFoot l).1 (V.legFoot l).2 / 8) 1) :
    V.IsShrunkPoint ρ ρ' g (V.outerPoint l z) (EuclideanSpace.single 2 1)
      (EuclideanSpace.single 1 (-1)) := by
  obtain ⟨⟨top, i, d⟩, hi⟩ := l
  cases top
  · simp [outward, legFoot] at hz
    exact .floor hi (by linarith [hz.2]) (le_neg.1 hz.1)
  · simp [outward, legFoot] at hz
    exact .ceiling hi hz.1 hz.2

/-- The ribbons outside the spheres of the cut do not change. -/
theorem IsPicturePoint.isShrunkPoint (h : V.IsPicturePoint ρ g p τ ν)
    (hle : ∀ φ ∈ V.region.feet, ∀ e, ρ' φ e ≤ ρ φ e) : V.IsShrunkPoint ρ ρ' g p τ ν := by
  obtain ⟨h, hp⟩ | ⟨l, z, hz, rfl, rfl, rfl⟩ := isPicturePoint_iff.1 h
  · exact .outside h hp
  · exact isShrunkPoint_outerPoint l ⟨by linarith [hz.1, hle _ (V.legFoot l).1.2 (V.legFoot l).2],
      hz.2⟩

/-- The ribbons are continued along rays. -/
theorem IsPicturePoint.isShrunkPoint_smul (hρ : V.IsCut ρ) (hφ : φ ∈ V.region.feet)
    (h : V.IsPicturePoint ρ g (φ e v) τ ν) (hv : ‖v‖ = ρ φ e) {l : ℝ} (hl : ρ' φ e ≤ l * ρ φ e)
    (hl' : l ≤ 1) : V.IsShrunkPoint ρ ρ' g (φ e (l • v)) τ ν := by
  have hr := hρ.mem φ hφ e
  have hv2 : v ∈ closedBall (0 : Space) 2 := mem_closedBall_zero_iff.2 (by linarith [hr.2])
  obtain ⟨hf, -⟩ | ⟨l', z, hz, hv', rfl, rfl⟩ := isPicturePoint_iff.1 h
  · obtain ⟨τ', ν', hf', rfl, rfl⟩ := hf.exists_ball hφ hv2
    exact .radial hφ hf' hv hl hl'
  · obtain ⟨h1, h2, -, hn, hl''⟩ := eq_of_outerPoint_eq l' (by
      linarith [hz.1, (hρ.mem _ (V.legFoot l').1.2 (V.legFoot l').2).1]) hφ hv2 hv'
    rw [hl'']
    refine isShrunkPoint_outerPoint l' ?_
    rw [← h1, ← h2, mul_left_comm, show outward l'.1.1 * z = ρ φ e / 8 by linarith]
    constructor
    · linarith
    · nlinarith [hr.1, hr.2]

/-- Every point of the ribbons lies on the picture or on a ray inside the sphere of the foot whose
coupon is contracted. -/
theorem IsShrunkPoint.isPicturePoint_or (hρ : V.IsCut ρ) (hφ : φ ∈ V.region.feet)
    (h0 : 0 < ρ' φ e)
    (hother : ∀ ψ ∈ V.region.feet, ∀ d, (ψ, d) ≠ (φ, e) → ρ' ψ d = ρ ψ d)
    (h : V.IsShrunkPoint ρ ρ' g p τ ν) : V.IsPicturePoint ρ g p τ ν ∨ ∃ v, ∃ l : ℝ, 0 < l ∧
      ‖v‖ = ρ φ e ∧ ρ' φ e ≤ l * ρ φ e ∧ l ≤ 1 ∧ p = φ e (l • v) ∧
        V.IsPicturePoint ρ g (φ e v) τ ν := by
  have hr := hρ.mem φ hφ e
  have hleg : ∀ (l : OuterLeg s t) (z : ℝ),
      outward l.1.1 * z ∈ Icc (ρ' (V.legFoot l).1 (V.legFoot l).2 / 8) 1 →
      V.IsPicturePoint ρ g (V.outerPoint l z) (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 1 (-1)) ∨ ∃ v, ∃ a : ℝ, 0 < a ∧ ‖v‖ = ρ φ e ∧ ρ' φ e ≤ a * ρ φ e ∧
          a ≤ 1 ∧ V.outerPoint l z = φ e (a • v) ∧ V.IsPicturePoint ρ g (φ e v)
            (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 (-1)) := fun l z hz => by
    by_cases hl : ((V.legFoot l).1.1, (V.legFoot l).2) = (φ, e)
    swap
    · rw [hother _ (V.legFoot l).1.2 _ hl] at hz
      exact Or.inl (V.isPicturePoint_outerPoint ρ g l hz)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hl
    dsimp only at *
    set r := ρ (V.legFoot l).1 (V.legFoot l).2
    by_cases hz' : r / 8 ≤ outward l.1.1 * z
    · exact Or.inl (V.isPicturePoint_outerPoint ρ g l ⟨hz', hz.2⟩)
    have hz0 : 0 < outward l.1.1 * z := by linarith [hz.1]
    have hr0 : 0 < r := by linarith [hr.1]
    set a := 8 * (outward l.1.1 * z) / r with ha
    have ha0 : 0 < a := by positivity
    have har : a * r = 8 * (outward l.1.1 * z) := div_mul_cancel₀ _ hr0.ne'
    refine Or.inr ⟨a⁻¹ • EuclideanSpace.single 2 (8 * z), a, ha0, ?_, by linarith [hz.1], ?_, ?_,
      ?_⟩
    · rw [norm_smul, norm_single_outward hz0, ← har, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel_left₀ ha0.ne']
    · rw [ha, div_le_one hr0]
      linarith
    · rw [smul_smul, mul_inv_cancel₀ ha0.ne', ← outerPoint_mul, one_mul]
    · rw [← outerPoint_mul]
      refine V.isPicturePoint_outerPoint ρ g l ?_
      rw [mul_left_comm, show outward l.1.1 * z = a * (r / 8) by linarith,
        inv_mul_cancel_left₀ ha0.ne']
      exact ⟨le_rfl, by linarith [hr.2]⟩
  induction h with
  | outside h hp => exact Or.inl (.outside h hp)
  | @radial ψ hψ d v τ ν hf hv a ha ha' =>
    have hr' := hρ.mem ψ hψ d
    have h1 : V.IsPicturePoint ρ g (ψ d v) (fderiv ℝ (ψ d) v τ) (fderiv ℝ (ψ d) v ν) :=
      .outside (Region.IsFrame.apply (a := id) hf (V.region.isFeet.contDiff ψ hψ d))
        (apply_notMem_balls hρ hψ (mem_closedBall_zero_iff.2 (by linarith [hr'.2])) hv.ge)
    by_cases h2 : (ψ, d) = (φ, e)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
      exact Or.inr ⟨v, a, pos_of_mul_pos_left (h0.trans_le ha) (by linarith [hr'.1]), hv, ha, ha',
        rfl, h1⟩
    · rw [hother ψ hψ d h2] at ha
      have h3 : a = 1 := ha'.antisymm (le_of_mul_le_mul_right (by linarith)
        (show 0 < ρ ψ d by linarith [hr'.1]))
      rw [h3, one_smul]
      exact Or.inl h1
  | @floor i hi d z hz hz' =>
    exact hleg ⟨(false, i, d), hi⟩ z (by simp [outward, legFoot]; constructor <;> linarith)
  | @ceiling i hi d z hz hz' =>
    exact hleg ⟨(true, i, d), hi⟩ z (by simp [outward, legFoot]; constructor <;> linarith)

variable {C : Type*} [Category C] (X : C) (u : AttachingMap → Bool → Arrow C)

variable (V ρ ρ' g) in
/-- The picture of the family of bands `g` at the cut `ρ`, when its coupons are contracted to the
radii `ρ'` and their legs are continued along rays. -/
def shrunkPicture : Figure C :=
  ({z | ∃ p τ ν, V.IsShrunkPoint ρ ρ' g p τ ν ∧ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ,
    z = (toCube V.height p, a • fderiv ℝ (toCube V.height) p τ,
      b • fderiv ℝ (toCube V.height) p ν + k • fderiv ℝ (toCube V.height) p τ, X)},
    {w | ∃ φ ∈ V.region.feet, ∃ e, w =
      (unitSquare.domRestrict fun q =>
        toCube V.height (φ e (couponSquare (ρ' φ e) e q)), u φ e)})

/-- **The contraction of a coupon.**  A ball round an upright foot is contracted.  Then the picture
becomes the picture with the smaller coupon. -/
theorem IsStraight.exists_shrunkPicture_eq (hg : V.IsStraight ρ g) (hφ : φ ∈ V.region.feet)
    (hup : IsUprightFoot φ e r₀) (h0 : 0 < ρ' φ e) (hle : ρ' φ e ≤ ρ φ e)
    (hother : ∀ ψ ∈ V.region.feet, ∀ d, (ψ, d) ≠ (φ, e) → ρ' ψ d = ρ ψ d) :
    ∃ κ ∈ Ico (0 : ℝ) 1, ∃ a b, ρ φ e < a ∧ a < b ∧ b < 2 ∧
      V.shrunkPicture ρ ρ' g X u = (V.picture ρ g X u).map (inCube V.height V.height
        (KirbyValue.contraction (φ e 0) κ (r₀ * a) (r₀ * b) 1)) := by
  have hr := hg.isCut.mem φ hφ e
  have hr0 : 0 < ρ φ e := by linarith [hr.1]
  obtain ⟨δ, hδ, hδ2, hray⟩ := hg.exists_picture_ray hφ hup
  have hκ : 1 - ρ' φ e / ρ φ e ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 ((div_le_one hr0).2 hle), by linarith [div_pos h0 hr0]⟩
  refine ⟨_, hκ, ρ φ e + δ / 3, ρ φ e + 2 * δ / 3, by linarith, by linarith, by linarith, ?_⟩
  set κ := 1 - ρ' φ e / ρ φ e with hκρ
  have ha : 0 < r₀ * (ρ φ e + δ / 3) := mul_pos hup.1 (by linarith)
  have hab : r₀ * (ρ φ e + δ / 3) < r₀ * (ρ φ e + 2 * δ / 3) :=
    mul_lt_mul_of_pos_left (by linarith) hup.1
  set θ := KirbyValue.contraction (φ e 0) κ (r₀ * (ρ φ e + δ / 3)) (r₀ * (ρ φ e + 2 * δ / 3)) 1
    with hθ
  have hid : ∀ p, r₀ * (ρ φ e + 2 * δ / 3) < ‖p - φ e 0‖ → θ =ᶠ[𝓝 p] id := fun p hp => by
    filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
      (lt_mem_nhds hp)] with q hq
    exact KirbyValue.contraction_of_le_norm ha.le hab hq.le
  have hle' : ∀ ψ ∈ V.region.feet, ∀ d, ρ' ψ d ≤ ρ ψ d := fun ψ hψ d => by
    by_cases h : (ψ, d) = (φ, e)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact hle
    · exact (hother ψ hψ d h).le
  -- the points of the picture
  have h1 : ∀ p τ ν, V.IsPicturePoint ρ g p τ ν → ∃ τ' ν', V.IsShrunkPoint ρ ρ' g (θ p) τ' ν' ∧
      SameRibbon τ' ν' (fderiv ℝ θ p τ) (fderiv ℝ θ p ν) := by
    intro p τ ν hp
    by_cases hpb : r₀ * (ρ φ e + 2 * δ / 3) < ‖p - φ e 0‖
    · rw [(hid p hpb).eq_of_nhds, (hid p hpb).fderiv_eq, fderiv_id]
      exact ⟨τ, ν, hp.isShrunkPoint hle', .refl _ _⟩
    obtain ⟨v, hv, rfl⟩ := hup.exists_eq (by linarith) (not_lt.1 hpb)
    obtain ⟨h3, h4, h5⟩ := hray v τ ν (by linarith) hp
    have hs := sameRibbon_fderiv_contraction (ν := ν) ha.le hab hκ h4
    have hf := KirbyValue.factor_pos hκ ⟨zero_le_one, le_rfl⟩ (r₀ * (ρ φ e + δ / 3))
      (r₀ * (ρ φ e + 2 * δ / 3)) (φ e v - φ e 0)
    have hf' := KirbyValue.plateau_mem (r₀ * (ρ φ e + δ / 3)) (r₀ * (ρ φ e + 2 * δ / 3))
      (φ e v - φ e 0)
    set f := 1 - 1 * κ * KirbyValue.plateau (r₀ * (ρ φ e + δ / 3)) (r₀ * (ρ φ e + 2 * δ / 3))
      (φ e v - φ e 0) with hfdef
    have hf1 : f ≤ 1 := by nlinarith [mul_nonneg hκ.1 hf'.1]
    have hfκ : ρ' φ e / ρ φ e ≤ f := by nlinarith [mul_nonneg hκ.1 (sub_nonneg.2 hf'.2)]
    have hfv : f * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hf1
    have hρf : ρ' φ e ≤ f * ‖v‖ := by
      rw [div_le_iff₀ hr0] at hfκ
      exact hfκ.trans (mul_le_mul_of_nonneg_left h3 hf.le)
    rw [show θ (φ e v) = φ e (f • v) from (hup.apply_smul (by linarith) (by
      rw [norm_smul, Real.norm_of_nonneg hf.le]
      linarith)).symm]
    by_cases hfρ : ρ φ e ≤ f * ‖v‖
    · obtain ⟨τ', ν', h6, h7⟩ := h5 f hf hfρ (by linarith)
      exact ⟨τ', ν', h7.isShrunkPoint hle', h6.symm.trans hs⟩
    · have hv0 : 0 < ‖v‖ := by linarith
      obtain ⟨τ', ν', h6, h7⟩ := h5 (ρ φ e / ‖v‖) (div_pos hr0 hv0)
        (by rw [div_mul_cancel₀ _ hv0.ne']) (by rw [div_mul_cancel₀ _ hv0.ne']; linarith)
      have h8 := h7.isShrunkPoint_smul (ρ' := ρ') (l := f * ‖v‖ / ρ φ e) hg.isCut hφ
        (by rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv0.ne'])
        (by rwa [div_mul_cancel₀ _ hr0.ne']) ((div_le_one hr0).2 (not_le.1 hfρ).le)
      rw [smul_smul, div_mul_div_cancel₀ hr0.ne', mul_div_cancel_right₀ _ hv0.ne'] at h8
      exact ⟨τ', ν', h8, h6.symm.trans hs⟩
  have hback : ∀ v τ ν, ‖v‖ < ρ φ e + δ → V.IsPicturePoint ρ g (φ e v) τ ν → ∀ l > (0 : ℝ),
      ρ' φ e ≤ l * ‖v‖ → l * ‖v‖ ≤ ρ φ e + 2 * δ / 3 → ∃ p' τ' ν', V.IsPicturePoint ρ g p' τ' ν' ∧
        θ p' = φ e (l • v) ∧ SameRibbon (fderiv ℝ θ p' τ') (fderiv ℝ θ p' ν') τ ν := by
    intro v τ ν hv hp l hl h3 h4
    have hlv : ‖l • v‖ = l * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
    have hn := hup.norm_sub (v := l • v) (by linarith)
    rw [hlv] at hn
    obtain ⟨m, hm, h5, h6, h7⟩ := KirbyValue.exists_contraction_eq (c := φ e 0) (p := φ e (l • v))
      (r := r₀ * ρ φ e) (mul_pos hup.1 hr0) (mul_le_mul_of_nonneg_left (by linarith) hup.1.le) hab
      hκ (by
        rw [hn, hκρ, sub_sub_cancel, mul_left_comm, div_mul_cancel₀ _ hr0.ne']
        exact mul_le_mul_of_nonneg_left h3 hup.1.le)
      (by rw [hn]; exact mul_le_mul_of_nonneg_left h4 hup.1.le)
    rw [hn, mul_left_comm] at h5 h6
    have h8 : ρ φ e ≤ m * l * ‖v‖ := by
      rw [mul_assoc]
      exact le_of_mul_le_mul_left h5 hup.1
    have h9 : m * l * ‖v‖ ≤ ρ φ e + 2 * δ / 3 := by
      rw [mul_assoc]
      exact le_of_mul_le_mul_left h6 hup.1
    have hmlv : ‖(m * l) • v‖ = m * l * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hm hl).le]
    obtain ⟨τ', ν', h10, h11⟩ := (hray v τ ν hv hp).2.2 (m * l) (mul_pos hm hl) h8 (by linarith)
    refine ⟨_, τ', ν', h11, ?_, (sameRibbon_fderiv_contraction ha.le hab hκ
      (hray _ _ _ (by linarith) h11).2.1).symm.trans h10.symm⟩
    rw [mul_smul, hup.apply_smul (v := l • v) (by linarith) (by rw [← mul_smul]; linarith)]
    exact h7
  have h2 : ∀ p τ ν, V.IsShrunkPoint ρ ρ' g p τ ν → ∃ p' τ' ν', V.IsPicturePoint ρ g p' τ' ν' ∧
      θ p' = p ∧ SameRibbon (fderiv ℝ θ p' τ') (fderiv ℝ θ p' ν') τ ν := by
    intro p τ ν hp
    obtain hp | ⟨v, l, hl, hv, h3, h4, rfl, h5⟩ := hp.isPicturePoint_or hg.isCut hφ h0 hother
    · by_cases hpb : r₀ * (ρ φ e + 2 * δ / 3) < ‖p - φ e 0‖
      · refine ⟨p, τ, ν, hp, (hid p hpb).eq_of_nhds, ?_⟩
        rw [(hid p hpb).fderiv_eq, fderiv_id]
        exact .refl _ _
      obtain ⟨v, hv, rfl⟩ := hup.exists_eq (by linarith) (not_lt.1 hpb)
      have h3 := hback v τ ν (by linarith) hp 1 one_pos (by
        linarith [(hray v τ ν (by linarith) hp).1]) (by linarith)
      rwa [one_smul] at h3
    · exact hback v τ ν (by linarith) h5 l hl (by rwa [hv]) (by rw [hv]; nlinarith)
  -- the coupons
  have h3 : ∀ ψ ∈ V.region.feet, ∀ d, ∀ q ∈ unitSquare,
      θ (ψ d (couponSquare (ρ ψ d) d q)) = ψ d (couponSquare (ρ' ψ d) d q) := by
    intro ψ hψ d q hq
    have hr' := hg.isCut.mem ψ hψ d
    have hw := norm_couponSquare_le (r := ρ ψ d) (by linarith [hr'.1]) d hq
    by_cases h : (ψ, d) = (φ, e)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      have h4 : 1 - 1 * κ = ρ' ψ d / ρ ψ d := by rw [hκρ]; ring
      have h5 : (1 - 1 * κ) • couponSquare (ρ ψ d) d q = couponSquare (ρ' ψ d) d q := by
        rw [h4, ← couponSquare_mul, div_mul_cancel₀ _ hr0.ne']
      refine (KirbyValue.contraction_of_norm_le ha.le hab ?_).trans ?_
      · rw [hup.norm_sub (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) hup.1.le
      · rw [← h5, ← hup.apply_smul (by linarith)]
        rw [h5]
        exact (norm_couponSquare_le h0.le d hq).trans (by linarith)
    · rw [hother ψ hψ d h]
      exact (hid _ (hup.lt_norm_sub hφ hψ h (by linarith [hr'.2]) (by linarith))).eq_of_nhds
  have hθd : ContDiff ℝ ∞ θ := (KirbyValue.contDiff_contraction (φ e 0) κ _ _).comp
    (contDiff_const.prodMk contDiff_id)
  refine Prod.ext (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨p, τ, ν, hp, a', ha', b', hb', k, rfl⟩
    obtain ⟨p', τ', ν', hp', rfl, A, hA, B, hB, K, rfl, rfl⟩ := h2 p τ ν hp
    refine ⟨_, ⟨p', τ', ν', hp', a' * A, mul_pos ha' hA, b' * B, mul_pos hb' hB, b' * K + k * A,
      rfl⟩, ?_⟩
    simp only [inCube_toCube V.height_pos, map_add, map_smul, fderiv_inCube V.height_pos _ hθd]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> dsimp only <;> module
  · rintro _ ⟨_, ⟨p, τ, ν, hp, a', ha', b', hb', k, rfl⟩, rfl⟩
    obtain ⟨τ', ν', hp', A, hA, B, hB, K, h4, h5⟩ := h1 p τ ν hp
    refine ⟨θ p, τ', ν', hp', a' * A, mul_pos ha' hA, b' * B, mul_pos hb' hB, b' * K + k * A, ?_⟩
    simp only [inCube_toCube V.height_pos, map_add, map_smul, fderiv_inCube V.height_pos _ hθd, h4,
      h5]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> dsimp only <;> module
  · rintro _ ⟨ψ, hψ, d, rfl⟩
    refine ⟨_, ⟨ψ, hψ, d, rfl⟩, Prod.ext (funext fun q => ?_) rfl⟩
    exact (inCube_toCube V.height_pos _ _ _).trans (congrArg _ (h3 ψ hψ d q q.2))
  · rintro _ ⟨_, ⟨ψ, hψ, d, rfl⟩, rfl⟩
    refine ⟨ψ, hψ, d, Prod.ext (funext fun q => ?_) rfl⟩
    exact (inCube_toCube V.height_pos _ _ _).trans (congrArg _ (h3 ψ hψ d q q.2))

variable [MonoidalCategory C] [RightRigidCategory C] {X u}

/-- **The coupon of a picture can be made smaller.**  A picture can be deformed in such a way that
the coupon of one upright foot is contracted and its legs are continued along rays. -/
theorem IsDrawn.exists_shrunk {M : Diagram (footBoundary X s) (footBoundary X t)}
    (hM : V.IsDrawn ρ g X u M) (hg : V.IsStraight ρ g) (hφ : φ ∈ V.region.feet)
    (hup : IsUpright φ) (h0 : 0 < ρ' φ e) (hle : ρ' φ e ≤ ρ φ e)
    (hother : ∀ ψ ∈ V.region.feet, ∀ d, (ψ, d) ≠ (φ, e) → ρ' ψ d = ρ ψ d) :
    ∃ M' : Diagram (footBoundary X s) (footBoundary X t), M.IsDeformableTo M' ∧
      M'.figure = V.shrunkPicture ρ ρ' g X u := by
  obtain ⟨r₀, hr₀⟩ := hup.exists_isUprightFoot e
  obtain ⟨κ, hκ, a, b, ha, hab, hb, hfig⟩ := hg.exists_shrunkPicture_eq X u hφ hr₀ h0 hle hother
  have hr := hg.isCut.mem φ hφ e
  have ha' : 0 < r₀ * a := mul_pos hr₀.1 (by linarith [hr.1])
  have hab' : r₀ * a < r₀ * b := mul_lt_mul_of_pos_left hab hr₀.1
  let θ : ℝ → Space → Space := KirbyValue.contraction (φ e 0) κ (r₀ * a) (r₀ * b)
  have hsupp : M.support ⊆ column := fun q hq =>
    (M.mem_openSquare_and_mem_Icc_of_mem_support hq).1
  have hθd : ∀ r, ContDiff ℝ ∞ (θ r) := fun r =>
    (KirbyValue.contDiff_contraction (φ e 0) κ _ _).comp (contDiff_const.prodMk contDiff_id)
  have hcomp : IsCompact (toCube V.height '' closedBall (φ e 0) (r₀ * b)) :=
    (isCompact_closedBall _ _).image (contDiff_toCube _).continuous
  have hex : ∃ M' : Diagram (footBoundary X s) (footBoundary X t), M.IsDeformableTo M' ∧
      M'.figure = M.figure.map (inCube V.height V.height (θ 1)) := by
    refine KirbyValue.exists_isDeformableTo_of_localMotion M
      (f := fun r => inCube V.height V.height (θ r)) isOpen_column hsupp
      ((contDiff_toCube _).comp_contDiffOn
        ((KirbyValue.contDiff_contraction (φ e 0) κ (r₀ * a) (r₀ * b)).comp_contDiffOn
          (contDiff_fst.contDiffOn.prodMk ((contDiffOn_fromCube _).comp contDiff_snd.contDiffOn
            fun _ hx => hx.2)))) (fun q hq => ?_) hcomp.isClosed.isOpen_compl (fun r q hq => ?_)
      (fun r hr => (injOn_inCube V.height_pos V.height_pos
        (KirbyValue.injective_contraction hab' ha'.le hκ hr)).mono hsupp)
      (fun r hr q hq => ?_) (fun r hr q hq => ?_) fun i q hq => ?_
    · rw [inCube, show θ 0 _ = _ from KirbyValue.contraction_zero _ _ _ _ _,
        toCube_fromCube V.height_pos hq]
    · rw [inCube, show θ r _ = _ from KirbyValue.contraction_of_le_norm ha'.le hab'
        (not_lt.1 fun h => hq.1 ⟨_, mem_closedBall_iff_norm.2 h.le,
          toCube_fromCube V.height_pos hq.2⟩), toCube_fromCube V.height_pos hq.2]
    · obtain ⟨p, rfl⟩ : ∃ p, toCube V.height p = q := ⟨_, toCube_fromCube V.height_pos (hsupp hq)⟩
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨w, rfl⟩ := (bijective_fderiv_toCube V.height_pos p).2 v
      rw [fderiv_inCube V.height_pos _ (hθd r)] at hv
      have h1 := (bijective_fderiv_toCube V.height_pos _).1 (hv.trans (map_zero _).symm)
      rw [KirbyValue.injective_fderiv_contraction ha'.le hab' hκ hr p (h1.trans (map_zero _).symm),
        map_zero]
    · by_cases hqZ : q ∈ toCube V.height '' closedBall (φ e 0) (r₀ * b)
      · obtain ⟨p, hp, rfl⟩ := hqZ
        refine Or.inl ?_
        obtain ⟨v, hv, h⟩ := hr₀.exists_eq hb.le ((KirbyValue.norm_contraction_sub_le hκ hr
          (r₀ * a) (r₀ * b) p).trans (mem_closedBall_iff_norm.1 hp))
        rw [inCube_toCube V.height_pos, show θ r p = φ e v from h.symm]
        exact toCube_mem_openCube_of_mem_feet hφ e (mem_closedBall_zero_iff.2 (hv.trans hb.le))
      · exact Or.inr hqZ
    · have hi : (unitSquare.domRestrict (M.plaque i), Arrow.mk (M.colouring.coupon i)) ∈
          (V.picture ρ g X u).2 := hM ▸ mem_range_self i
      obtain ⟨ψ, hψ, d, he⟩ := hi
      have hq' : M.plaque i q = toCube V.height (ψ d (couponSquare (ρ ψ d) d q)) :=
        congrFun (congrArg Prod.fst he) ⟨q, hq⟩
      have hr' := hg.isCut.mem ψ hψ d
      have hw := norm_couponSquare_le (r := ρ ψ d) (by linarith [hr'.1]) d hq
      have hup := M.plaque_upward i q hq
      obtain ⟨w, hw'⟩ := (bijective_fderiv_toCube V.height_pos
        (ψ d (couponSquare (ρ ψ d) d q))).2 (fderiv ℝ (M.plaque i) q (0, 1))
      rw [← hw', fderiv_toCube] at hup
      rw [hq', ← hw', fderiv_inCube V.height_pos _ (hθd 1), fderiv_toCube]
      have hl : ∃ l > (0 : ℝ), fderiv ℝ (θ 1) (ψ d (couponSquare (ρ ψ d) d q)) w = l • w := by
        by_cases h : (ψ, d) = (φ, e)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          have h1 : ‖ψ d (couponSquare (ρ ψ d) d q) - ψ d 0‖ < r₀ * a := by
            rw [hr₀.norm_sub (by linarith)]
            exact mul_lt_mul_of_pos_left (by linarith) hr₀.1
          have h2 : θ 1 =ᶠ[𝓝 (ψ d (couponSquare (ρ ψ d) d q))]
              fun p => ψ d 0 + (1 - 1 * κ) • (p - ψ d 0) := by
            filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
              (gt_mem_nhds h1)] with p hp
            exact KirbyValue.contraction_of_norm_le ha'.le hab' hp.le
          refine ⟨1 - 1 * κ, by linarith [hκ.2], ?_⟩
          have h3 : HasFDerivAt (fun p => ψ d 0 + (1 - 1 * κ) • (p - ψ d 0))
              ((1 - 1 * κ) • ContinuousLinearMap.id ℝ Space) (ψ d (couponSquare (ρ ψ d) d q)) :=
            (((hasFDerivAt_id _).sub_const (ψ d 0)).const_smul (1 - 1 * κ)).const_add (ψ d 0)
          rw [h2.fderiv_eq, h3.fderiv]
          rfl
        · have h1 : θ 1 =ᶠ[𝓝 (ψ d (couponSquare (ρ ψ d) d q))] id := by
            filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
              (lt_mem_nhds (hr₀.lt_norm_sub hφ hψ h (by linarith [hr'.2]) hb.le))] with p hp
            exact KirbyValue.contraction_of_le_norm ha'.le hab' hp.le
          exact ⟨1, one_pos, by rw [h1.fderiv_eq, fderiv_id, one_smul]; rfl⟩
      obtain ⟨l, hl, hlw⟩ := hl
      rw [hlw]
      exact (mul_pos hl hup).trans_eq (mul_div_assoc _ _ _).symm
  obtain ⟨M', hM', hfig'⟩ := hex
  exact ⟨M', hM', hfig'.trans ((congrArg _ hM).trans hfig.symm)⟩

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
