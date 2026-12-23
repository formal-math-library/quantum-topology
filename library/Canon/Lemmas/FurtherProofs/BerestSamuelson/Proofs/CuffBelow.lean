/-
A cuff slides round the lower part of a plat and of an outline.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.FootRing
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineLink

/-!
# A cuff slides round the lower part of a plat

Before the plat is moved by its plane diffeomorphism, one of its lower arcs and the bottom edge of
an outline stand in the plane `x = -1`, side by side. A ring that passes through this plane in a
point inside the outline and a point outside the arc goes round both, and it may move as long as it
does so.

## Main result

* `Canon.PlatModel.spaceClass_baseCuff_eq`: the base cuff slides to the cuff at the other foot.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}

/-! ### The outline and the plat below the plane -/

/-- Below the plane an outline stands in the plane `x = -1`, moved by the plane diffeomorphism, and
its sides are near the arcs of the plat. -/
theorem exists_proj_eq_of_mem_outline {c : Bool}
    {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hv : v ∈ outline f g (topAngle c)) (h : v.proj 2 < 0) :
    ∃ y z, v.proj = planeLift f !₂[-1, y, z] ∧ |y| ≤ 199 / 200 ∧ -1 ≤ z ∧
      (z = sin (π + 1 / 16) → 99 / 100 < |y|) := by
  rw [outline_eq] at hv
  obtain ⟨t, rfl⟩ := hv
  have h3 : sin (rectangleAngle (topAngle c) t) < 0 :=
    outlinePoint_apply_two (f := f) (g := g) _ t ▸ h
  have ha := Icc_subset_Ioo_zero_pi (topAngle_mem c)
  obtain ⟨h1, h2⟩ := rectangleAngle_mem ha.2.le t
  have hside := rectangle_cases (topAngle c) t
  set φ := rectangleAngle (topAngle c) t with hφ
  set y := rectangleSide t with hy
  have hπ : π < φ := by
    by_contra! h4
    exact h3.not_ge (sin_nonneg_of_nonneg_of_le_pi (ha.1.le.trans h1) h4)
  have h4 : |1 * sin φ| ≤ 1 / 4 := by
    rw [one_mul, abs_of_neg h3]
    linarith [neg_le_sin ⟨ha.1.le.trans h1, h2⟩]
  have h5 : axialCoord φ 1 = -1 := by
    have h6 := sq_axialCoord_sub_one_mul h4
    rw [one_pow, sub_self, mul_eq_zero, or_iff_left (by nlinarith [abs_le.1 h4]), sub_eq_zero,
      sq_eq_one_iff] at h6
    refine h6.resolve_left fun h7 => ?_
    have h8 : 0 < cos (φ - π) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
    rw [cos_sub_pi] at h8
    rw [axialCoord, one_mul, one_mul] at h7
    nlinarith [verticalStretch_pos (sin φ)]
  refine ⟨y, 1 * sin φ, ?_, hside.elim And.right And.left, by rw [one_mul]; exact neg_one_le_sin φ,
    fun h6 => ?_⟩
  · show liftBelow f g (straighten (axialPoint φ 1 y)) = _
    have h6 : straighten (axialPoint φ 1 y) 2 = sin φ := one_mul _
    rw [liftBelow, if_pos (h6.trans_lt h3), straighten_axialPoint, h5]
  · have h7 : φ = π + 1 / 16 := by
      have h8 : sin (φ - π) = sin (1 / 16) := by
        rw [sin_sub_pi, ← one_mul (sin φ), h6, add_comm, sin_add_pi, neg_neg]
      have := injOn_sin ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ h8
      linarith
    rcases hside with h8 | ⟨-, h8 | h8⟩
    · exact h8.1
    · linarith [ha.2]
    · linarith

/-- The stretched circles lie between the vertical lines over the feet. -/
theorem verticalStretch_sq_mul_le (z : ℝ) : verticalStretch z ^ 2 * (1 - z ^ 2) ≤ 1 := by
  have h1 : heightCutoff (z ^ 2) ≤ z ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg z) (smoothTransition.le_one _)
  have h2 := one_sub_heightCutoff_pos z
  rw [verticalStretch, inv_pow, sq_sqrt h2.le, inv_mul_le_iff₀ h2]
  linarith

/-- Below the plane the plat stands in the planes `x = -1` and `x = 1`, moved by the plane
diffeomorphism. -/
theorem of_planeLift_mem_platSet {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 < 0)
    (h : planeLift f q ∈ platSet (quarterTurn.trans f)) :
    q 0 ^ 2 = 1 ∧ q 1 ^ 2 ≤ 1 ∧ -1 ≤ q 2 ∧ (-(1 / 4) ≤ q 2 → q 1 ^ 2 = 1) := by
  obtain ⟨w, ⟨h1, h2⟩, e⟩ : ∃ w ∈ cups, lowerMap (quarterTurn.trans f) w = planeLift f q := by
    rcases h with ⟨w, ⟨-, hw⟩, e⟩ | ⟨w, ⟨hw, -⟩, e⟩
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
      exact absurd hq (not_lt.2 ((show w 2 = q 2 from this) ▸ hw))
    · exact ⟨w, hw, e⟩
  have e' : !₂[-w 1, verticalStretch (w 2) * w 0, w 2] = q :=
    (planeLift f).injective (Eq.trans rfl e)
  have h3 := verticalStretch_sq_mul_le (w 2)
  have h4 : w 0 ^ 2 = 1 - w 2 ^ 2 := by linarith
  subst e'
  refine ⟨by simpa using h2, ?_, ?_, fun h5 => ?_⟩
  · show (verticalStretch (w 2) * w 0) ^ 2 ≤ 1
    rwa [mul_pow, h4]
  · show -1 ≤ w 2
    nlinarith [sq_nonneg (w 0)]
  · show (verticalStretch (w 2) * w 0) ^ 2 = 1
    rw [mul_pow, h4]
    exact verticalStretch_sq (abs_le.2 ⟨h5, le_trans hq.le (by norm_num)⟩)

/-! ### The slide -/

variable {R : Type*} [CommRing R] {K : Canon.Knot} {c : Bool}
  {S : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}

/-- The ring through the plane `x = -1` in the points `p` and `q`, moved by the plane
diffeomorphism. -/
def footRing (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (p q : ℝ × ℝ) :
    Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => spaceFramedPoint (planeLift f (footPoint p q t))
    (fderiv ℝ (planeLift f) (footPoint p q t) (ringFrame p q t))

/-- A point inside the outline and a point outside the lower arc. -/
structure IsRound (p q : ℝ × ℝ) : Prop where
  inner : |p.1| ≤ 99 / 100
  inner_height : p.2 = sin (π + 1 / 16)
  outer_height : q.2 ≤ sin (π + 1 / 16)
  outer : 1 < |q.1| ∨ q.2 < -1

theorem IsRound.ne {p q : ℝ × ℝ} (h : IsRound p q) : p ≠ q := by
  rintro rfl
  rcases h.outer with h' | h'
  · linarith [h.inner]
  · linarith [h.inner_height, sin_foot]

/-- A ring through two such points is off the plat, off the outline and off the upper half space. -/
theorem IsRound.notMem {p q : ℝ × ℝ} (h : IsRound p q)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) (t : ℝ) :
    planeLift f (footPoint p q t) ∉ K.1.image ∧
      ∀ v ∈ outline f g (topAngle c) ∪ S, v.proj ≠ planeLift f (footPoint p q t) := by
  have h2 := footPoint_two_neg h.inner_height h.outer_height t
  have h0 : footPoint p q t 0 < 0 := axialCoord_foot_neg (abs_ring_radius t)
  have hs := sin_foot
  have hp := abs_le.1 h.inner
  refine ⟨fun hm => ?_, ?_⟩
  · obtain ⟨h3, h4, h5, h6⟩ := of_planeLift_mem_platSet h2 (hK ▸ hm)
    rcases footPoint_of_axialCoord_eq ((sq_eq_one_iff.1 h3).resolve_left (by linarith))
      with e | e <;> rw [e] at h4 h5 h6
    · have h7 : p.1 ^ 2 = 1 := h6 (by
        show -(1 / 4) ≤ p.2
        linarith [h.inner_height])
      nlinarith
    · have h7 : |q.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by
        rw [← sq]
        exact h4)
      exact h.outer.elim (fun h8 => h8.not_ge h7) fun h8 => h8.not_ge h5
  · rintro v (hv | hv) e
    · obtain ⟨y, z, e', hy, hz, hyz⟩ := exists_proj_eq_of_mem_outline hv (by rw [e]; exact h2)
      have h3 : footPoint p q t = !₂[-1, y, z] := (planeLift f).injective (e.symm.trans e')
      have h4 := footPoint_of_axialCoord_eq (by rw [h3]; rfl)
      rw [h3] at h4
      have hi (q : ℝ × ℝ) (h : (!₂[-1, y, z] : EuclideanSpace ℝ (Fin 3)) = !₂[-1, q.1, q.2]) :
          y = q.1 ∧ z = q.2 :=
        ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h,
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h⟩
      rcases h4 with h4 | h4 <;> obtain ⟨rfl, rfl⟩ := hi _ h4
      · have := hyz h.inner_height
        linarith [h.inner]
      · exact h.outer.elim (fun h8 => by linarith) fun h8 => h8.not_ge hz
    · have h3 := (lowerRegion_union_upperRegion_subset (hS.proj_mem hv)).1
      rw [e] at h3
      exact lt_asymm h2 h3

/-- A ring slides as long as it goes round the outline and the lower arc: its outer point may move
on the left of the arc, on the right of it and below it. -/
theorem spaceClass_union_footRing_eq (A : Rˣ) (hK : K.1.image = platSet (quarterTurn.trans f))
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S)
    (hL : IsLinkIn K.1.imageᶜ (outline f g (topAngle c) ∪ S)) {p q p' q' : ℝ × ℝ}
    (h : IsRound p q) (h' : IsRound p' q')
    (hq : q.1 < -1 ∧ q'.1 < -1 ∨ 1 < q.1 ∧ 1 < q'.1 ∨ q.2 < -1 ∧ q'.2 < -1) :
    spaceClass K R A (outline f g (topAngle c) ∪ S ∪ footRing f p q) =
      spaceClass K R A (outline f g (topAngle c) ∪ S ∪ footRing f p' q') := by
  let m (a b : ℝ × ℝ) (u : ℝ) : ℝ × ℝ := (1 - u) • a + u • b
  have hm (a b : ℝ × ℝ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => m a b z.1 := by fun_prop
  have h1 := contDiff_footPoint (hm p p') (hm q q') (contDiff_snd : ContDiff ℝ ∞ Prod.snd)
  have h2 := contDiff_ringFrame (hm p p') (hm q q') (contDiff_snd : ContDiff ℝ ∞ Prod.snd)
  have hr (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : IsRound (m p p' u) (m q q' u) := by
    have h3 := abs_le.1 h.inner
    have h4 := abs_le.1 h'.inner
    have h5 := h.outer_height
    have h6 := h'.outer_height
    have h7 := sub_nonneg.2 hu.2
    have h8 (a b : ℝ) {d : ℝ} (ha : a < d) (hb : b < d) : (1 - u) * a + u * b < d := by
      rcases hu.1.eq_or_lt with rfl | hu'
      · simpa using ha
      · nlinarith
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [m, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · nlinarith [hu.1]
    · nlinarith [hu.1]
    · rw [h.inner_height, h'.inner_height]
      ring
    · nlinarith [hu.1]
    · rcases hq with hq | hq | hq
      · exact .inl (lt_abs.2 (.inr (by linarith [h8 _ _ hq.1 hq.2])))
      · exact .inl (lt_abs.2 (.inl (by linarith [h8 _ _ (neg_lt_neg hq.1) (neg_lt_neg hq.2)])))
      · exact .inr (h8 _ _ hq.1 hq.2)
  have key := spaceClass_union_eq_of_family (R := R) (A := A) hL
    (P := fun z => planeLift f (footPoint (m p p' z.1) (m q q' z.1) z.2))
    (W := fun z => fderiv ℝ (planeLift f) (footPoint (m p p' z.1) (m q q' z.1) z.2)
      (ringFrame (m p p' z.1) (m q q' z.1) z.2))
    ((planeLift f).contDiff.comp h1)
    ((((planeLift f).contDiff.fderiv_right (by simp)).comp h1).clm_apply h2)
    (fun u hu => isSpaceKnot_comp (W := univ) (P := footPoint (m p p' u) (m q q' u))
      (V := ringFrame (m p p' u) (m q q' u)) (planeLift f).contDiff (planeLift f).injective.injOn
      (fun x _ => by
        rw [← mfderiv_eq_fderiv]
        exact ((planeLift f).mfderivToContinuousLinearEquiv (by simp) x).injective)
      (isSpaceKnot_ring (hr u hu).ne) fun t => mem_univ _)
    (fun u hu t => ((hr u hu).notMem (g := g) (c := c) hK hS t).1)
    fun u hu t => ((hr u hu).notMem hK hS t).2
  have h3 (a b : ℝ × ℝ) : m a b 0 = a ∧ m a b 1 = b := by simp [m]
  simp only [h3] at key
  exact key

/-- The cuffs at the feet `x = -1` are rings. -/
theorem cuff_eq_footRing (hf : IsFootFixing f) {y : ℝ} (hy : y ^ 2 = 1) :
    cuff y (π + 1 / 16) (1 / 100) =
      footRing f (99 / 100 * y, sin (π + 1 / 16)) (101 / 100 * y, sin (π + 1 / 16)) := by
  have hcuff : ∀ t, tangentMap (𝓡 3) (𝓡 3) straighten (spaceFramedPoint
      (axialPoint (π + 1 / 16) (1 + 1 / 100 * cos (2 * π * t)) (y + 1 / 100 * sin (2 * π * t)))
      (axialPoint (π + 1 / 16) (cos (2 * π * t)) (sin (2 * π * t)))) =
      spaceFramedPoint (footPoint (99 / 100 * y, sin (π + 1 / 16)) (101 / 100 * y, sin (π + 1 / 16))
        (-y * t)) (ringFrame (99 / 100 * y, sin (π + 1 / 16)) (101 / 100 * y, sin (π + 1 / 16))
        (-y * t)) := fun t => by
    have h1 : cos (2 * π * (-y * t)) = cos (2 * π * t) ∧
        sin (2 * π * (-y * t)) = -y * sin (2 * π * t) := by
      rcases sq_eq_one_iff.1 hy with rfl | rfl <;> simp
    rw [tangentMap_straighten_axialPoint, footPoint, ringFrame, h1.1, h1.2]
    congr 1 <;> ext i <;> fin_cases i
    · rfl
    · simp
      linear_combination -(1 / 100 * sin (2 * π * t)) * hy
    · simp
      ring
    · rfl
    · simp
      linear_combination -(sin (2 * π * t)) * hy
    · simp
  -- the plane diffeomorphism is the identity there
  have hfix (t : ℝ) : planeLift f =ᶠ[nhds (footPoint (99 / 100 * y, sin (π + 1 / 16))
      (101 / 100 * y, sin (π + 1 / 16)) t)] id := by
    have hd : Continuous fun q : EuclideanSpace ℝ (Fin 3) => (q 0 - -1) ^ 2 + (q 1 - y) ^ 2 := by
      fun_prop
    filter_upwards [hd.continuousAt.eventually_lt (continuousAt_const (y := (1 / 100 : ℝ))) (by
      set r := 1 + 1 / 100 * cos (2 * π * t) with hr
      have h0 := axialCoord_foot_neg (abs_ring_radius t)
      have h1 := sq_axialCoord_sub_one_mul (abs_mul_sin_foot_lt (abs_ring_radius t)).le
      show (axialCoord (π + 1 / 16) r - -1) ^ 2 + ((1 + sin (2 * π * t)) / 2 * (99 / 100 * y) +
        (1 - sin (2 * π * t)) / 2 * (101 / 100 * y) - y) ^ 2 < 1 / 100
      have h2 := abs_le.1 (abs_ring_radius t)
      have h3 := abs_lt.1 (abs_mul_sin_foot_lt (abs_ring_radius t))
      rw [← hr] at h0 h1 h2 h3
      set X := axialCoord (π + 1 / 16) r
      have h6 : 15 / 16 ≤ 1 - (r * sin (π + 1 / 16)) ^ 2 := by nlinarith
      have h7 : -(1 / 50) ≤ r ^ 2 - 1 ∧ r ^ 2 - 1 ≤ 21 / 1000 := ⟨by nlinarith, by nlinarith⟩
      have h4 : |X ^ 2 - 1| ≤ 1 / 40 := by
        refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra! h5 <;> nlinarith
      have h5 := abs_le.1 h4
      nlinarith [sin_sq_le_one (2 * π * t)])] with q hq
    have h1 := hf.eq_self (q 0, q 1) (-1, y) ⟨by norm_num, hy⟩ hq.le
    rw [planeLift_apply, h1]
    ext i
    fin_cases i <;> rfl
  rw [cuff, funext hcuff, footRing]
  have hy0 : -y ≠ 0 := fun h => by simp [neg_eq_zero.1 h] at hy
  refine ((mul_left_surjective₀ hy0).range_comp fun t => spaceFramedPoint
    (footPoint (99 / 100 * y, sin (π + 1 / 16)) (101 / 100 * y, sin (π + 1 / 16)) t)
    (ringFrame (99 / 100 * y, sin (π + 1 / 16)) (101 / 100 * y, sin (π + 1 / 16)) t)).trans
      (congrArg range (funext fun t => ?_))
  rw [(hfix t).eq_of_nhds, (hfix t).fderiv_eq, fderiv_id]
  rfl

/-- An outline beside a link of the regions is a link off the plat. -/
theorem isLinkIn_outline_union (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f)) (c : Bool)
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) :
    IsLinkIn K.1.imageᶜ (outline f g (topAngle c) ∪ S) :=
  ((isLinkIn_outline hf hg hK c).1.union hS (disjoint_left.2 fun _ h h' => h (.inr h'))).mono
    (union_subset (fun _ h h' => h (.inl h')) fun _ h h' =>
      disjoint_left.1 (disjoint_platSet hf.image_quarterTurn_trans) (hK ▸ h') h)

/-- **A cuff slides round the lower part of a plat**, if it also goes round the outline. -/
theorem spaceClass_baseCuff_eq (A : Rˣ) (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f)) (c : Bool)
    (hS : IsLinkIn (lowerRegion ∪ upperRegion) S) :
    spaceClass K R A (outline f g (topAngle c) ∪ baseCuff ∪ S) =
      spaceClass K R A (outline f g (topAngle c) ∪ cuff 1 (π + 1 / 16) (1 / 100) ∪ S) := by
  have hL := isLinkIn_outline_union hf hg hK c hS
  have hs := sin_foot
  have h1 : ∀ {x y z : ℝ}, |x| ≤ 99 / 100 → z ≤ sin (π + 1 / 16) → 1 < |y| ∨ z < -1 →
      IsRound (x, sin (π + 1 / 16)) (y, z) := fun hx hz h => ⟨hx, rfl, hz, h⟩
  have h2 : ∀ {y : ℝ}, y ^ 2 = 1 → |99 / 100 * y| ≤ 99 / 100 ∧ 1 < |101 / 100 * y| := fun hy => by
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
  obtain ⟨h3, h4⟩ := h2 (y := 1) (by norm_num)
  obtain ⟨h5, h6⟩ := h2 (y := -1) (by norm_num)
  rw [union_right_comm, union_right_comm _ (cuff _ _ _), baseCuff,
    cuff_eq_footRing hf (by norm_num), cuff_eq_footRing hf (by norm_num)]
  -- down, across and up again
  refine (spaceClass_union_footRing_eq A hK hS hL (h1 h5 le_rfl (.inl h6))
    (h1 (y := 101 / 100 * -1) (z := -2) h5 (by linarith) (.inl h6))
    (.inl ⟨by norm_num, by norm_num⟩)).trans ?_
  refine (spaceClass_union_footRing_eq A hK hS hL (h1 h5 (by linarith) (.inl h6))
    (h1 (y := 101 / 100 * 1) (z := -2) h3 (by linarith) (.inl h4))
    (.inr (.inr ⟨by norm_num, by norm_num⟩))).trans ?_
  exact spaceClass_union_footRing_eq A hK hS hL (h1 h3 (by linarith) (.inl h4))
    (h1 h3 le_rfl (.inl h4)) (.inr (.inl ⟨by norm_num, by norm_num⟩))

end Canon.PlatModel
