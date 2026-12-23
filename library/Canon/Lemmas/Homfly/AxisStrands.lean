/-
Framed strands along two axes of three-space, the examples for the framed Homfly skeins.
-/
import Canon.Homfly.BallSkein
import Canon.Lemmas.Knot.BallTangleCurves
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.OrientedBall

/-!
# Strands along the axes

Completions of the standard pictures of the Homfly relations to framed tangles in the ball of
radius `6`, all with their ends on the two horizontal axes, and two general facts about framed
points.
-/

noncomputable section

namespace Homfly.AxisStrands

open Set Metric Knot Knot.BallCurve
open scoped ContDiff

/-- The coordinate vector of the first axis. -/
def axisOne : EuclideanSpace ℝ (Fin 3) := vec 1 0 0

/-- The coordinate vector of the second axis. -/
def axisTwo : EuclideanSpace ℝ (Fin 3) := vec 0 1 0

/-- If the first two coordinates of a curve add up to the parameter, those of its derivative add up
to one. -/
lemma deriv_sum_of {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ t, γ t 0 + γ t 1 = t) (t : ℝ) : deriv γ t 0 + deriv γ t 1 = 1 := by
  have hd := (hγ.differentiable (by simp)).differentiableAt.hasDerivAt (x := t)
  have h0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have h1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have h' : HasDerivAt (fun s : ℝ => γ s 0 + γ s 1) (deriv γ t 0 + deriv γ t 1) t :=
    h0.add h1
  simp only [h] at h'
  exact h'.unique (hasDerivAt_id t)

/-- Curves that outside `|t| < 2` are pieces of the two horizontal axes with vertical framing,
parametrised by the sum of the first two coordinates. -/
structure Strands (n : ℕ) where
  /-- The curves. -/
  curve : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The fields along them. -/
  field : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The direction in which a curve comes in. -/
  dirIn : Fin n → EuclideanSpace ℝ (Fin 3)
  /-- The direction in which a curve goes out. -/
  dirOut : Fin n → EuclideanSpace ℝ (Fin 3)
  smooth : ∀ i, ContDiff ℝ ∞ (curve i)
  smoothField : ∀ i, ContDiff ℝ ∞ (field i)
  sum_eq : ∀ i t, curve i t 0 + curve i t 1 = t
  disjoint : ∀ i j, i ≠ j → ∀ t t', curve i t ≠ curve j t'
  eq_in : ∀ i t, t ≤ -2 → curve i t = t • dirIn i
  eq_out : ∀ i t, 2 ≤ t → curve i t = t • dirOut i
  isAxis : ∀ i, (dirIn i = axisOne ∨ dirIn i = axisTwo) ∧ (dirOut i = axisOne ∨ dirOut i = axisTwo)
  small : ∀ i t, |t| < 2 → ∀ k, |curve i t k| ≤ 3
  field_eq : ∀ i t, 2 ≤ |t| → field i t = vertical
  not_tangent : ∀ i t, ∀ a : ℝ, field i t ≠ a • deriv (curve i) t

namespace Strands

variable {n : ℕ} (S : Strands n) (i : Fin n)

/-- The direction of an axis has norm one. -/
lemma norm_axis {e : EuclideanSpace ℝ (Fin 3)} (he : e = axisOne ∨ e = axisTwo) : ‖e‖ = 1 := by
  rcases he with rfl | rfl
  exacts [norm_vec_one_zero_zero, norm_vec_zero_one_zero]

/-- The direction of an axis has inner product one with itself. -/
lemma inner_axis {e : EuclideanSpace ℝ (Fin 3)} (he : e = axisOne ∨ e = axisTwo) :
    inner ℝ e e = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_axis he, one_pow]

/-- A point of an axis at distance more than three from the origin is outside the standard cube. -/
lemma not_mem_ball_of_far {e : EuclideanSpace ℝ (Fin 3)} (he : e = axisOne ∨ e = axisTwo) {t : ℝ}
    (ht : 3 < |t|) : t • e ∉ Skein.standardBall := fun h => by
  rcases he with rfl | rfl
  · have := h 0
    simp [axisOne] at this
    linarith
  · have := h 1
    simp [axisTwo] at this
    linarith

/-- A point of an axis at distance at most three from the origin is in the standard cube. -/
lemma mem_ball_of_near {e : EuclideanSpace ℝ (Fin 3)} (he : e = axisOne ∨ e = axisTwo) {t : ℝ}
    (ht : |t| ≤ 3) : t • e ∈ Skein.standardBall := by
  intro k
  rcases he with rfl | rfl <;> fin_cases k <;> simp [axisOne, axisTwo, ht]

/-- A strand is in the standard cube exactly for the parameters in `[-3, 3]`. -/
lemma curve_mem_cube_iff (t : ℝ) : S.curve i t ∈ Skein.standardBall ↔ |t| ≤ 3 := by
  rcases lt_or_ge |t| 2 with h | h
  · exact iff_of_true (S.small i t h) (by linarith)
  · obtain ⟨e, he, hc⟩ : ∃ e, (e = axisOne ∨ e = axisTwo) ∧ S.curve i t = t • e := by
      rcases le_abs.1 h with h | h
      · exact ⟨_, (S.isAxis i).2, S.eq_out i t h⟩
      · exact ⟨_, (S.isAxis i).1, S.eq_in i t (by linarith)⟩
    rw [hc]
    refine ⟨fun hm => ?_, mem_ball_of_near he⟩
    by_contra h3
    exact not_mem_ball_of_far he (not_le.1 h3) hm

/-- The first two coordinates of the derivative of a strand add up to one. -/
lemma deriv_sum (t : ℝ) : deriv (S.curve i) t 0 + deriv (S.curve i) t 1 = 1 :=
  deriv_sum_of (S.smooth i) (S.sum_eq i) t

/-- The derivative of a strand does not vanish. -/
lemma deriv_ne_zero (t : ℝ) : deriv (S.curve i) t ≠ 0 := fun h => by
  have := S.deriv_sum i t
  simp [h] at this

/-- For the parameters in `(-6, 6)` a strand is in the open ball of radius six. -/
lemma norm_lt (t : ℝ) (ht : |t| < 6) : ‖S.curve i t‖ < 6 := by
  rcases lt_or_ge |t| 2 with h | h
  · have hk := S.small i t h
    have hsq : ‖S.curve i t‖ ^ 2 ≤ 27 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have b : ∀ k, S.curve i t k ^ 2 ≤ 9 := fun k => by
        have := sq_le_sq' (abs_le.1 (hk k)).1 (abs_le.1 (hk k)).2
        linarith
      linarith [b 0, b 1, b 2]
    nlinarith [norm_nonneg (S.curve i t)]
  · rcases le_abs.1 h with h' | h'
    · rw [S.eq_out i t h', norm_smul, norm_axis (S.isAxis i).2, mul_one]; exact ht
    · rw [S.eq_in i t (by linarith), norm_smul, norm_axis (S.isAxis i).1, mul_one]; exact ht

/-- After the parameter `2` a strand runs along its outgoing axis. -/
lemma deriv_out {t : ℝ} (ht : 2 < t) : deriv (S.curve i) t = S.dirOut i := by
  have h : S.curve i =ᶠ[nhds t] fun s => s • S.dirOut i :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => S.eq_out i s (le_of_lt hs)
  rw [h.deriv_eq]
  simpa using ((hasDerivAt_id t).smul_const (S.dirOut i)).deriv

/-- Before the parameter `-2` a strand runs along its incoming axis. -/
lemma deriv_in {t : ℝ} (ht : t < -2) : deriv (S.curve i) t = S.dirIn i := by
  have h : S.curve i =ᶠ[nhds t] fun s => s • S.dirIn i :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => S.eq_in i s (le_of_lt hs)
  rw [h.deriv_eq]
  simpa using ((hasDerivAt_id t).smul_const (S.dirIn i)).deriv

/-- The derivative of a strand that is parametrised by the unit interval. -/
lemma deriv_scaled (t : ℝ) :
    deriv (fun s => S.curve i (12 * s - 6)) t = (12 : ℝ) • deriv (S.curve i) (12 * t - 6) := by
  have hd := ((S.smooth i).differentiable (by simp)).differentiableAt.hasDerivAt
    (x := 12 * t - 6)
  have h : HasDerivAt (fun s : ℝ => 12 * s - 6) 12 t := by
    simpa using ((hasDerivAt_id t).const_mul (12 : ℝ)).sub_const 6
  exact (hd.scomp t h).deriv

/-- The strands as a framed tangle in the ball of radius `6`. -/
def tangle : FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 6
    (range fun i => (-6 : ℝ) • S.dirIn i) (range fun i => (6 : ℝ) • S.dirOut i) where
  arcs := n
  circles := 0
  arc i t := S.curve i (12 * t - 6)
  circle j := j.elim0
  arc_contDiff i := (S.smooth i).comp (by fun_prop)
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ h := by
    rw [S.deriv_scaled, smul_eq_zero] at h
    exact S.deriv_ne_zero i _ (h.resolve_left (by norm_num))
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h := by
    by_cases hii : i = i'
    · subst hii
      have := S.sum_eq i (12 * t - 6)
      rw [h, S.sum_eq] at this
      exact ⟨rfl, by linarith⟩
    · exact absurd h (S.disjoint i i' hii _ _)
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_ball i t ht := by
    rw [mem_ball_zero_iff]
    exact S.norm_lt i _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  circle_mem_ball j := j.elim0
  arc_zero_mem_sphere i := by
    rw [mem_sphere_zero_iff_norm, S.eq_in i _ (by norm_num), norm_smul,
      norm_axis (S.isAxis i).1]
    norm_num
  arc_one_mem_sphere i := by
    rw [mem_sphere_zero_iff_norm, S.eq_out i _ (by norm_num), norm_smul,
      norm_axis (S.isAxis i).2]
    norm_num
  arc_zero_transverse i := by
    rw [S.deriv_scaled, S.deriv_in i (by norm_num), S.eq_in i _ (by norm_num), sub_zero,
      real_inner_smul_left, real_inner_smul_right, inner_axis (S.isAxis i).1]
    norm_num
  arc_one_transverse i := by
    rw [S.deriv_scaled, S.deriv_out i (by norm_num), S.eq_out i _ (by norm_num), sub_zero,
      real_inner_smul_left, real_inner_smul_right, inner_axis (S.isAxis i).2]
    norm_num
  range_arc_zero := congrArg range (funext fun i => by
    show S.curve i (12 * 0 - 6) = _
    rw [S.eq_in i _ (by norm_num)]; norm_num)
  range_arc_one := congrArg range (funext fun i => by
    show S.curve i (12 * 1 - 6) = _
    rw [S.eq_out i _ (by norm_num)]; norm_num)
  arcFrame i t := S.field i (12 * t - 6)
  circleFrame j := j.elim0
  arcFrame_contDiff i := (S.smoothField i).comp (by fun_prop)
  circleFrame_contDiff j := j.elim0
  circleFrame_periodic j := j.elim0
  arcFrame_ne_smul i t _ a := by
    rw [S.deriv_scaled, smul_smul]
    exact S.not_tangent i _ _
  circleFrame_ne_smul j := j.elim0

/-- At the ends of the tangle the framing is vertical. -/
lemma tangle_ends (i : Fin S.tangle.arcs) :
    S.tangle.arcFrame i 0 = (fun _ => vertical) (S.tangle.arc i 0) ∧
      S.tangle.arcFrame i 1 = (fun _ => vertical) (S.tangle.arc i 1) :=
  ⟨S.field_eq i _ (by norm_num), S.field_eq i _ (by norm_num)⟩

/-- At a point of an axis the vertical vector is orthogonal to the radius. -/
lemma inner_vertical_smul {e : EuclideanSpace ℝ (Fin 3)} (he : e = axisOne ∨ e = axisTwo)
    (a : ℝ) : inner ℝ vertical (a • e - 0) = (0 : ℝ) := by
  rcases he with rfl | rfl <;>
    simp [vertical, axisOne, axisTwo, PiLp.inner_apply, Fin.sum_univ_three]

/-- At the ends of the tangle the vertical framing is tangent to the sphere. -/
lemma tangle_ends_tangent (i : Fin S.tangle.arcs) :
    inner ℝ vertical (S.tangle.arc i 0 - 0) = (0 : ℝ) ∧
      inner ℝ vertical (S.tangle.arc i 1 - 0) = (0 : ℝ) := by
  constructor
  · show inner ℝ vertical (S.curve i (12 * 0 - 6) - 0) = (0 : ℝ)
    rw [S.eq_in i _ (by norm_num)]
    exact inner_vertical_smul (S.isAxis i).1 _
  · show inner ℝ vertical (S.curve i (12 * 1 - 6) - 0) = (0 : ℝ)
    rw [S.eq_out i _ (by norm_num)]
    exact inner_vertical_smul (S.isAxis i).2 _

/-- The strands as admissible framed curves for any sets that are their end points. -/
def admissible {PI PO : Set (EuclideanSpace ℝ (Fin 3))}
    (hI : (range fun i => (-6 : ℝ) • S.dirIn i) = PI)
    (hO : (range fun i => (6 : ℝ) • S.dirOut i) = PO) :
    {L // IsBallTangle 0 6 PI PO (fun _ => vertical) L} :=
  ⟨FramedCurves.ofBallTangle S.tangle, by
    subst hI hO; exact ⟨S.tangle, rfl, fun i =>
      ⟨(S.tangle_ends i).1, (S.tangle_ends i).2, S.tangle_ends_tangent i⟩⟩⟩

/-- The framed points of a strand do not change when it is parametrised by the unit interval. -/
lemma framedPointsOn_scaled :
    framedPointsOn (fun t => S.curve i (12 * t - 6)) (fun t => S.field i (12 * t - 6)) (Icc 0 1) =
      framedPointsOn (S.curve i) (S.field i) (Icc (-6) 6) := by
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    refine ⟨12 * t - 6, ⟨by linarith [ht.1], by linarith [ht.2]⟩, a * 12, e, b * 12,
      by positivity, he, ?_⟩
    rw [S.deriv_scaled, smul_smul, smul_smul]
  · rintro ⟨s, hs, a, e, b, ha, he, rfl⟩
    refine ⟨(s + 6) / 12, ⟨by linarith [hs.1], by linarith [hs.2]⟩, a / 12, e, b / 12,
      by positivity, he, ?_⟩
    have hs' : 12 * ((s + 6) / 12) - 6 = s := by ring
    rw [S.deriv_scaled, hs', smul_smul, smul_smul, div_mul_cancel₀ a (by norm_num),
      div_mul_cancel₀ b (by norm_num)]
    simp only [hs']

/-- The framed points of the tangle are those of the strands for the parameters in `[-6, 6]`. -/
lemma points_eq : (FramedCurves.ofBallTangle S.tangle).points =
    ⋃ i, framedPointsOn (S.curve i) (S.field i) (Icc (-6) 6) := by
  have h : (⋃ j : Fin 0, framedPointsOn ((FramedCurves.ofBallTangle S.tangle).2.2.2 j).1
      ((FramedCurves.ofBallTangle S.tangle).2.2.2 j).2 univ) = ∅ := iUnion_of_empty _
  exact (congrArg₂ (· ∪ ·) (iUnion_congr S.framedPointsOn_scaled) h).trans (union_empty _)

/-- In the standard cube the tangle shows the picture that consists of the whole strands. -/
lemma showsPicture {P : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3))}
    (hP : (⋃ i, framedPointsOn (S.curve i) (S.field i) univ) = P) :
    ShowsPicture id P (FramedCurves.ofBallTangle S.tangle) := by
  subst hP
  simp only [ShowsPicture, fderiv_id, ContinuousLinearMap.id_apply, id_eq, Prod.mk.eta,
    image_id']
  rw [S.points_eq]
  ext q
  simp only [mem_inter_iff, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨⟨i, t, -, h⟩, hq⟩
    exact ⟨⟨i, t, mem_univ t, h⟩, hq⟩
  · rintro ⟨⟨i, t, -, a, e, b, ha, he, rfl⟩, hq⟩
    have h3 := (S.curve_mem_cube_iff i t).1 hq
    exact ⟨⟨i, t, ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩,
      a, e, b, ha, he, rfl⟩, hq⟩

/-- The framed points outside the standard cube. -/
lemma points_sdiff :
    (FramedCurves.ofBallTangle S.tangle).points \ Prod.fst ⁻¹' Skein.standardBall =
      {q | ∃ d, ∃ t : ℝ, ((d ∈ range S.dirIn ∧ t ∈ Ico (-6) (-3)) ∨
          (d ∈ range S.dirOut ∧ t ∈ Ioc 3 6)) ∧
        ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧ q = (t • d, a • d, e • vertical + b • d)} := by
  rw [S.points_eq]
  ext q
  simp only [mem_sdiff, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨⟨i, t, ht, a, e, b, ha, he, rfl⟩, hq⟩
    have h3 : 3 < |t| := not_le.1 fun h => hq ((S.curve_mem_cube_iff i t).2 h)
    have hf := S.field_eq i t (by linarith)
    rcases lt_abs.1 h3 with h | h
    · exact ⟨_, t, Or.inr ⟨mem_range_self i, h, ht.2⟩, a, e, b, ha, he,
        by rw [S.eq_out i t (by linarith), S.deriv_out i (by linarith), hf]⟩
    · exact ⟨_, t, Or.inl ⟨mem_range_self i, ht.1, by linarith⟩, a, e, b, ha, he,
        by rw [S.eq_in i t (by linarith), S.deriv_in i (by linarith), hf]⟩
  · rintro ⟨d, t, ⟨⟨i, rfl⟩, h1, h2⟩ | ⟨⟨i, rfl⟩, h1, h2⟩, a, e, b, ha, he, rfl⟩
    · have h3 : 3 < |t| := lt_abs.2 (Or.inr (by linarith))
      refine ⟨⟨i, t, ⟨h1, by linarith⟩, a, e, b, ha, he, ?_⟩,
        not_mem_ball_of_far (S.isAxis i).1 h3⟩
      rw [S.eq_in i t (by linarith), S.deriv_in i (by linarith), S.field_eq i t (by linarith)]
    · have h3 : 3 < |t| := lt_abs.2 (Or.inl h1)
      refine ⟨⟨i, t, ⟨by linarith, h2⟩, a, e, b, ha, he, ?_⟩,
        not_mem_ball_of_far (S.isAxis i).2 h3⟩
      rw [S.eq_out i t (by linarith), S.deriv_out i (by linarith), S.field_eq i t (by linarith)]

/-- Strands with the same incoming and the same outgoing directions agree outside the standard
cube. -/
lemma agreeOff {m : ℕ} (S' : Strands m) (hI : range S.dirIn = range S'.dirIn)
    (hO : range S.dirOut = range S'.dirOut) :
    AgreeOff id (FramedCurves.ofBallTangle S.tangle) (FramedCurves.ofBallTangle S'.tangle) := by
  rw [AgreeOff, image_id, S.points_sdiff, S'.points_sdiff, hI, hO]

end Strands

/-- If the first two coordinates of the derivative add up to one, the curve has no vertical
tangent. -/
lemma vertical_ne_smul_deriv {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}
    {t : ℝ} (h : deriv (γ i) t 0 + deriv (γ i) t 1 = 1) (a : ℝ) :
    vertical ≠ a • deriv (γ i) t := fun e => by
  have e0 := congrArg (fun p => p 0) e
  have e1 := congrArg (fun p => p 1) e
  have e2 := congrArg (fun p => p 2) e
  simp [vertical] at e0 e1 e2
  have ha : a = 0 := by
    rcases e0 with ha | e0
    · exact ha
    rcases e1 with ha | e1
    · exact ha
    linarith
  rw [ha] at e2
  norm_num at e2

/-- The vector with the coordinates `a`, `b`, `d` is `vec a b d`. -/
lemma toLp_eq_vec (a b d : ℝ) : (!₂[a, b, d] : EuclideanSpace ℝ (Fin 3)) = vec a b d := by
  ext k; fin_cases k <;> simp

/-- The curve of height `h · hill` over the first axis. -/
def overCurve (h t : ℝ) : EuclideanSpace ℝ (Fin 3) := vec t 0 (h * Skein.hill t)

/-- The curve of height `-h · hill` over the second axis. -/
def underCurve (h t : ℝ) : EuclideanSpace ℝ (Fin 3) := vec 0 t (-(h * Skein.hill t))

/-- The function `Skein.hill` vanishes where the parameter has absolute value at least two. -/
lemma hill_far {t : ℝ} (h : 2 ≤ |t|) : Skein.hill t = 0 := Skein.hill_of_one_le (by linarith)

/-- The two strands of a crossing: positive for `h = 1`, negative for `h = -1`. -/
def crossStrands (h : ℝ) (hh : h = 1 ∨ h = -1) : Strands 2 where
  curve := ![overCurve h, underCurve h]
  field _ _ := vertical
  dirIn := ![axisOne, axisTwo]
  dirOut := ![axisOne, axisTwo]
  smooth i := by
    fin_cases i
    · exact contDiff_vec contDiff_id contDiff_const (contDiff_const.mul Skein.contDiff_hill)
    · exact contDiff_vec contDiff_const contDiff_id (contDiff_const.mul Skein.contDiff_hill).neg
  smoothField _ := contDiff_const
  sum_eq i t := by fin_cases i <;> simp [overCurve, underCurve]
  disjoint i j hij t t' e := by
    fin_cases i <;> fin_cases j <;> simp [overCurve, underCurve, vec_eq_iff] at hij e ⊢
    · obtain ⟨rfl, rfl, e⟩ := e
      rcases hh with rfl | rfl <;> norm_num [Skein.hill_zero] at e
    · obtain ⟨rfl, rfl, e⟩ := e
      rcases hh with rfl | rfl <;> norm_num [Skein.hill_zero] at e
  eq_in i t ht := by
    have := hill_far (t := t) (le_abs.2 (Or.inr (by linarith)))
    fin_cases i <;> simp [overCurve, underCurve, axisOne, axisTwo, this, smul_vec]
  eq_out i t ht := by
    have := hill_far (t := t) (le_abs.2 (Or.inl ht))
    fin_cases i <;> simp [overCurve, underCurve, axisOne, axisTwo, this, smul_vec]
  isAxis i := by fin_cases i <;> simp
  small i t ht k := by
    have h0 := Skein.hill_nonneg t
    have h1 := Skein.hill_le_one t
    have hh' : |h| = 1 := by rcases hh with rfl | rfl <;> norm_num
    fin_cases i <;> fin_cases k <;>
      simp [overCurve, underCurve, abs_mul, hh', abs_of_nonneg h0] <;> linarith
  field_eq _ _ _ := rfl
  not_tangent i t a := by
    apply vertical_ne_smul_deriv (γ := ![overCurve h, underCurve h]) (i := i)
    refine deriv_sum_of ?_ ?_ t
    · fin_cases i
      · exact contDiff_vec contDiff_id contDiff_const (contDiff_const.mul Skein.contDiff_hill)
      · exact contDiff_vec contDiff_const contDiff_id
          (contDiff_const.mul Skein.contDiff_hill).neg
    · intro s; fin_cases i <;> simp [overCurve, underCurve]

/-- The coordinates of the arcs of the oriented smoothing. -/
lemma smoothingArc_eq (σ u : ℝ) : smoothingArc σ u =
    vec ((u - σ * Skein.smoothAbs u) / 2) ((u + σ * Skein.smoothAbs u) / 2) 0 :=
  toLp_eq_vec _ _ _

/-- The arcs of the oriented smoothing are smooth. -/
lemma contDiff_smoothingArc (σ : ℝ) : ContDiff ℝ ∞ (smoothingArc σ) := by
  rw [funext (smoothingArc_eq σ)]
  exact contDiff_vec ((contDiff_id.sub (contDiff_const.mul Skein.contDiff_smoothAbs)).div_const _)
    ((contDiff_id.add (contDiff_const.mul Skein.contDiff_smoothAbs)).div_const _) contDiff_const

/-- The two strands of the oriented smoothing. -/
def smoothStrands : Strands 2 where
  curve := ![smoothingArc 1, smoothingArc (-1)]
  field _ _ := vertical
  dirIn := ![axisOne, axisTwo]
  dirOut := ![axisTwo, axisOne]
  smooth i := by fin_cases i <;> exact contDiff_smoothingArc _
  smoothField _ := contDiff_const
  sum_eq i t := by fin_cases i <;> simp [smoothingArc_eq] <;> ring
  disjoint i j hij t t' e := by
    have := Skein.smoothAbs_pos t
    have := Skein.smoothAbs_pos t'
    fin_cases i <;> fin_cases j <;> simp [smoothingArc_eq, vec_eq_iff] at hij e ⊢ <;> linarith
  eq_in i t ht := by
    have ha : Skein.smoothAbs t = -t := by
      rw [Skein.smoothAbs_eq_abs_of_le (le_abs.2 (Or.inr (by linarith))),
        abs_of_neg (by linarith)]
    fin_cases i <;> simp [smoothingArc_eq, axisOne, axisTwo, smul_vec, ha]
  eq_out i t ht := by
    have ha : Skein.smoothAbs t = t := by
      rw [Skein.smoothAbs_eq_abs_of_le (le_abs.2 (Or.inl (by linarith))),
        abs_of_pos (by linarith)]
    fin_cases i <;> simp [smoothingArc_eq, axisOne, axisTwo, smul_vec, ha]
  isAxis i := by fin_cases i <;> simp
  small i t ht k := by
    have h1 := Skein.smoothAbs_le t
    have h2 := Skein.smoothAbs_pos t
    have h3 := abs_lt.1 ht
    fin_cases i <;> fin_cases k <;> simp [smoothingArc_eq] <;>
      (rw [abs_le]; constructor <;> linarith)
  field_eq _ _ _ := rfl
  not_tangent i t a := by
    apply vertical_ne_smul_deriv (γ := ![smoothingArc 1, smoothingArc (-1)]) (i := i)
    refine deriv_sum_of ?_ ?_ t
    · fin_cases i <;> exact contDiff_smoothingArc _
    · intro s; fin_cases i <;> simp [smoothingArc_eq] <;> ring

/-- The twisted framing is vertical where the parameter has absolute value at least two. -/
lemma twistFrame_far (k : ℤ) {t : ℝ} (ht : 2 ≤ |t|) : twistFrame k t = vertical := by
  rcases le_abs.1 ht with h | h
  · rw [twistFrame, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have hk : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
    rw [hk, Real.cos_int_mul_two_pi,
      Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩, neg_zero]
    rfl
  · rw [twistFrame, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Real.sin_zero,
      Real.cos_zero, neg_zero]
    rfl

/-- The twisted framing is smooth. -/
lemma contDiff_twistFrame (k : ℤ) : ContDiff ℝ ∞ (twistFrame k) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * k * Real.smoothTransition ((t + 1) / 2) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have e : twistFrame k = fun t => vec 0
      (-Real.sin (2 * Real.pi * k * Real.smoothTransition ((t + 1) / 2)))
      (Real.cos (2 * Real.pi * k * Real.smoothTransition ((t + 1) / 2))) :=
    funext fun t => toLp_eq_vec _ _ _
  rw [e]
  exact contDiff_vec contDiff_const h.sin.neg h.cos

/-- The derivative of the parametrised first axis. -/
lemma deriv_lineCurve (t : ℝ) :
    deriv (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) t = vec 1 0 0 := by
  rw [funext fun s : ℝ => toLp_eq_vec s 0 0]
  exact (hasDerivAt_vec (hasDerivAt_id t) (hasDerivAt_const t 0) (hasDerivAt_const t 0)).deriv

/-- The strand along the first axis with `k` turns of its framing. -/
def twistStrands (k : ℤ) : Strands 1 where
  curve _ t := !₂[t, 0, 0]
  field _ := twistFrame k
  dirIn _ := axisOne
  dirOut _ := axisOne
  smooth _ := by
    rw [funext fun s : ℝ => toLp_eq_vec s 0 0]
    exact contDiff_vec contDiff_id contDiff_const contDiff_const
  smoothField _ := contDiff_twistFrame k
  sum_eq _ t := by simp
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  eq_in _ t _ := by simp [toLp_eq_vec, axisOne, smul_vec]
  eq_out _ t _ := by simp [toLp_eq_vec, axisOne, smul_vec]
  isAxis _ := ⟨Or.inl rfl, Or.inl rfl⟩
  small _ t ht j := by fin_cases j <;> simp; linarith
  field_eq _ t ht := twistFrame_far k ht
  not_tangent _ t a h := by
    rw [deriv_lineCurve, smul_vec, twistFrame, toLp_eq_vec, vec_eq_iff] at h
    obtain ⟨-, h1, h2⟩ := h
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * k * Real.smoothTransition ((t + 1) / 2))
    simp only [mul_zero, neg_eq_zero] at h1 h2
    rw [h1, h2] at this
    norm_num at this


/-- For the height `1` the upper curve is the upper arc of the standard crossing. -/
lemma overCurve_one : overCurve 1 = Knot.overArc :=
  funext fun t => by simp [overCurve, Knot.overArc, toLp_eq_vec]

/-- For the height `1` the lower curve is the lower arc of the standard crossing. -/
lemma underCurve_one : underCurve 1 = Knot.underArc :=
  funext fun t => by simp [underCurve, Knot.underArc, toLp_eq_vec]

/-- For the height `-1` the curve over the first axis is the mirror image of the upper arc. -/
lemma overCurve_neg_one : overCurve (-1) = fun t => Knot.mirrorMap (Knot.overArc t) :=
  funext fun t => by simp [overCurve, Knot.overArc, Knot.mirrorMap_apply, toLp_eq_vec]

/-- For the height `-1` the curve over the second axis is the mirror image of the lower arc. -/
lemma underCurve_neg_one : underCurve (-1) = fun t => Knot.mirrorMap (Knot.underArc t) :=
  funext fun t => by simp [underCurve, Knot.underArc, Knot.mirrorMap_apply, toLp_eq_vec]

/-- The straight strand pushed upwards by `u` over the origin. -/
def bentStrands (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : Strands 1 where
  curve _ := overCurve u
  field _ _ := vertical
  dirIn _ := axisOne
  dirOut _ := axisOne
  smooth _ := contDiff_vec contDiff_id contDiff_const (contDiff_const.mul Skein.contDiff_hill)
  smoothField _ := contDiff_const
  sum_eq _ t := by simp [overCurve]
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  eq_in _ t ht := by
    simp [overCurve, axisOne, smul_vec, hill_far (le_abs.2 (Or.inr (by linarith : 2 ≤ -t)))]
  eq_out _ t ht := by
    simp [overCurve, axisOne, smul_vec, hill_far (le_abs.2 (Or.inl ht))]
  isAxis _ := ⟨Or.inl rfl, Or.inl rfl⟩
  small _ t ht j := by
    have h0 := Skein.hill_nonneg t
    have h1 := Skein.hill_le_one t
    fin_cases j <;> simp [overCurve, abs_mul, abs_of_nonneg h0, abs_of_nonneg hu.1] <;>
      nlinarith [hu.2]
  field_eq _ _ _ := rfl
  not_tangent i t a :=
    vertical_ne_smul_deriv (γ := fun _ : Fin 1 => overCurve u) (i := i)
      (deriv_sum_of (contDiff_vec contDiff_id contDiff_const
        (contDiff_const.mul Skein.contDiff_hill)) (fun s => by simp) t) a


/-- Framed curves that show a picture with points in the standard cube are not empty. -/
lemma points_ne_empty_of_shows {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {P : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {L : FramedCurves} (h : ShowsPicture φ P L)
    (hP : (P ∩ Prod.fst ⁻¹' Skein.standardBall).Nonempty) : L.points ≠ ∅ := fun he => by
  rw [ShowsPicture, he, empty_inter] at h
  exact (hP.image _).ne_empty h.symm

/-- Framed curves have no points exactly if they have neither arcs nor circles. -/
lemma points_eq_empty_iff (L : FramedCurves) : L.points = ∅ ↔ L.1 = 0 ∧ L.2.1 = 0 := by
  constructor
  · intro h
    constructor <;> by_contra hn
    · exact eq_empty_iff_forall_notMem.1 h _
        (Or.inl (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hn⟩,
          ⟨0, left_mem_Icc.2 zero_le_one, 1, 1, 0, one_pos, one_pos, rfl⟩⟩))
    · exact eq_empty_iff_forall_notMem.1 h _
        (Or.inr (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hn⟩,
          ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩⟩))
  · rintro ⟨ha, hc⟩
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    rcases hq with hq | hq <;> obtain ⟨i, -⟩ := mem_iUnion.1 hq
    exacts [absurd i.2 (by omega), absurd i.2 (by omega)]


end Homfly.AxisStrands

end
