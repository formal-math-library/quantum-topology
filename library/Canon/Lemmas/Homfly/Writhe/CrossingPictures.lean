/-
The arcs of the standard crossings and of the oriented smoothing with their unit normals.
-/
import Canon.Lemmas.Homfly.Writhe.StandardPicture
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Knot.SkeinTriple.Pictures
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The standard crossings and the smoothing as pictures

The arcs of the standard crossings and of the oriented smoothing, with the unit normals of the
vertical field, form pictures in the standard cube with the same ends.

## Main results

* `Homfly.Writhe.normalField_crossArcs`, `Homfly.Writhe.normalField_mirror_crossArcs`: the
  normals of both crossings.
* `Homfly.Writhe.isPicture_crossArcs`, `Homfly.Writhe.isPicture_smoothArcs`: the pictures.
* `Homfly.Writhe.smoothArcs_ends`: the common ends.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Knot Skein Knot.BallCurve
open scoped ContDiff InnerProductSpace

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The two strands of the standard positive crossing. -/
def crossArcs : Fin 2 → ℝ → R3 := ![overArc, underArc]

/-- The two strands of the oriented smoothing. -/
def smoothArcs : Fin 2 → ℝ → R3 := ![smoothingArc 1, smoothingArc (-1)]

/-- The vertical field along two arcs. -/
def verticalField : Fin 2 → ℝ → R3 := fun _ _ => vertical

/-- The unit normals of the strands of the crossings. -/
def crossNormal : Fin 2 → ℝ → R3 := ![fun _ => vec 0 (-1) 0, fun _ => vec 1 0 0]

/-- The unit normal of a vertical field. -/
theorem unitNormal_vertical (a b d : ℝ) :
    unitNormal (vec a b d) vertical = (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ • vec b (-a) 0 := by
  have h : cross (vec a b d) vertical = vec b (-a) 0 := by
    ext i
    fin_cases i <;> simp [cross, vertical]
  rw [unitNormal, h, ← Real.sqrt_sq (norm_nonneg (vec b (-a) 0)), norm_sq_vec]
  ring_nf

/-- The velocity of the strands of the crossing. -/
theorem hasDerivAt_crossArcs (t : ℝ) :
    HasDerivAt overArc (vec 1 0 (deriv hill t)) t ∧
      HasDerivAt underArc (vec 0 1 (-deriv hill t)) t := by
  have h : HasDerivAt hill (deriv hill t) t :=
    ((contDiff_hill.differentiable (by simp)) t).hasDerivAt
  constructor
  · rw [show overArc = fun t => vec t 0 (hill t) from funext fun t => by
      rw [overArc, AxisStrands.toLp_eq_vec]]
    exact hasDerivAt_vec (hasDerivAt_id' t) (hasDerivAt_const t 0) h
  · rw [show underArc = fun t => vec 0 t (-hill t) from funext fun t => by
      rw [underArc, AxisStrands.toLp_eq_vec]]
    exact hasDerivAt_vec (hasDerivAt_const t 0) (hasDerivAt_id' t) h.neg

/-- The normals of the positive crossing. -/
theorem normalField_crossArcs : normalField crossArcs verticalField = crossNormal := by
  funext r t
  fin_cases r <;>
    simp [normalField, crossArcs, crossNormal, verticalField, (hasDerivAt_crossArcs t).1.deriv,
      (hasDerivAt_crossArcs t).2.deriv, unitNormal_vertical]

/-- The reflection in the horizontal plane in coordinates. -/
theorem mirrorMap_vec (a b d : ℝ) : mirrorMap (vec a b d) = vec a b (-d) := by
  rw [mirrorMap_apply, AxisStrands.toLp_eq_vec]
  simp

/-- The normals of the negative crossing. -/
theorem normalField_mirror_crossArcs :
    normalField (fun r t => mirrorMap (crossArcs r t)) verticalField = crossNormal := by
  funext r t
  have h0 := mirrorMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_crossArcs t).1
  have h1 := mirrorMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_crossArcs t).2
  have e0 : deriv (fun t => mirrorMap (overArc t)) t = vec 1 0 (-deriv hill t) := by
    rw [← mirrorMap_vec]; exact h0.deriv
  have e1 : deriv (fun t => mirrorMap (underArc t)) t = vec 0 1 (deriv hill t) := by
    rw [← neg_neg (deriv hill t), ← mirrorMap_vec]; exact h1.deriv
  fin_cases r <;>
    simp [normalField, crossArcs, crossNormal, verticalField, e0, e1, unitNormal_vertical]

/-- The velocity of the strands of the smoothing. -/
theorem hasDerivAt_smoothingArc (σ t : ℝ) :
    HasDerivAt (smoothingArc σ)
      (vec ((1 - σ * deriv smoothAbs t) / 2) ((1 + σ * deriv smoothAbs t) / 2) 0) t := by
  have h : HasDerivAt smoothAbs (deriv smoothAbs t) t :=
    ((contDiff_smoothAbs.differentiable (by simp)) t).hasDerivAt
  rw [funext (AxisStrands.smoothingArc_eq σ)]
  exact hasDerivAt_vec (((hasDerivAt_id' t).sub (h.const_mul σ)).div_const 2)
    (((hasDerivAt_id' t).add (h.const_mul σ)).div_const 2) (hasDerivAt_const t 0)

/-- Far from the middle the smoothed absolute value is the absolute value, also to first order. -/
theorem smoothAbs_outer {t : ℝ} :
    (3 / 2 < t → smoothAbs t = t ∧ deriv smoothAbs t = 1) ∧
      (t < -(3 / 2) → smoothAbs t = -t ∧ deriv smoothAbs t = -1) := by
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have e : smoothAbs =ᶠ[nhds t] fun u => u :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun u (hu : 3 / 2 < u) => by
        rw [smoothAbs_eq_abs_of_le (le_abs.2 (Or.inl hu.le)), abs_of_pos (by linarith)]
    exact ⟨e.eq_of_nhds, by rw [e.deriv_eq, deriv_id'']⟩
  · have e : smoothAbs =ᶠ[nhds t] fun u => -u :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun u (hu : u < -(3 / 2)) => by
        rw [smoothAbs_eq_abs_of_le (le_abs.2 (Or.inr (by linarith))), abs_of_neg (by linarith)]
    exact ⟨e.eq_of_nhds, by rw [e.deriv_eq]; simp⟩

/-- The coordinates of the strands of the smoothing. -/
theorem smoothArcs_apply (t : ℝ) :
    smoothArcs 0 t = vec ((t - smoothAbs t) / 2) ((t + smoothAbs t) / 2) 0 ∧
      smoothArcs 1 t = vec ((t + smoothAbs t) / 2) ((t - smoothAbs t) / 2) 0 := by
  constructor <;> simp [smoothArcs, AxisStrands.smoothingArc_eq, sub_eq_add_neg]

/-- The horizontal velocity of a strand of the smoothing is not zero. -/
theorem smooth_velocity_pos (σ t : ℝ) :
    0 < ((1 - σ * deriv smoothAbs t) / 2) ^ 2 + ((1 + σ * deriv smoothAbs t) / 2) ^ 2 := by
  nlinarith [sq_nonneg (σ * deriv smoothAbs t)]

/-- The normals of the smoothing are horizontal unit vectors. -/
theorem normalField_smoothArcs (r : Fin 2) (t : ℝ) : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
    normalField smoothArcs verticalField r t = vec a b 0 ∧
    ⟪deriv (smoothArcs r) t, vec a b 0⟫_ℝ = 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, smoothArcs r = smoothingArc σ := by
    fin_cases r <;> exact ⟨_, rfl⟩
  have hv := smooth_velocity_pos σ t
  set a := (1 - σ * deriv smoothAbs t) / 2
  set b := (1 + σ * deriv smoothAbs t) / 2
  have hd : deriv (smoothArcs r) t = vec a b 0 := by
    rw [hσ, (hasDerivAt_smoothingArc σ t).deriv]
  refine ⟨(Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * b, (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * -a, ?_, ?_, ?_⟩
  · rw [mul_pow, mul_pow, ← mul_add, inv_pow, Real.sq_sqrt hv.le, neg_sq, add_comm (b ^ 2),
      inv_mul_cancel₀ hv.ne']
  · rw [normalField, hd, verticalField, unitNormal_vertical, smul_vec, mul_zero]
  · rw [hd, inner_vec]
    ring

/-- The normals of the smoothing are smooth. -/
theorem contDiff_normalField_smoothArcs (r : Fin 2) :
    ContDiff ℝ ∞ (normalField smoothArcs verticalField r) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, smoothArcs r = smoothingArc σ := by
    fin_cases r <;> exact ⟨_, rfl⟩
  have e : normalField smoothArcs verticalField r = fun t =>
      (Real.sqrt (((1 - σ * deriv smoothAbs t) / 2) ^ 2 +
        ((1 + σ * deriv smoothAbs t) / 2) ^ 2))⁻¹ •
      vec ((1 + σ * deriv smoothAbs t) / 2) (-((1 - σ * deriv smoothAbs t) / 2)) 0 := by
    funext t
    rw [normalField, hσ, (hasDerivAt_smoothingArc σ t).deriv, verticalField, unitNormal_vertical]
  have hA : ContDiff ℝ ∞ (deriv smoothAbs) := contDiff_smoothAbs.deriv'
  have ha : ContDiff ℝ ∞ fun t => (1 - σ * deriv smoothAbs t) / 2 :=
    (contDiff_const.sub (contDiff_const.mul hA)).div_const _
  have hb : ContDiff ℝ ∞ fun t => (1 + σ * deriv smoothAbs t) / 2 :=
    (contDiff_const.add (contDiff_const.mul hA)).div_const _
  rw [e]
  exact ((((ha.pow 2).add (hb.pow 2)).sqrt fun t => (smooth_velocity_pos σ t).ne').inv
    fun t => (Real.sqrt_pos.2 (smooth_velocity_pos σ t)).ne').smul
    (contDiff_vec hb ha.neg contDiff_const)

/-- Far from the middle the normals of the smoothing are those of the axes. -/
theorem normalField_smoothArcs_outer {t : ℝ} :
    (3 / 2 < t → normalField smoothArcs verticalField 0 t = vec 1 0 0 ∧
      normalField smoothArcs verticalField 1 t = vec 0 (-1) 0) ∧
    (t < -(3 / 2) → normalField smoothArcs verticalField 0 t = vec 0 (-1) 0 ∧
      normalField smoothArcs verticalField 1 t = vec 1 0 0) := by
  constructor <;> intro ht <;>
    [have h := (smoothAbs_outer.1 ht).2; have h := (smoothAbs_outer.2 ht).2] <;>
  · constructor <;>
      simp [normalField, smoothArcs, verticalField, (hasDerivAt_smoothingArc _ t).deriv, h,
        unitNormal_vertical]

/-- The ends and their normals are those of the crossing, the far ends crosswise. -/
theorem smoothArcs_ends :
    (∀ r, smoothArcs (Equiv.swap 0 1 r) 3 = crossArcs r 3 ∧
      normalField smoothArcs verticalField (Equiv.swap 0 1 r) 3 = crossNormal r 3) ∧
    ∀ r, smoothArcs r (-3) = crossArcs r (-3) ∧
      normalField smoothArcs verticalField r (-3) = crossNormal r (-3) := by
  have a := (smoothAbs_outer (t := 3)).1 (by norm_num)
  have b := (smoothAbs_outer (t := -3)).2 (by norm_num)
  have c := (normalField_smoothArcs_outer (t := 3)).1 (by norm_num)
  have d := (normalField_smoothArcs_outer (t := -3)).2 (by norm_num)
  have h3 : hill 3 = 0 := hill_eq_zero (by norm_num)
  have h3' : hill (-3) = 0 := hill_eq_zero (by norm_num)
  constructor <;> intro r <;> fin_cases r <;>
    simp [smoothArcs_apply, a.1, b.1, c, d, crossNormal, crossArcs, overArc, underArc,
      AxisStrands.toLp_eq_vec, h3, h3'] <;> norm_num

/-- A point of three-space lies in the cube if its coordinates do. -/
theorem vec_mem_standardBall {a b d : ℝ} :
    vec a b d ∈ standardBall ↔ |a| ≤ 3 ∧ |b| ≤ 3 ∧ |d| ≤ 3 := by
  simp [Skein.mem_standardBall_iff]

/-- The strands of the crossing meet the cube in their middle parts. -/
theorem crossArcs_mem_iff (r : Fin 2) (t : ℝ) :
    crossArcs r t ∈ standardBall ↔ t ∈ Icc (-3 : ℝ) 3 := by
  have h0 := hill_nonneg t
  have h1 := hill_le_one t
  fin_cases r <;> simp [crossArcs, overArc, underArc, AxisStrands.toLp_eq_vec,
    vec_mem_standardBall, abs_le] <;> intros <;> (repeat' constructor) <;> linarith

/-- The strands of the smoothing meet the cube in their middle parts. -/
theorem smoothArcs_mem_iff (r : Fin 2) (t : ℝ) :
    smoothArcs r t ∈ standardBall ↔ t ∈ Icc (-3 : ℝ) 3 := by
  have h0 := smoothAbs_le t
  have h1 := one_le_smoothAbs t
  have key : (|(t - smoothAbs t) / 2| ≤ 3 ∧ |(t + smoothAbs t) / 2| ≤ 3) ↔ t ∈ Icc (-3 : ℝ) 3 := by
    rw [abs_le, abs_le, mem_Icc]
    rcases lt_trichotomy t 0 with ht | ht | ht
    · rw [abs_of_neg ht] at h0
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hc
        have := (smoothAbs_outer (t := t)).2 (by
          by_contra h'; exact hc ⟨by linarith, by linarith⟩)
        rw [this.1] at h
        exact hc ⟨by linarith, by linarith⟩
      · rcases lt_or_ge t (-2) with h2 | h2
        · rw [((smoothAbs_outer (t := t)).2 (by linarith)).1]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · subst ht
      rw [abs_zero] at h0
      exact ⟨fun _ => ⟨by norm_num, by norm_num⟩,
        fun _ => ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
    · rw [abs_of_pos ht] at h0
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hc
        have := (smoothAbs_outer (t := t)).1 (by
          by_contra h'; exact hc ⟨by linarith, by linarith⟩)
        rw [this.1] at h
        exact hc ⟨by linarith, by linarith⟩
      · rcases lt_or_ge 2 t with h2 | h2
        · rw [((smoothAbs_outer (t := t)).1 (by linarith)).1]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  fin_cases r <;> simp [smoothArcs_apply, vec_mem_standardBall, ← key, and_comm]

/-- The crossing is a picture. -/
theorem isPicture_crossArcs : IsPicture crossArcs crossNormal := by
  have hle : ∀ (k : Fin 3) (s : ℝ), |s| = 1 → ∀ p ∈ standardBall,
      (s • (EuclideanSpace.proj k : R3 →L[ℝ] ℝ)) p ≤ 3 := fun k s hs p hp => by
    calc s * p k ≤ |s * p k| := le_abs_self _
      _ = |p k| := by rw [abs_mul, hs, one_mul]
      _ ≤ 3 := hp k
  refine ⟨fun r => ?_, fun r t _ => ?_, fun r r' t _ u _ e => ?_,
    fun r t ht => (crossArcs_mem_iff r t).2 ht,
    fun r => ⟨_, hle (![0, 1] r) 1 (abs_one), ?_, ?_, ?_⟩,
    fun r => ⟨_, hle (![0, 1] r) (-1) (by simp), ?_, ?_, ?_⟩⟩
  · fin_cases r
    · exact (funext fun t => by simp [crossArcs, overArc, AxisStrands.toLp_eq_vec] :
        crossArcs 0 = fun t => vec t 0 (hill t)) ▸
          contDiff_vec contDiff_id contDiff_const contDiff_hill
    · exact (funext fun t => by simp [crossArcs, underArc, AxisStrands.toLp_eq_vec] :
        crossArcs 1 = fun t => vec 0 t (-hill t)) ▸
          contDiff_vec contDiff_const contDiff_id contDiff_hill.neg
  · fin_cases r <;>
      simp [crossArcs, (hasDerivAt_crossArcs t).1.deriv, (hasDerivAt_crossArcs t).2.deriv,
        ← vec_zero, vec_eq_iff]
  · have h0 : 0 < hill 0 := hill_pos (by norm_num)
    fin_cases r <;> fin_cases r' <;>
      simp [crossArcs, overArc, underArc, AxisStrands.toLp_eq_vec, vec_eq_iff] at e ⊢
    · exact e.1
    · obtain ⟨h1, h2, h3⟩ := e
      rw [h1, ← h2] at h3
      linarith
    · obtain ⟨h1, h2, h3⟩ := e
      rw [h2, ← h1] at h3
      linarith
    · exact e.1
  all_goals fin_cases r <;>
    simp [crossArcs, crossNormal, overArc, underArc, AxisStrands.toLp_eq_vec,
      (hasDerivAt_crossArcs _).1.deriv, (hasDerivAt_crossArcs _).2.deriv,
      hill_eq_zero (show (1 : ℝ) ≤ 3 * 3 by norm_num),
      hill_eq_zero (show (1 : ℝ) ≤ -3 * -3 by norm_num)]

/-- The smoothing is a picture. -/
theorem isPicture_smoothArcs : IsPicture smoothArcs (normalField smoothArcs verticalField) := by
  have hle : ∀ (k : Fin 3) (s : ℝ), |s| = 1 → ∀ p ∈ standardBall,
      (s • (EuclideanSpace.proj k : R3 →L[ℝ] ℝ)) p ≤ 3 := fun k s hs p hp => by
    calc s * p k ≤ |s * p k| := le_abs_self _
      _ = |p k| := by rw [abs_mul, hs, one_mul]
      _ ≤ 3 := hp k
  refine ⟨fun r => ?_, fun r t _ => ?_, fun r r' t _ u _ e => ?_,
    fun r t ht => (smoothArcs_mem_iff r t).2 ht,
    fun r => ⟨_, hle (![1, 0] r) 1 (abs_one), ?_, ?_, ?_⟩,
    fun r => ⟨_, hle (![0, 1] r) (-1) (by simp), ?_, ?_, ?_⟩⟩
  · fin_cases r <;> exact AxisStrands.contDiff_smoothingArc _
  · obtain ⟨σ, hσ⟩ : ∃ σ, smoothArcs r = smoothingArc σ := by
      fin_cases r <;> exact ⟨_, rfl⟩
    rw [hσ, (hasDerivAt_smoothingArc σ t).deriv, ← vec_zero, Ne, vec_eq_iff]
    intro h
    linarith [h.1, h.2.1]
  · have := smoothAbs_pos t
    have := smoothAbs_pos u
    fin_cases r <;> fin_cases r' <;> simp [smoothArcs_apply, vec_eq_iff] at e ⊢ <;> linarith
  all_goals
    have a := (smoothAbs_outer (t := 3)).1 (by norm_num)
    have b := (smoothAbs_outer (t := -3)).2 (by norm_num)
    have c := (normalField_smoothArcs_outer (t := 3)).1 (by norm_num)
    have d := (normalField_smoothArcs_outer (t := -3)).2 (by norm_num)
    have e : ∀ t, deriv (smoothArcs 0) t =
        vec ((1 - deriv smoothAbs t) / 2) ((1 + deriv smoothAbs t) / 2) 0 ∧
        deriv (smoothArcs 1) t =
          vec ((1 + deriv smoothAbs t) / 2) ((1 - deriv smoothAbs t) / 2) 0 := fun t => by
      constructor <;> simp [smoothArcs, (hasDerivAt_smoothingArc _ t).deriv, sub_eq_add_neg]
    fin_cases r <;> simp [smoothArcs_apply, e, a, b, c, d] <;> norm_num

end Homfly.Writhe
