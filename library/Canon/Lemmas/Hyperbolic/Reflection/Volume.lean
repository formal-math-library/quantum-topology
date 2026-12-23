/-
When the chamber of a right-angled reflection group has finite volume.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.Reflection.Group

/-!
# Finite volume of a chamber

The boundary function of a plane is the quadratic function on `ℂ` whose zero set is the boundary
circle or line. A point of the sphere is covered when some boundary function is negative there; it
is a cusp of the chamber when the inward normals at the point of the circles through it do not lie
in a closed half-plane. If every point of the sphere is covered or is such a cusp, the closed
chamber has finite hyperbolic volume.

## Main results

* `Hyperbolic.Wall.exists_volume_setOf_lt_lt_top`: the part of a chamber near infinity.
* `Hyperbolic.Wall.exists_volume_setOf_near_lt_top`: the part near a point of `ℂ`.
* `Hyperbolic.RightAngledWalls.volume_closedChamber_lt_top`: the criterion.
-/

open Set MeasureTheory Complex ComplexConjugate
open scoped ENNReal

noncomputable section

namespace Hyperbolic

namespace Wall

variable {ι : Type*} [Finite ι] (u v : Wall) (x : ℂ)

/-- The boundary function of a plane. -/
def boundaryValue (z : ℂ) : ℝ := u.a * normSq z + 2 * (conj u.b * z).re + u.d

/-- Half the gradient of the boundary function at a point. -/
def normalAt (z : ℂ) : ℂ := u.b + u.a * z

omit [Finite ι] in
/-- The function of a plane times the height. -/
theorem mul_value (p : UpperHalfSpace) :
    p.t * u.value p = u.boundaryValue p.z + u.a * p.t ^ 2 := by
  have hp : p.t ≠ 0 := p.t_pos.ne'
  simp only [value, boundaryValue, coordN, coordW, coordD, normSq_apply, mul_re, conj_re, conj_im,
    div_ofReal_re, div_ofReal_im]
  field_simp
  ring

/-- The plane over the unit circle centred at `x`, positive outside. -/
def circle : Wall where
  a := 1
  b := -x
  d := normSq x - 1
  normal := by rw [normSq_neg]; ring

/-- The image of an oriented plane under a reflection. -/
def reflect : Wall where
  a := v.a - 2 * u.inner v * u.a
  b := v.b - (2 * u.inner v : ℝ) * u.b
  d := v.d - 2 * u.inner v * u.d
  normal := by
    have hu := u.normal
    have hv := v.normal
    simp only [inner, normSq_apply, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, conj_re,
      conj_im] at hu hv ⊢
    linear_combination hv +
      (2 * ((u.b.re * v.b.re - -u.b.im * v.b.im) - (u.a * v.d + v.a * u.d) / 2)) ^ 2 * hu

omit [Finite ι] in
/-- The function of the image plane. -/
theorem value_reflect (p : UpperHalfSpace) :
    (u.reflect v).value p = v.value (u.refl p) := by
  rw [value_refl]
  simp only [value, reflect, map_sub, map_mul, conj_ofReal, sub_mul, sub_re, mul_re, mul_im,
    ofReal_re, ofReal_im]
  ring

omit [Finite ι] in
/-- The reflection in the unit circle about `x` turns the value at `x` into the leading
coefficient and the gradient at a zero into the linear one. -/
theorem reflect_circle :
    ((circle x).reflect v).a = v.boundaryValue x ∧
      (v.boundaryValue x = 0 → ((circle x).reflect v).b = v.normalAt x) := by
  have hc : 2 * (circle x).inner v = v.a - v.boundaryValue x := by
    simp only [inner, circle, boundaryValue, normSq_apply, mul_re, conj_re, conj_im, map_neg,
      neg_re, neg_im]
    ring
  refine ⟨?_, fun h => ?_⟩
  · simp only [reflect]
    rw [hc]
    simp [circle]
  · simp only [reflect, normalAt]
    rw [hc, h, sub_zero]
    simp [circle]

omit [Finite ι] in
/-- The squared Euclidean distance to `x` is inverted by the reflection in the unit circle about
`x`. -/
theorem mul_dist_refl_circle (p : UpperHalfSpace) :
    (normSq (((circle x).refl p).z - x) + ((circle x).refl p).t ^ 2) *
      (normSq (p.z - x) + p.t ^ 2) = 1 := by
  set q := (circle x).refl p
  have hM : ∀ r : UpperHalfSpace, r.t * (circle x).value r = normSq (r.z - x) + r.t ^ 2 - 1 :=
    fun r => by
      rw [mul_value]
      simp [circle, boundaryValue, normSq_apply, mul_re]
      ring
  have h1 := hM q
  have h2 := hM p
  rw [value_refl_self] at h1
  have hd := coordD_refl (circle x) p
  simp only [coordD, circle, one_mul] at hd
  change 1 / q.t = 1 / p.t + (circle x).value p at hd
  have hp := p.t_pos
  have hq := q.t_pos
  field_simp at hd
  set V := (circle x).value p
  linear_combination (-(normSq (p.z - x) + p.t ^ 2)) * h1 + (q.t * V - 1) * h2 + V * hd

/-- Near infinity the chamber of finitely many planes has finite volume, if infinity is covered
or is a cusp. -/
theorem exists_volume_setOf_lt_lt_top (w : ι → Wall)
    (h : (∃ i, (w i).a < 0) ∨ ∀ z : ℂ, z ≠ 0 → ∃ i, (w i).a = 0 ∧ (conj (w i).b * z).re < 0) :
    ∃ R > 0, volume {p : UpperHalfSpace | (∀ i, 0 ≤ (w i).value p) ∧
      R < normSq (p.z - x) + p.t ^ 2} < ⊤ := by
  rcases h with ⟨i, hi⟩ | hcusp
  · set a := -(w i).a with ha
    have ha0 : 0 < a := neg_pos.2 hi
    set B := max 1 ((2 * ‖(w i).b‖ + |(w i).d|) / a)
    refine ⟨2 * B ^ 2 + 2 * normSq x + 1, by nlinarith [normSq_nonneg x, sq_nonneg B], ?_⟩
    refine lt_of_le_of_lt (measure_mono (t := ∅) ?_) (by simp)
    rintro p ⟨hp, hR⟩
    exfalso
    have h1 : 0 ≤ (w i).boundaryValue p.z + (w i).a * p.t ^ 2 := by
      rw [← mul_value]
      exact mul_nonneg p.t_pos.le (hp i)
    set s := √(normSq p.z + p.t ^ 2)
    have hs2 : s ^ 2 = normSq p.z + p.t ^ 2 := Real.sq_sqrt (add_nonneg (normSq_nonneg _) (sq_nonneg _))
    have hzs : ‖p.z‖ ≤ s := by
      rw [norm_def]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hre : (conj (w i).b * p.z).re ≤ ‖(w i).b‖ * ‖p.z‖ := by
      refine (re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_conj]
    have hsB : s ≤ B := by
      by_contra hc
      have hB1 : 1 ≤ B := le_max_left _ _
      have hB2 : 2 * ‖(w i).b‖ + |(w i).d| ≤ B * a := (div_le_iff₀ ha0).1 (le_max_right _ _)
      simp only [boundaryValue] at h1
      have h4 : ‖(w i).b‖ * ‖p.z‖ ≤ ‖(w i).b‖ * s :=
        mul_le_mul_of_nonneg_left hzs (norm_nonneg _)
      have h5 : a * s ^ 2 ≤ 2 * ‖(w i).b‖ * s + |(w i).d| := by
        rw [hs2, ha]
        linarith [le_abs_self (w i).d]
      have h6 : |(w i).d| ≤ |(w i).d| * s := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      have h7 : (2 * ‖(w i).b‖ + |(w i).d|) * s ≤ B * a * s :=
        mul_le_mul_of_nonneg_right hB2 (by linarith)
      nlinarith [mul_pos (mul_pos ha0 (show (0 : ℝ) < s by linarith)) (sub_pos.2 (not_le.1 hc))]
    have hx : normSq (p.z - x) ≤ 2 * normSq p.z + 2 * normSq x := by
      simp only [normSq_apply, sub_re, sub_im]
      nlinarith [sq_nonneg (p.z.re + x.re), sq_nonneg (p.z.im + x.im)]
    nlinarith [Real.sqrt_nonneg (normSq p.z + p.t ^ 2), sq_nonneg p.t]
  · obtain ⟨n, hn⟩ := (isCompact_sphere (0 : ℂ) 1).elim_directed_cover
      (fun n : ℕ => {z : ℂ | ∃ i, (w i).a = 0 ∧ (conj (w i).b * z).re < -(1 / (n + 1 : ℝ))})
      (fun n => by
        simp only [ofPred_exists, ofPred_and]
        exact isOpen_iUnion fun i => isOpen_const.inter
          (isOpen_lt (continuous_re.comp (continuous_const.mul continuous_id)) continuous_const))
      (fun z hz => by
        obtain ⟨i, hi, hlt⟩ := hcusp z (by rintro rfl; simp at hz)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hlt)
        exact mem_iUnion.2 ⟨n, i, hi, by linarith⟩)
      (directed_of_isDirected_le fun m n hmn z ⟨i, hi, hlt⟩ => ⟨i, hi, hlt.trans_le (by
        have := Nat.one_div_le_one_div (α := ℝ) hmn
        linarith)⟩)
    cases nonempty_fintype ι
    set ε := 1 / (n + 1 : ℝ)
    have hε : 0 < ε := by positivity
    set R₁ := (∑ i, |(w i).d|) / ε
    have hR₁ : 0 ≤ R₁ := by positivity
    refine ⟨(R₁ + ‖x‖) ^ 2 + 1, by positivity, ?_⟩
    have hA : MeasurableSet (Metric.closedBall (0 : ℂ) R₁) := measurableSet_closedBall
    refine lt_of_le_of_lt (measure_mono
      (t := {p : UpperHalfSpace | p.z ∈ Metric.closedBall (0 : ℂ) R₁ ∧ 1 / 2 < p.t}) ?_) ?_
    · rintro p ⟨hp, hR⟩
      have hz : ‖p.z‖ ≤ R₁ := by
        rcases eq_or_ne p.z 0 with h0 | h0
        · simpa [h0] using hR₁
        have hnz : (‖p.z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
        obtain ⟨i, hi, hlt⟩ := hn (show p.z / ‖p.z‖ ∈ Metric.sphere (0 : ℂ) 1 by simp [h0])
        have hval : 0 ≤ (w i).boundaryValue p.z + (w i).a * p.t ^ 2 := by
          rw [← mul_value]
          exact mul_nonneg p.t_pos.le (hp i)
        have e : (conj (w i).b * (p.z / ‖p.z‖)).re = (conj (w i).b * p.z).re / ‖p.z‖ := by
          rw [← mul_div_assoc, div_ofReal_re]
        rw [e, div_lt_iff₀ (norm_pos_iff.2 h0)] at hlt
        simp only [boundaryValue, hi, zero_mul, zero_add, add_zero] at hval
        rw [le_div_iff₀ hε]
        have hd : |(w i).d| ≤ ∑ j, |(w j).d| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (w j).d) (Finset.mem_univ i)
        nlinarith [le_abs_self (w i).d, norm_nonneg p.z]
      refine ⟨mem_closedBall_zero_iff.2 hz, ?_⟩
      have hdist : normSq (p.z - x) ≤ (R₁ + ‖x‖) ^ 2 := by
        rw [normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
      nlinarith [p.t_pos]
    · rw [UpperHalfSpace.volume_setOf_z_mem_and_lt_t hA (by norm_num)]
      exact ENNReal.mul_lt_top Metric.isBounded_closedBall.measure_lt_top ENNReal.ofReal_lt_top

/-- Near a point of `ℂ` the chamber of finitely many planes has finite volume, if the point is
covered or is a cusp. -/
theorem exists_volume_setOf_near_lt_top (w : ι → Wall)
    (h : (∃ i, (w i).boundaryValue x < 0) ∨
      ∀ z : ℂ, z ≠ 0 → ∃ i, (w i).boundaryValue x = 0 ∧ (conj ((w i).normalAt x) * z).re < 0) :
    ∃ ε > 0, volume {p : UpperHalfSpace | (∀ i, 0 ≤ (w i).value p) ∧
      normSq (p.z - x) + p.t ^ 2 < ε} < ⊤ := by
  obtain ⟨R, hR, hvol⟩ := exists_volume_setOf_lt_lt_top x (fun i => (circle x).reflect (w i))
    (h.imp (fun ⟨i, hi⟩ => ⟨i, by rwa [(reflect_circle (w i) x).1]⟩)
      fun hc z hz => by
        obtain ⟨i, hi, hlt⟩ := hc z hz
        exact ⟨i, by rw [(reflect_circle (w i) x).1, hi],
          by rwa [(reflect_circle (w i) x).2 hi]⟩)
  refine ⟨1 / R, one_div_pos.2 hR, lt_of_le_of_lt ?_ hvol⟩
  rw [← UpperHalfSpace.volume_image_isometryEquiv (circle x).refl]
  refine measure_mono ?_
  rintro _ ⟨p, ⟨hp, hlt⟩, rfl⟩
  refine ⟨fun i => by rw [value_reflect, refl_refl]; exact hp i, ?_⟩
  have hmul := mul_dist_refl_circle x p
  set Mp := normSq (p.z - x) + p.t ^ 2
  have hMp : 0 < Mp := add_pos_of_nonneg_of_pos (normSq_nonneg _) (pow_pos p.t_pos 2)
  rw [lt_div_iff₀ hR] at hlt
  nlinarith

end Wall

namespace RightAngledWalls

variable {ι : Type*} [Finite ι] (P : RightAngledWalls ι)

/-- **Finite volume of the chamber**: every point of the sphere is covered by an open negative
side or is a cusp. -/
theorem volume_closedChamber_lt_top
    (hinf : (∃ i, (P.wall i).a < 0) ∨
      ∀ z : ℂ, z ≠ 0 → ∃ i, (P.wall i).a = 0 ∧ (conj (P.wall i).b * z).re < 0)
    (hfin : ∀ x : ℂ, (∃ i, (P.wall i).boundaryValue x < 0) ∨
      ∀ z : ℂ, z ≠ 0 → ∃ i, (P.wall i).boundaryValue x = 0 ∧
        (conj ((P.wall i).normalAt x) * z).re < 0) :
    volume P.closedChamber < ⊤ := by
  obtain ⟨R, hR, hRv⟩ := Wall.exists_volume_setOf_lt_lt_top 0 P.wall hinf
  choose ε hε hεv using fun x => Wall.exists_volume_setOf_near_lt_top x P.wall (hfin x)
  have hball : ∀ x, IsOpen {z : ℂ | normSq (z - x) < ε x} := fun x =>
    isOpen_lt (continuous_normSq.comp (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨T, hT⟩ := (isCompact_closedBall (0 : ℂ) √R).elim_finite_subcover _ hball
    fun z _ => mem_iUnion.2 ⟨z, by simp [hε z]⟩
  set S : Set (ℂ × ℝ) := {q | 0 ≤ q.2 ∧ normSq q.1 + q.2 ^ 2 ≤ R ∧
    ∀ x ∈ T, ε x ≤ normSq (q.1 - x) + q.2 ^ 2} with hSdef
  have hS : IsCompact S := by
    refine (((isCompact_closedBall (0 : ℂ) √R).prod (isCompact_Icc (a := 0) (b := √R)))).of_isClosed_subset
      ?_ ?_
    · simp only [hSdef, ofPred_and, ofPred_forall]
      refine (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le ?_ continuous_const).inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
          isClosed_le continuous_const ?_)) <;> fun_prop
    · rintro q ⟨h0, h1, -⟩
      refine ⟨mem_closedBall_zero_iff.2 ?_, h0, ?_⟩
      · rw [norm_def]
        exact Real.sqrt_le_sqrt (by nlinarith)
      · exact Real.le_sqrt_of_sq_le (by nlinarith [normSq_nonneg q.1])
  have hpos : S ⊆ {q | 0 < q.2} := fun q ⟨h0, h1, h2⟩ => lt_of_le_of_ne h0 fun he => by
    have hmem : q.1 ∈ Metric.closedBall (0 : ℂ) √R := by
      rw [mem_closedBall_zero_iff, norm_def]
      exact Real.sqrt_le_sqrt (by rw [← he] at h1; simpa using h1)
    obtain ⟨x, hx, hlt⟩ := mem_iUnion₂.1 (hT hmem)
    have := h2 x hx
    rw [← he] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact absurd hlt (not_lt.2 this)
  have hK : IsCompact (UpperHalfSpace.coords ⁻¹' S) :=
    (UpperHalfSpace.isOpenEmbedding_coords.isInducing.isCompact_preimage_iff fun q hq => by
      rw [UpperHalfSpace.range_coords]
      exact hpos hq).2 hS
  refine lt_of_le_of_lt (measure_mono (t := {p : UpperHalfSpace | (∀ i, 0 ≤ (P.wall i).value p) ∧
      R < normSq (p.z - 0) + p.t ^ 2} ∪ ((UpperHalfSpace.coords ⁻¹' S) ∪ ⋃ x ∈ T,
        {p : UpperHalfSpace | (∀ i, 0 ≤ (P.wall i).value p) ∧
          normSq (p.z - x) + p.t ^ 2 < ε x})) fun p hp => ?_) ?_
  · rcases lt_or_ge R (normSq (p.z - 0) + p.t ^ 2) with h | h
    · exact Or.inl ⟨hp, h⟩
    by_cases hx : ∀ x ∈ T, ε x ≤ normSq (p.z - x) + p.t ^ 2
    · exact Or.inr (Or.inl ⟨p.t_pos.le, (sub_zero p.z ▸ h :), hx⟩)
    · push Not at hx
      obtain ⟨x, hxT, hlt⟩ := hx
      exact Or.inr (Or.inr (mem_biUnion hxT ⟨hp, hlt⟩))
  · refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hRv, ?_⟩)
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, ?_⟩)
    exact (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun x _ => hεv x)

end RightAngledWalls

end Hyperbolic
