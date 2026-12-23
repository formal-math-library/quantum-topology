/-
Two circles inside the first side of the splitting of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingCircle
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideOnePhases

/-!
# Two circles inside the side of the tube with the tunnel

The great circle `z = 2 w` lies in the open tube and goes around both missing points of the
plane; the circle `(12/13 cos t, 60/169 (1 + sin t), (25 - 144 sin t)/169, 0)` passes from the
tube through the tunnel and goes around one of them.

## Main results

* `mem_interior_sideOne_of_band`: a band of the half sphere inside the tunnel.
* `windings_lineCircle_two`, `windings_tunnelLoop`: the windings of the two phases.
-/

open Set Complex Manifold3 Manifold3.TunnelFilling Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval Manifold

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

/-- A point off the great circle `w = 0` in the coordinates over the doubled angle. -/
theorem exists_doubledPoint_eq {y : S3} (h : 0 < y.1 2 ^ 2 + y.1 3 ^ 2) :
    ∃ θ : ℝ, y.1 = doubledPoint
        (y.1 0 / √(y.1 2 ^ 2 + y.1 3 ^ 2), y.1 1 / √(y.1 2 ^ 2 + y.1 3 ^ 2)) θ ∧
      Real.cos (2 * θ) = y.1 2 / √(y.1 2 ^ 2 + y.1 3 ^ 2) := by
  set c : ℂ := ⟨y.1 2, y.1 3⟩ with hc
  have hn : ‖c‖ = √(y.1 2 ^ 2 + y.1 3 ^ 2) := by
    rw [Complex.norm_def, normSq_apply]; simp [c, sq]
  have hc0 : c ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    linarith [Real.sqrt_pos.2 h]
  have e2 : Real.cos c.arg = y.1 2 / √(y.1 2 ^ 2 + y.1 3 ^ 2) := by
    rw [Complex.cos_arg hc0, hn]
  have e3 : Real.sin c.arg = y.1 3 / √(y.1 2 ^ 2 + y.1 3 ^ 2) := by
    rw [Complex.sin_arg, hn]
  refine ⟨c.arg / 2, ?_, by rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), e2]⟩
  set ρ := √(y.1 2 ^ 2 + y.1 3 ^ 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 h
  have hsum : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq y.1
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at h
    linarith
  have hroot : √((y.1 0 / ρ) ^ 2 + (y.1 1 / ρ) ^ 2 + 1) = ρ⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (inv_nonneg.2 hρ0.le)]
    field_simp
    rw [hρ, Real.sq_sqrt h.le]
    linarith
  ext i
  fin_cases i <;>
    simp [doubledPoint, doubledVec, hroot, mul_div_cancel₀ _ (two_ne_zero' ℝ), e2, e3,
      mul_div_cancel₀ _ hρ0.ne']

/-- The height left by the tunnel is not positive in the middle of the tunnel. -/
theorem tunnelHeight_nonpos {Y φ : ℝ} (h1 : -1 / 25 ≤ Y) (h2 : Y ≤ 19 / 100)
    (hφ : 1 - 1 / 39999 ≤ Real.cos φ) : tunnelHeight (unradial (planeHeight Y φ)) ≤ 0 := by
  obtain ⟨s1, s2⟩ := slope_bounds
  obtain ⟨c1, c2⟩ := holeCentre_bounds
  obtain ⟨l1, l2⟩ := lowEnd_bounds
  obtain ⟨u1, u2⟩ := highEnd_bounds
  set n := (5 + 4 * Y) / 9 with hn
  have hn0 : 0 < n := by rw [hn]; linarith
  set U := unlevel n with hU
  have hd : 0 < 1 - slope * Y := by nlinarith
  have hUe : U = (holeCentre ^ 2 + Y * offset) / (1 - slope * Y) := by
    rw [hU, unlevel, show (9 * n - 5) / 4 = Y by rw [hn]; ring]
  have hU1 : 56 / 100 ≤ U := by
    rw [hUe, le_div_iff₀ hd, offset]
    nlinarith [sq_nonneg (holeCentre - 795 / 1000)]
  have hU2 : U ≤ 74 / 100 := by
    rw [hUe, div_le_iff₀ hd, offset]
    nlinarith [sq_nonneg (holeCentre - 810 / 1000)]
  have hU0 : 0 ≤ U := by linarith
  have hv : unradial (planeHeight Y φ) =
      (√U : ℂ) * Complex.exp ((φ : ℝ) * Complex.I) := by
    rw [unradial, normSq_planeHeight (by linarith), ← hn, ← hU, planeHeight, ← hn,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
      div_mul_cancel₀ _ hn0.ne']
  have r1 : 748 / 1000 ≤ √U := (Real.le_sqrt (by norm_num) hU0).2 (by norm_num; linarith)
  have r2 : √U ≤ 862 / 1000 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num; linarith)
  have hcirc : circleFn lowEnd highEnd (unradial (planeHeight Y φ)) ≤ 0 := by
    rw [circleFn, hv, map_mul, normSq_ofReal, normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hprod : (√U - lowEnd) * (√U - highEnd) ≤ -(18 / 1000) * (8 / 1000) := by
      nlinarith
    have hcos : (lowEnd + highEnd) * √U * (1 - Real.cos φ) ≤ 1620 / 1000 * (862 / 1000) *
        (1 / 39999) := by
      apply mul_le_mul (mul_le_mul (by linarith) r2 (Real.sqrt_nonneg _) (by norm_num))
        (by linarith) (by linarith [Real.cos_le_one φ]) (by norm_num)
    nlinarith
  have hd2 : holeDist (unradial (planeHeight Y φ)) ≤ bendSq (5 / 4) (1 / 2) := by
    have h := holeDist_sub (unradial (planeHeight Y φ))
    have : circleFn lowEnd highEnd (unradial (planeHeight Y φ)) / chartRadius ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hcirc (sq_nonneg _)
    linarith
  have : ¬ cover (holeDist (unradial (planeHeight Y φ))) < 1 / 2 :=
    fun h => not_lt.2 hd2 (cover_lt_half_iff.1 h)
  unfold tunnelHeight
  linarith

/-- **A band of the half sphere of the tunnel lies inside the first side.** -/
theorem mem_interior_sideOne_of_band {y : S3} (h2 : 0 < y.1 2)
    (h3 : 40000 * y.1 3 ^ 2 < y.1 2 ^ 2) (hl : -(y.1 2) < 25 * y.1 1)
    (hu : 100 * y.1 1 < 19 * y.1 2) : y ∈ interior sideOne := by
  refine interior_maximal (t := {y : S3 | 0 < y.1 2 ∧ 40000 * y.1 3 ^ 2 < y.1 2 ^ 2 ∧
    -(y.1 2) < 25 * y.1 1 ∧ 100 * y.1 1 < 19 * y.1 2}) (fun z hz => ?_) ?_ ⟨h2, h3, hl, hu⟩
  · obtain ⟨z2, z3, zl, zu⟩ := hz
    by_contra hn
    have hw : 0 < z.1 2 ^ 2 + z.1 3 ^ 2 := by positivity
    obtain ⟨θ, he, hc⟩ := exists_doubledPoint_eq hw
    set ρ := √(z.1 2 ^ 2 + z.1 3 ^ 2) with hρ
    have hρ0 : 0 < ρ := Real.sqrt_pos.2 hw
    have hρ2 : z.1 2 ≤ ρ := Real.le_sqrt_of_sq_le (by nlinarith)
    have b1 : -1 / 25 ≤ z.1 1 / ρ := by rw [le_div_iff₀ hρ0]; nlinarith
    have b2 : z.1 1 / ρ ≤ 19 / 100 := by rw [div_le_iff₀ hρ0]; nlinarith
    have b3 : 1 - 1 / 39999 ≤ Real.cos (2 * θ) := by
      rw [hc, le_div_iff₀ hρ0]
      have : ρ ≤ z.1 2 * (1 + 1 / 40000) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      nlinarith
    obtain ⟨hY, hX⟩ := (doubledPoint_mem_compl_sideOne_iff (W := (z.1 0 / ρ, z.1 1 / ρ))
      (by simp only; linarith) he).1 hn
    have hT := tunnelHeight_nonpos b1 b2 b3
    simp only [surfaceHeightSq] at hX hY
    nlinarith [sq_nonneg (z.1 0 / ρ)]
  · show IsOpen ({y : S3 | 0 < y.1 2} ∩ ({y : S3 | 40000 * y.1 3 ^ 2 < y.1 2 ^ 2} ∩
      ({y : S3 | -(y.1 2) < 25 * y.1 1} ∩ {y : S3 | 100 * y.1 1 < 19 * y.1 2})))
    refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter
      ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_))) <;> fun_prop

/-- The open tube lies inside the first side. -/
theorem mem_interior_sideOne_of_tube {y : S3} (h : y.1 2 ^ 2 + y.1 3 ^ 2 < 1 / 2) :
    y ∈ interior sideOne :=
  interior_maximal (t := {y : S3 | y.1 2 ^ 2 + y.1 3 ^ 2 < 1 / 2})
    (fun z hz => Or.inl ((mem_closedTube_iff z).2 (le_of_lt hz)))
    (isOpen_lt (by fun_prop) continuous_const) h

/-- The inside of the first side misses the second side. -/
theorem notMem_sideTwo_of_interior {y : S3} (h : y ∈ interior sideOne) : y ∉ sideTwo := by
  rw [sideTwo, closure_compl]
  exact fun h' => h' h

/-- The point of the circle through the tunnel lies inside the first side. -/
theorem tunnelLoop_mem {y : S3} {t : ℝ} (h1 : y.1 1 = 60 / 169 * (1 + Real.sin t))
    (h2 : y.1 2 = (25 - 144 * Real.sin t) / 169) (h3 : y.1 3 = 0) :
    y ∈ interior sideOne := by
  have s1 := Real.sin_le_one t
  have s2 := Real.neg_one_le_sin t
  rcases lt_or_ge (y.1 2 ^ 2 + y.1 3 ^ 2) (1 / 2) with h | h
  · exact mem_interior_sideOne_of_tube h
  rw [h2, h3] at h
  have hs : Real.sin t ≤ -655 / 1000 := by
    by_contra hlt
    have ha : (25 - 144 * Real.sin t) / 169 ≤ 7062 / 10000 := by
      rw [div_le_iff₀ (by norm_num)]; linarith [not_le.1 hlt]
    have hb : -(7062 / 10000) ≤ (25 - 144 * Real.sin t) / 169 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith [sq_le_sq' hb ha]
  refine mem_interior_sideOne_of_band ?_ ?_ ?_ ?_ <;> rw [h2] <;> (try rw [h3]) <;>
    (try rw [h1]) <;> (try norm_num) <;> nlinarith

/-- Bounds for the bend. -/
theorem bendReal_bounds {r : ℝ} :
    (seamRe ≤ r → 1 / 2 ≤ bendReal r) ∧ (0 ≤ r → 0 ≤ bendReal r) ∧
      (r ≤ 1 → bendReal r ≤ 1) := by
  obtain ⟨b1, b2⟩ := seamRe_bounds
  have hp : 0 < 2 * seamRe := by linarith
  have hq : 0 < 2 * (1 - seamRe) := by linarith
  unfold bendReal
  split_ifs with h
  · have hr : r / (2 * seamRe) ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
    refine ⟨fun h' => ?_, fun h' => div_nonneg h' hp.le, fun _ => by linarith⟩
    rw [le_antisymm h h', le_div_iff₀ hp]; linarith
  · have h0 : 0 ≤ (r - seamRe) / (2 * (1 - seamRe)) := div_nonneg (by linarith) hq.le
    refine ⟨fun _ => by linarith, fun _ => by linarith, fun h' => ?_⟩
    have : (r - seamRe) / (2 * (1 - seamRe)) ≤ 1 / 2 := by rw [div_le_iff₀ hq]; linarith
    linarith

/-- The windings of the phases on the great circle `z = 2 w`. -/
theorem windings_lineCircle_two (c : C(ℝ, ↥sideOne))
    (hc : ∀ t, (c t : S3) = lineCircle 2 0 t) (i : Fin 2) :
    HasWinding (fun t => sidePhase i (c t)) (-1) := by
  have hper : c (2 * Real.pi) = c 0 := Subtype.ext (by
    rw [hc, hc]; simpa using (lineCircle 2).periodic 0 0)
  refine hasWinding_puncturePhase (z := sideOneMap.comp c) (congrArg sideOneMap hper)
    (θ := fun t => Real.pi / 2 - t) (by fun_prop) (by push_cast; ring) fun t _ => ?_
  have hr5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5 : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  set r := 2 / √5 with hr
  have hrb : 89 / 100 ≤ r ∧ r ≤ 9 / 10 := by
    rw [hr, le_div_iff₀ h5, div_le_iff₀ h5]
    constructor <;> nlinarith
  have e : ((sideOneMap (c t) : ↥twicePuncturedPlane) : ℂ) =
      planeValue (r * Real.cos t) (r * Real.sin t) := by
    show planeValue ((c t : S3).1 0) ((c t : S3).1 1) = _
    have hN : √((2 * Real.cos t) ^ 2 + (2 * Real.sin t) ^ 2 + 1) = √5 := by
      congr 1; linear_combination 4 * Real.cos_sq_add_sin_sq t
    rw [hc]
    congr 1 <;>
      (show linePoint 2 (t, 0) _ = _) <;>
      simp [linePoint, windingPoint, doubledPoint, doubledVec, lineVec, r,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hN] <;> ring
  rw [ContinuousMap.comp_apply, e]
  simp only [Complex.sub_re, Complex.sub_im, planeValue, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub]
  set s := Real.sin t
  set C := Real.cos t
  have hC : C ^ 2 = 1 - s ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
  obtain ⟨g1, g2⟩ := seamRe_bounds
  have hs1 := Real.sin_le_one t
  have hs2 := Real.neg_one_le_sin t
  fin_cases i
  · simp [puncture]
    rcases le_or_gt 0 s with hs | hs
    · have := (bendReal_bounds (r := 2⁻¹ + r * s)).1 (by nlinarith)
      rcases hs.eq_or_lt with hs0 | hs0
      · rw [← hs0] at hC ⊢
        nlinarith
      · nlinarith [mul_nonneg (show 0 ≤ r by linarith) (sq_nonneg C)]
    · rcases lt_or_ge (2⁻¹ + r * s) 0 with hv | hv
      · have := bendReal_spec.2.2.2.1 _ hv
        nlinarith [mul_pos_of_neg_of_neg this hs, mul_nonneg (show 0 ≤ r by linarith) (sq_nonneg C)]
      · have := (bendReal_bounds (r := 2⁻¹ + r * s)).2.2 (by nlinarith)
        have hs3 : -(57 / 100) ≤ s := by norm_num at hv; nlinarith
        nlinarith [(bendReal_bounds (r := 2⁻¹ + r * s)).2.1 hv]
  · simp [puncture]
    rcases le_or_gt s 0 with hs | hs
    · have h1 : bendReal (2⁻¹ + r * s) ≤ 1 :=
        (bendReal_bounds (r := 2⁻¹ + r * s)).2.2 (by nlinarith)
      rcases hs.eq_or_lt with hs0 | hs0
      · rw [hs0] at hC ⊢
        nlinarith
      · have hne : bendReal (2⁻¹ + r * s) ≠ 1 := fun h' => by
          have := (bendReal_spec.2.2.1 _).1 h'
          norm_num at this
          nlinarith
        nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_ne h1 hne)) hs0,
          mul_nonneg (show 0 ≤ r by linarith) (sq_nonneg C)]
    · rcases lt_or_ge 1 (2⁻¹ + r * s) with hv | hv
      · have := bendReal_spec.2.2.2.2 _ hv
        nlinarith [mul_pos (sub_pos.2 this) hs, mul_nonneg (show 0 ≤ r by linarith) (sq_nonneg C)]
      · have := (bendReal_bounds (r := 2⁻¹ + r * s)).1 (by nlinarith)
        have hs3 : s ≤ 57 / 100 := by norm_num at hv; nlinarith
        nlinarith

/-- The windings of the phases on the circle through the tunnel. -/
theorem windings_tunnelLoop (c : C(ℝ, ↥sideOne)) (hper : c (2 * Real.pi) = c 0)
    (h0 : ∀ t, (c t : S3).1 0 = 12 / 13 * Real.cos t)
    (h1 : ∀ t, (c t : S3).1 1 = 60 / 169 * (1 + Real.sin t)) (i : Fin 2) :
    HasWinding (fun t => sidePhase i (c t)) (if i = 0 then 0 else -1) := by
  obtain ⟨g1, g2⟩ := seamRe_bounds
  fin_cases i
  · refine hasWinding_puncturePhase (z := sideOneMap.comp c) (congrArg sideOneMap hper)
      (θ := fun _ => 0) continuous_const (by simp) fun t _ => ?_
    have e : ((sideOneMap (c t) : ↥twicePuncturedPlane) : ℂ) =
        planeValue ((c t : S3).1 0) ((c t : S3).1 1) := rfl
    rw [ContinuousMap.comp_apply, e]
    simp [puncture, planeValue, h0, h1]
    have := (bendReal_bounds (r := 2⁻¹ + 60 / 169 * (1 + Real.sin t))).1
      (by nlinarith [Real.neg_one_le_sin t])
    linarith
  · refine hasWinding_puncturePhase (z := sideOneMap.comp c) (congrArg sideOneMap hper)
      (θ := fun t => Real.pi / 2 - t) (by fun_prop) (by simp; ring) fun t _ => ?_
    have e : ((sideOneMap (c t) : ↥twicePuncturedPlane) : ℂ) =
        planeValue ((c t : S3).1 0) ((c t : S3).1 1) := rfl
    rw [ContinuousMap.comp_apply, e]
    simp [puncture, planeValue, h0, h1, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    set s := Real.sin t
    set C := Real.cos t
    set v := 2⁻¹ + 60 / 169 * (1 + s) with hv
    have hC : C ^ 2 = 1 - s ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
    have s1 := Real.sin_le_one t
    have s2 := Real.neg_one_le_sin t
    have hv' : v = 1 / 2 + 60 / 169 * (1 + s) := by rw [hv]; norm_num
    rcases le_or_gt s (41 / 100) with hs | hs
    · rcases le_or_gt 0 s with hs0 | hs0
      · have := (bendReal_bounds (r := v)).1 (by rw [hv']; linarith)
        nlinarith
      · have hlt : v < 1 := by rw [hv']; linarith
        have h1' := (bendReal_bounds (r := v)).2.2 hlt.le
        have hne : bendReal v ≠ 1 := fun h' => hlt.ne ((bendReal_spec.2.2.1 _).1 h')
        nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_ne h1' hne)) hs0]
    · have := bendReal_spec.2.2.2.2 v (by rw [hv']; linarith)
      nlinarith [mul_pos (sub_pos.2 this) (show 0 < s by linarith)]

end FloerLinks.Greene.SolidTorusBraid

end
