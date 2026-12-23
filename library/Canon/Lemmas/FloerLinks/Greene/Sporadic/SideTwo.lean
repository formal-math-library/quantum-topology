/-
Paths of the angle chart read on the second side of the splitting of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Reading
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Strip
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Chart
import Mathlib.Tactic.Group

/-!
# Chart paths on the second side

A point `(a, x)` of `chartDomain` gives a point of the surface on both sides, and on the
second side it goes to `outerRadius a x · e ^ (2πix)`.  In one turn `i ≤ x ≤ i + 1` the polar
coordinates vary in a star-shaped region, so the word of a path there depends only on its ends:
on the turn where each lies, and on which side of the second puncture.

## Main results

* `chartReading_trans`, `chartReading_congr`, `chartReading_symm`: the word is multiplicative.
* `chartReading_up`, `chartReading_above`, `chartReading_below`: the kinds of steps.
* `passWord_outerRadius_rim`, `passWord_outerRadius_centre`: the passes.
-/

open Set Complex Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-- The word of a path of the chart on the second side. -/
def chartReading {P Q : ↥chartDomain} (p : Path P Q) : FreeGroup (Fin 2) :=
  reading (p.map (outerMap.comp chartTwo).continuous)

/-- Homotopic chart paths read the same word. -/
theorem chartReading_congr {P Q : ↥chartDomain} {p q : Path P Q} (h : p.Homotopic q) :
    chartReading p = chartReading q :=
  reading_congr (h.map _)

/-- Chart words multiply along composite paths. -/
theorem chartReading_trans {P Q R : ↥chartDomain} (p : Path P Q) (q : Path Q R) :
    chartReading (p.trans q) = chartReading p * chartReading q := by
  rw [chartReading, Path.map_trans, reading_trans]
  rfl

/-- A reversed chart path reads the inverse word. -/
theorem chartReading_symm {P Q : ↥chartDomain} (p : Path P Q) :
    chartReading p.symm = (chartReading p)⁻¹ := by
  rw [chartReading, ← Path.map_symm, reading_symm]
  rfl

/-! ### One turn of the plane without two points -/

/-- The point with turns `x` and distance `r` from `0`. -/
def polarValue (z : ℝ × ℝ) : ℂ :=
  (z.2 : ℂ) * Complex.exp ((2 * Real.pi * z.1 : ℝ) * Complex.I)

/-- The point depends continuously on its polar coordinates. -/
theorem continuous_polarValue : Continuous polarValue := by
  unfold polarValue
  fun_prop

/-- The height of the point with given polar coordinates. -/
theorem polarValue_im (z : ℝ × ℝ) : (polarValue z).im = z.2 * Real.sin (2 * Real.pi * z.1) := by
  rw [polarValue, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The real part of the point with given polar coordinates. -/
theorem polarValue_re (z : ℝ × ℝ) : (polarValue z).re = z.2 * Real.cos (2 * Real.pi * z.1) := by
  rw [polarValue, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The polar coordinates of the plane without `0` and `1` over one turn. -/
def polarTurn (i : ℤ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (i : ℝ) (i + 1) ∧ 0 < z.2 ∧ polarValue z ∈ twicePuncturedPlane}

/-- Within a turn, off its ends, only the radius matters. -/
theorem mem_polarTurn {i : ℤ} {z : ℝ × ℝ} (h : z.1 ∈ Ioo (i : ℝ) (i + 1)) (hr : 0 < z.2) :
    z ∈ polarTurn i := by
  refine ⟨Ioo_subset_Icc_self h, hr, mem_twicePuncturedPlane.2 ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [polarValue] at e
    rcases mul_eq_zero.1 e with e | e
    · exact hr.ne' (Complex.ofReal_eq_zero.1 e)
    · exact Complex.exp_ne_zero _ e
  · have hn := congrArg norm e
    rw [polarValue, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, norm_one] at hn
    rw [polarValue, hn, Complex.ofReal_one, one_mul, Complex.exp_eq_one_iff] at e
    obtain ⟨m, hm⟩ := e
    have hm' := congrArg Complex.im hm
    simp at hm'
    have e : z.1 = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    rw [e] at h
    have h1 : i < m := by exact_mod_cast h.1
    have h2 : m < i + 1 := by exact_mod_cast h.2
    omega

/-- The middle of the turn. -/
def turnMiddle (i : ℤ) : ↥(polarTurn i) :=
  ⟨((i : ℝ) + 1 / 2, 1), mem_polarTurn ⟨by simp, by norm_num⟩ one_pos⟩

/-- One turn of the polar coordinates is simply connected. -/
theorem simplyConnectedSpace_polarTurn (i : ℤ) : SimplyConnectedSpace ↥(polarTurn i) := by
  have hstar : StarConvex ℝ (turnMiddle i).1 (polarTurn i) := by
    rintro z ⟨hx, hr, hz⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      rw [zero_smul, zero_add, one_smul]
      exact ⟨hx, hr, hz⟩
    have h1 := mul_le_mul_of_nonneg_left hx.1 hb
    have h2 := mul_le_mul_of_nonneg_left hx.2 hb
    have h3 := mul_nonneg hb hr.le
    have he : a * i + b * i = i := by rw [← add_mul, hab, one_mul]
    refine mem_polarTurn ⟨?_, ?_⟩ ?_ <;>
      simp only [turnMiddle, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
      linarith
  have : ContractibleSpace ↥(polarTurn i) := hstar.contractibleSpace ⟨_, (turnMiddle i).2⟩
  infer_instance

/-- The turn in the plane without two points. -/
def polarMap (i : ℤ) : C(↥(polarTurn i), ↥twicePuncturedPlane) :=
  ⟨fun z => ⟨polarValue z.1, z.2.2.2⟩,
    (continuous_polarValue.comp continuous_subtype_val).subtype_mk _⟩

/-- The word from a point over an end of the turn to the middle. -/
def endWord (i : ℤ) (z : ℝ × ℝ) : FreeGroup (Fin 2) :=
  if z.1 = i then 1 else sideWord z.2 * (FreeGroup.of 0)⁻¹

/-- The middle of a turn lies on the real line. -/
theorem polarMap_im_turnMiddle (i : ℤ) : (polarMap i (turnMiddle i) : ℂ).im = 0 := by
  show (polarValue _).im = 0
  rw [polarValue_im]
  simp only [turnMiddle]
  rw [one_mul, show 2 * Real.pi * ((i : ℝ) + 1 / 2) = Real.pi + i * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi]

/-- A path from an end of a turn to its middle reads the word of that end. -/
theorem reading_to_middle {i : ℤ} {z : ↥(polarTurn i)}
    (hend : z.1.1 = i ∨ z.1.1 = i + 1) (q : Path z (turnMiddle i)) :
    reading (q.map (polarMap i).continuous) = endWord i z.1 := by
  have := simplyConnectedSpace_polarTurn i
  let s : Path z.1 (turnMiddle i).1 := Path.segment _ _
  have hs : ∀ t : I, (s t).1 = (1 - (t : ℝ)) * z.1.1 + t * (i + 1 / 2) ∧
      (s t).2 = (1 - (t : ℝ)) * z.1.2 + t * 1 := fun t => by
    have e : s t = (1 - (t : ℝ)) • z.1 + (t : ℝ) • (turnMiddle i).1 :=
      (Path.segment_apply _ _ t).trans (AffineMap.lineMap_apply_module _ _ _)
    rw [e]
    simp [turnMiddle]
  have hpos : ∀ t : I, 0 < (s t).2 := fun t => by
    rw [(hs t).2]
    rcases t.2.2.eq_or_lt with h | h
    · rw [h]; norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) z.2.2.1) (mul_nonneg t.2.1 zero_le_one)
  have hmem : ∀ t, s t ∈ polarTurn i := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · rw [show t = 0 from Subtype.ext h.symm, s.source]
      exact z.2
    refine mem_polarTurn ?_ (hpos t)
    rw [(hs t).1]
    have := t.2.2
    rcases hend with e | e <;> rw [e] <;> constructor <;> nlinarith
  let q' : Path z (turnMiddle i) :=
    { toFun := fun t => ⟨s t, hmem t⟩
      continuous_toFun := s.continuous.subtype_mk _
      source' := Subtype.ext s.source
      target' := Subtype.ext s.target }
  rw [reading_congr ((SimplyConnectedSpace.paths_homotopic q q').map (polarMap i)), endWord]
  have him : ∀ t : I, ((q'.map (polarMap i).continuous) t : ℂ).im =
      (s t).2 * Real.sin (2 * Real.pi * (s t).1) := fun t => polarValue_im _
  rcases hend with e | e
  · rw [if_pos e, reading_upper _ fun t => ?_]
    rw [him, (hs t).1, e]
    exact mul_nonneg (hpos t).le (sin_two_pi_mul_nonneg (j := i)
      (by nlinarith [t.2.1]) (by nlinarith [t.2.2]))
  · rw [if_neg (by rw [e]; simp)]
    have hz : (polarMap i z : ℂ).im = 0 := by
      show (polarValue _).im = 0
      rw [polarValue_im, e, show 2 * Real.pi * ((i : ℝ) + 1) = ((2 * (i + 1) : ℤ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_int_mul_pi, mul_zero]
    rw [reading_lower _ (fun t => ?_) hz (polarMap_im_turnMiddle i)]
    · show sideWord (polarValue _).re * (sideWord (polarValue _).re)⁻¹ = _
      rw [polarValue_re, polarValue_re, e]
      simp only [turnMiddle]
      rw [show 2 * Real.pi * ((i : ℝ) + 1) = ((i + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_int_mul_two_pi, mul_one,
        show 2 * Real.pi * ((i : ℝ) + 1 / 2) = Real.pi + i * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi, one_mul]
      simp [sideWord]
    · rw [him, (hs t).1, e]
      exact mul_nonpos_of_nonneg_of_nonpos (hpos t).le (sin_two_pi_mul_nonpos (j := i)
        (by nlinarith [t.2.2]) (by nlinarith [t.2.1]))

/-- A path within one turn reads by its ends. -/
theorem reading_polar {i : ℤ} {z z' : ↥(polarTurn i)} (hz : z.1.1 = i ∨ z.1.1 = i + 1)
    (hz' : z'.1.1 = i ∨ z'.1.1 = i + 1) (q : Path z z') :
    reading (q.map (polarMap i).continuous) = endWord i z.1 * (endWord i z'.1)⁻¹ := by
  have := simplyConnectedSpace_polarTurn i
  let m : ∀ y : ↥(polarTurn i), Path y (turnMiddle i) := fun y => PathConnectedSpace.somePath _ _
  rw [reading_congr ((SimplyConnectedSpace.paths_homotopic q
    ((m z).trans (m z').symm)).map (polarMap i)), Path.map_trans, reading_trans, ← Path.map_symm,
    reading_symm, reading_to_middle hz, reading_to_middle hz']

/-! ### The steps -/

/-- A path of the chart within one turn, by its ends. -/
theorem chartReading_turn {i : ℤ} {P Q : ↥chartDomain} (p : Path P Q)
    (hx : ∀ t, (p t).1.2 ∈ Icc (i : ℝ) (i + 1)) (hP : P.1.2 = i ∨ P.1.2 = i + 1)
    (hQ : Q.1.2 = i ∨ Q.1.2 = i + 1) :
    chartReading p = endWord i (P.1.2, outerRadius P.1.1 P.1.2) *
      (endWord i (Q.1.2, outerRadius Q.1.1 Q.1.2))⁻¹ := by
  have hval : ∀ R : ↥chartDomain, polarValue (R.1.2, outerRadius R.1.1 R.1.2) =
      ((outerMap.comp chartTwo R : ↥twicePuncturedPlane) : ℂ) := fun R =>
    (outerValue_surfacePoint R.1.1 R.1.2).symm
  have hmem : ∀ R : ↥chartDomain, R.1.2 ∈ Icc (i : ℝ) (i + 1) →
      (R.1.2, outerRadius R.1.1 R.1.2) ∈ polarTurn i := fun R hR =>
    ⟨hR, outerRadius_pos _ _, (hval R).symm ▸ (outerMap.comp chartTwo R).2⟩
  have hf : Continuous fun R : ↥chartDomain => (R.1.2, outerRadius R.1.1 R.1.2) := by
    refine (continuous_snd.comp continuous_subtype_val).prodMk ?_
    have h1 : Continuous fun R : ℝ × ℝ => surfaceNorm R.1 R.2 := by
      unfold surfaceNorm
      have := continuous_surfaceHeight
      have := continuous_axial
      fun_prop
    exact (continuous_const.add ((continuous_const.mul (continuous_axial.comp continuous_fst)).div
      h1 fun R => (surfaceNorm_pos R.1 R.2).ne')).comp continuous_subtype_val
  let q : Path (⟨_, hmem P (by simpa using hx 0)⟩ : ↥(polarTurn i))
      ⟨_, hmem Q (by simpa using hx 1)⟩ :=
    { toFun := fun t => ⟨_, hmem (p t) (hx t)⟩
      continuous_toFun := (hf.comp p.continuous).subtype_mk _
      source' := by simp
      target' := by simp }
  have he : ∀ R h, polarMap i ⟨(R.1.2, outerRadius R.1.1 R.1.2), h⟩ =
      outerMap.comp chartTwo R := fun R h => Subtype.ext (hval R)
  rw [chartReading, show p.map (outerMap.comp chartTwo).continuous =
    (q.map (polarMap i).continuous).cast (he P _).symm (he Q _).symm from
      Path.ext (funext fun t => (he (p t) (hmem _ (hx t))).symm), reading_cast,
    reading_polar hP hQ q]

/-- A turn forwards reads the pass at its end. -/
theorem chartReading_up {i : ℤ} {P Q : ↥chartDomain} (p : Path P Q)
    (hx : ∀ t, (p t).1.2 ∈ Icc (i : ℝ) (i + 1)) (hP : P.1.2 = i) (hQ : Q.1.2 = i + 1) :
    chartReading p = passWord (outerRadius Q.1.1 Q.1.2) := by
  rw [chartReading_turn p hx (Or.inl hP) (Or.inr hQ), endWord, endWord, if_pos hP,
    if_neg (by rw [hQ]; simp), one_mul, mul_inv_rev, inv_inv]
  have := outerRadius_pos Q.1.1 Q.1.2
  rw [sideWord, passWord, if_neg this.le.not_gt]
  split_ifs with h
  · simp
  · simp

/-- A path that leaves a whole turn forwards and comes back to it reads `1`. -/
theorem chartReading_above {i : ℤ} {P Q : ↥chartDomain} (p : Path P Q)
    (hx : ∀ t, (p t).1.2 ∈ Icc (i : ℝ) (i + 1)) (hP : P.1.2 = i) (hQ : Q.1.2 = i) :
    chartReading p = 1 := by
  rw [chartReading_turn p hx (Or.inl hP) (Or.inl hQ), endWord, endWord, if_pos hP, if_pos hQ,
    inv_one, one_mul]

/-- A path that leaves a whole turn backwards and comes back to it reads the change of side. -/
theorem chartReading_below {i : ℤ} {P Q : ↥chartDomain} (p : Path P Q)
    (hx : ∀ t, (p t).1.2 ∈ Icc ((i : ℝ) - 1) i) (hP : P.1.2 = i) (hQ : Q.1.2 = i) :
    chartReading p = sideWord (outerRadius P.1.1 P.1.2) *
      (sideWord (outerRadius Q.1.1 Q.1.2))⁻¹ := by
  rw [chartReading_turn (i := i - 1) p (fun t => by simpa using hx t) (Or.inr (by simp [hP]))
    (Or.inr (by simp [hQ])), endWord, endWord, if_neg (by simp [hP]; linarith),
    if_neg (by simp [hQ]; linarith)]
  group

/-! ### The passes -/

/-- Near the rim or beyond the hole a crossing is an outer pass. -/
theorem passWord_outerRadius_rim {a : ℝ} (h : 7 / 8 ≤ Real.cos a ∨ highEnd ≤ meridRadius a)
    (x : ℝ) : passWord (outerRadius a x) = FreeGroup.of 1 ∧
      sideWord (outerRadius a x) = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 := by
  have h1 : 1 < outerRadius a x :=
    h.elim (fun h => (one_lt_outerRadius h x).2) (fun h => one_lt_outerRadius_of_le h x)
  refine ⟨if_neg h1.le.not_gt, ?_⟩
  rw [sideWord, if_neg (outerRadius_pos a x).le.not_gt, if_neg h1.le.not_gt]

/-- Near the centred hole or before the right hole a crossing is an inner pass. -/
theorem passWord_outerRadius_centre {a : ℝ} (h : Real.cos a ≤ -7 / 8 ∨ meridRadius a ≤ lowEnd)
    (x : ℝ) : passWord (outerRadius a x) = FreeGroup.of 0 ∧ sideWord (outerRadius a x) = 1 := by
  have h1 : outerRadius a x < 1 :=
    h.elim (fun h => (outerRadius_lt_one h x).2) (fun h => outerRadius_lt_one_of_lt h x)
  refine ⟨if_pos h1, ?_⟩
  rw [sideWord, if_neg (outerRadius_pos a x).le.not_gt, if_pos h1]

end FloerLinks.Greene.Sporadic

end
