/-
Two trivial knots: a circle of `ℝ³` with a wavy height, and a small circle of the three-sphere.
-/
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Links2.ThinPosition.Period

/-!
# Two trivial knots

The wavy circle of `ℝ³` lies over the unit circle of the plane, and its height has two minima and
two maxima, with the critical values `-237/13 < 1 < 21/5 < 15`.  The small circle of the
three-sphere lies in a plane parallel to the last two axes of `ℝ⁴`.

## Main results

* `Published2.ThinPosition.wavyCircle`: the wavy circle.
* `Published2.ThinPosition.wave_waveCritical`, `Published2.ThinPosition.deriv_wave_ne_zero`: the
  critical points and the critical values of its height.
* `Published2.ThinPosition.unknot_isotopic_wavyCircle`: the wavy circle is a trivial knot.
* `Published2.ThinPosition.smallCircle`: the small circle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2.ThinPosition

/-! ### The wavy circle -/

/-- The height of the wavy circle, `7 cos 2s + 4 sin 2s - 8 cos s + 8 sin s`. -/
def wave (s : ℝ) : ℝ :=
  7 * (Real.cos s ^ 2 - Real.sin s ^ 2) + 8 * (Real.cos s * Real.sin s) - 8 * Real.cos s +
    8 * Real.sin s

/-- The derivative of the height of the wavy circle is a product. -/
theorem hasDerivAt_wave (s : ℝ) :
    HasDerivAt wave (2 * (Real.cos s - Real.sin s + 1) * (11 * Real.cos s - 3 * Real.sin s - 7)) s := by
  have hc := Real.hasDerivAt_cos s
  have hs := Real.hasDerivAt_sin s
  have h := (((((hc.pow 2).sub (hs.pow 2)).const_mul 7).add ((hc.mul hs).const_mul 8)).sub
    (hc.const_mul 8)).add (hs.const_mul 8)
  refine h.congr_deriv ?_
  have e := Real.sin_sq_add_cos_sq s
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linear_combination (-14 : ℝ) * e

/-- The second derivative of the height of the wavy circle. -/
theorem hasDerivAt_deriv_wave (s : ℝ) :
    HasDerivAt (deriv wave) (2 * (-Real.sin s - Real.cos s) *
      (11 * Real.cos s - 3 * Real.sin s - 7) + 2 * (Real.cos s - Real.sin s + 1) *
      (-11 * Real.sin s - 3 * Real.cos s)) s := by
  have hd : deriv wave = fun s =>
      2 * (Real.cos s - Real.sin s + 1) * (11 * Real.cos s - 3 * Real.sin s - 7) :=
    funext fun s => (hasDerivAt_wave s).deriv
  rw [hd]
  have hc := Real.hasDerivAt_cos s
  have hs := Real.hasDerivAt_sin s
  have h := (((hc.fun_sub hs).add_const 1).const_mul 2).fun_mul
    (((hc.const_mul 11).fun_sub (hs.const_mul 3)).sub_const 7)
  exact h.congr_deriv (by ring)

/-- The height of the wavy circle has four critical points in a period, at the points
`(5/13, -12/13)`, `(4/5, 3/5)`, `(0, 1)` and `(-1, 0)` of the circle. -/
theorem cos_sin_of_deriv_wave_eq_zero {s : ℝ} (h : deriv wave s = 0) :
    (Real.cos s = 5 / 13 ∧ Real.sin s = -12 / 13) ∨ (Real.cos s = 4 / 5 ∧ Real.sin s = 3 / 5) ∨
      (Real.cos s = 0 ∧ Real.sin s = 1) ∨ (Real.cos s = -1 ∧ Real.sin s = 0) := by
  rw [(hasDerivAt_wave s).deriv] at h
  have e := Real.sin_sq_add_cos_sq s
  rcases mul_eq_zero.1 h with h | h
  · have h1 : Real.sin s = Real.cos s + 1 := by linarith
    rw [h1] at e
    have h2 : Real.cos s * (Real.cos s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨h2, by rw [h1, h2]; norm_num⟩))
    · have h3 : Real.cos s = -1 := by linarith
      exact Or.inr (Or.inr (Or.inr ⟨h3, by rw [h1, h3]; norm_num⟩))
  · have h1 : Real.sin s = (11 * Real.cos s - 7) / 3 := by linarith
    rw [h1] at e
    have h2 : (13 * Real.cos s - 5) * (5 * Real.cos s - 4) = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h2 | h2
    · have h3 : Real.cos s = 5 / 13 := by linarith
      exact Or.inl ⟨h3, by rw [h1, h3]; norm_num⟩
    · have h3 : Real.cos s = 4 / 5 := by linarith
      exact Or.inr (Or.inl ⟨h3, by rw [h1, h3]; norm_num⟩)

/-- A circle whose height is a multiple of that of the wavy circle. -/
def waveCurve (u s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, Real.sin s, u * wave s]

/-- The family of these circles is smooth. -/
theorem contDiff_waveCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => waveCurve p.1 p.2 := by
  have hw : ContDiff ℝ ∞ wave := by
    unfold wave
    have hc : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
    have hs : ContDiff ℝ ∞ Real.sin := Real.contDiff_sin
    fun_prop
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp contDiff_snd
  · exact Real.contDiff_sin.comp contDiff_snd
  · exact contDiff_fst.mul (hw.comp contDiff_snd)

/-- Each of these curves has period `2π`. -/
theorem periodic_waveCurve (u : ℝ) : Function.Periodic (waveCurve u) (2 * Real.pi) := by
  intro s
  simp only [waveCurve, wave, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of these curves vanishes nowhere. -/
theorem deriv_waveCurve_ne_zero (u s : ℝ) : deriv (waveCurve u) s ≠ 0 := by
  have h : HasDerivAt (waveCurve u) (!₂[-Real.sin s, Real.cos s, u * (2 *
      (Real.cos s - Real.sin s + 1) * (11 * Real.cos s - 3 * Real.sin s - 7))] :
      EuclideanSpace ℝ (Fin 3)) s := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos s
    · exact Real.hasDerivAt_sin s
    · exact (hasDerivAt_wave s).const_mul u
  rw [h.deriv]
  intro h0
  have h1 : -Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : Real.cos s = 0 := congrFun (congrArg WithLp.ofLp h0) 1
  have e := Real.sin_sq_add_cos_sq s
  rw [h2, neg_eq_zero.1 h1] at e
  norm_num at e

/-- Each of these curves is injective modulo its period. -/
theorem waveCurve_injective {u s t : ℝ} (h : waveCurve u s = waveCurve u t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (congrFun (congrArg WithLp.ofLp h) 0)
    (congrFun (congrArg WithLp.ofLp h) 1)

/-- The *wavy circle*: the unit circle of the plane, lifted to the height
`7 cos 2s + 4 sin 2s - 8 cos s + 8 sin s`. -/
def wavyCircle : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => waveCurve 1)
    (fun _ => contDiff_waveCurve.comp (contDiff_const.prodMk contDiff_id))
    (fun _ => periodic_waveCurve 1) (fun _ => deriv_waveCurve_ne_zero 1)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, waveCurve_injective h⟩)

/-- The critical points of the height on the wavy circle, in the order of the circle. -/
def waveCritical : Fin 5 → ℝ :=
  ![-Real.arccos (5 / 13), Real.arcsin (3 / 5), Real.pi / 2, Real.pi,
    -Real.arccos (5 / 13) + 2 * Real.pi]

/-- The critical values of the height on the wavy circle, in the order of the circle. -/
def waveValue : Fin 5 → ℝ := ![-237 / 13, 21 / 5, 1, 15, -237 / 13]

/-- The cosine and the sine of the first critical point. -/
theorem cos_sin_waveCritical_zero : Real.cos (-Real.arccos (5 / 13)) = 5 / 13 ∧
    Real.sin (-Real.arccos (5 / 13)) = -12 / 13 := by
  constructor
  · rw [Real.cos_neg, Real.cos_arccos (by norm_num) (by norm_num)]
  · rw [Real.sin_neg, Real.sin_arccos, show (1 - (5 / 13) ^ 2 : ℝ) = (12 / 13) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

/-- The cosine and the sine of the second critical point. -/
theorem cos_sin_waveCritical_one : Real.cos (Real.arcsin (3 / 5)) = 4 / 5 ∧
    Real.sin (Real.arcsin (3 / 5)) = 3 / 5 := by
  constructor
  · rw [Real.cos_arcsin, show (1 - (3 / 5) ^ 2 : ℝ) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · exact Real.sin_arcsin (by norm_num) (by norm_num)

/-- The values of the height at the critical points. -/
theorem wave_waveCritical (i : Fin 5) : wave (waveCritical i) = waveValue i := by
  have h0 := cos_sin_waveCritical_zero
  have h1 := cos_sin_waveCritical_one
  fin_cases i
  · change wave (-Real.arccos (5 / 13)) = -237 / 13
    rw [wave, h0.1, h0.2]
    norm_num
  · change wave (Real.arcsin (3 / 5)) = 21 / 5
    rw [wave, h1.1, h1.2]
    norm_num
  · change wave (Real.pi / 2) = 1
    rw [wave, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · change wave Real.pi = 15
    rw [wave, Real.cos_pi, Real.sin_pi]
    norm_num
  · change wave (-Real.arccos (5 / 13) + 2 * Real.pi) = -237 / 13
    rw [wave, Real.cos_add_two_pi, Real.sin_add_two_pi, h0.1, h0.2]
    norm_num

/-- The derivative of the height vanishes at the critical points. -/
theorem deriv_wave_waveCritical (i : Fin 5) : deriv wave (waveCritical i) = 0 := by
  have h0 := cos_sin_waveCritical_zero
  have h1 := cos_sin_waveCritical_one
  rw [(hasDerivAt_wave _).deriv]
  fin_cases i
  · change 2 * (Real.cos (-Real.arccos (5 / 13)) - Real.sin (-Real.arccos (5 / 13)) + 1) *
      (11 * Real.cos (-Real.arccos (5 / 13)) - 3 * Real.sin (-Real.arccos (5 / 13)) - 7) = 0
    rw [h0.1, h0.2]
    norm_num
  · change 2 * (Real.cos (Real.arcsin (3 / 5)) - Real.sin (Real.arcsin (3 / 5)) + 1) *
      (11 * Real.cos (Real.arcsin (3 / 5)) - 3 * Real.sin (Real.arcsin (3 / 5)) - 7) = 0
    rw [h1.1, h1.2]
    norm_num
  · change 2 * (Real.cos (Real.pi / 2) - Real.sin (Real.pi / 2) + 1) *
      (11 * Real.cos (Real.pi / 2) - 3 * Real.sin (Real.pi / 2) - 7) = 0
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · change 2 * (Real.cos Real.pi - Real.sin Real.pi + 1) *
      (11 * Real.cos Real.pi - 3 * Real.sin Real.pi - 7) = 0
    rw [Real.cos_pi, Real.sin_pi]
    norm_num
  · change 2 * (Real.cos (-Real.arccos (5 / 13) + 2 * Real.pi) -
      Real.sin (-Real.arccos (5 / 13) + 2 * Real.pi) + 1) *
      (11 * Real.cos (-Real.arccos (5 / 13) + 2 * Real.pi) -
        3 * Real.sin (-Real.arccos (5 / 13) + 2 * Real.pi) - 7) = 0
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi, h0.1, h0.2]
    norm_num

/-- The critical points are in the order of the circle. -/
theorem strictMono_waveCritical : StrictMono waveCritical := by
  have hpi := Real.pi_pos
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change -Real.arccos (5 / 13) < Real.arcsin (3 / 5)
    have h1 : 0 < Real.arcsin (3 / 5) := Real.arcsin_pos.2 (by norm_num)
    linarith [Real.arccos_nonneg (5 / 13)]
  · exact Real.arcsin_lt_pi_div_two.2 (by norm_num)
  · change Real.pi / 2 < Real.pi
    linarith
  · change Real.pi < -Real.arccos (5 / 13) + 2 * Real.pi
    have h1 : Real.arccos (5 / 13) < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
    linarith

/-- There are no critical points between those of the list. -/
theorem deriv_wave_ne_zero (i : Fin 4) (t : ℝ)
    (ht : t ∈ Ioo (waveCritical i.castSucc) (waveCritical i.succ)) : deriv wave t ≠ 0 := by
  intro h
  have hpi := Real.pi_pos
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, Real.cos t = Real.cos (waveCritical j.castSucc) ∧
      Real.sin t = Real.sin (waveCritical j.castSucc) := by
    rcases cos_sin_of_deriv_wave_eq_zero h with h | h | h | h
    · exact ⟨0, h.1.trans cos_sin_waveCritical_zero.1.symm,
        h.2.trans cos_sin_waveCritical_zero.2.symm⟩
    · exact ⟨1, h.1.trans cos_sin_waveCritical_one.1.symm,
        h.2.trans cos_sin_waveCritical_one.2.symm⟩
    · exact ⟨2, h.1.trans Real.cos_pi_div_two.symm, h.2.trans Real.sin_pi_div_two.symm⟩
    · exact ⟨3, h.1.trans Real.cos_pi.symm, h.2.trans Real.sin_pi.symm⟩
  have he : wavyCircle 0 t = wavyCircle 0 (waveCritical j.castSucc) := by
    change waveCurve 1 t = waveCurve 1 (waveCritical j.castSucc)
    simp only [waveCurve, wave, hj.1, hj.2]
  have hm := strictMono_waveCritical
  have hmem : ∀ j : Fin 4, waveCritical j.castSucc ∈
      Ico (waveCritical 0) (waveCritical 0 + 2 * Real.pi) := fun j =>
    ⟨hm.monotone (Fin.zero_le _), hm (Fin.castSucc_lt_last j)⟩
  have ht' : t ∈ Ico (waveCritical 0) (waveCritical 0 + 2 * Real.pi) :=
    ⟨(hmem i).1.trans ht.1.le, ht.2.trans_le (hm.monotone (Fin.le_last i.succ))⟩
  rw [injOn_Ico wavyCircle _ ht' (hmem j) he] at ht
  have h1 := hm.lt_iff_lt.1 ht.1
  have h2 := hm.lt_iff_lt.1 ht.2
  exact absurd (Fin.castSucc_lt_iff_succ_le.1 h1) (not_le.2 h2)

/-- The wavy circle is a trivial knot. -/
theorem unknot_isotopic_wavyCircle : Knot.unknot.IsotopicB wavyCircle :=
  Knot.Link.isotopic_of_curveFamily Knot.unknot wavyCircle (fun u _ => waveCurve u)
    (fun _ => contDiff_waveCurve) (fun u _ _ => periodic_waveCurve u)
    (fun u _ _ t => deriv_waveCurve_ne_zero u t)
    (fun u _ i j s t h => ⟨Subsingleton.elim i j, waveCurve_injective h⟩)
    (fun i t => by simp [waveCurve, Knot.unknot, Knot.unknotCurve]) (fun i t => rfl)

/-! ### The small circle -/

/-- A small circle of the three-sphere, in a plane parallel to the last two axes. -/
def smallCircleCurve (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[3 / 5, 0, 4 / 5 * Real.cos s, 4 / 5 * Real.sin s]

/-- The small circle lies on the three-sphere. -/
theorem smallCircleCurve_mem (s : ℝ) :
    smallCircleCurve s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖smallCircleCurve s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [smallCircleCurve, Matrix.cons_val]
    linear_combination (16 / 25 : ℝ) * Real.sin_sq_add_cos_sq s
  simpa [pow_eq_one_iff_of_nonneg] using h

/-- The small circle is smooth. -/
theorem contDiff_smallCircleCurve : ContDiff ℝ ∞ smallCircleCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [smallCircleCurve] <;> fun_prop

/-- The velocity of the small circle vanishes nowhere. -/
theorem deriv_smallCircleCurve_ne_zero (s : ℝ) : deriv smallCircleCurve s ≠ 0 := by
  have h : HasDerivAt smallCircleCurve
      (!₂[0, 0, 4 / 5 * -Real.sin s, 4 / 5 * Real.cos s] : EuclideanSpace ℝ (Fin 4)) s := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact hasDerivAt_const s _
    · exact hasDerivAt_const s _
    · exact (Real.hasDerivAt_cos s).const_mul _
    · exact (Real.hasDerivAt_sin s).const_mul _
  rw [h.deriv]
  intro h0
  have h1 : 4 / 5 * -Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h0) 2
  have h2 : 4 / 5 * Real.cos s = 0 := congrFun (congrArg WithLp.ofLp h0) 3
  have e := Real.sin_sq_add_cos_sq s
  rw [show Real.sin s = 0 by linarith, show Real.cos s = 0 by linarith] at e
  norm_num at e

/-- The small circle, a knot of the three-sphere. -/
def smallCircle : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  toFun _ s := ⟨smallCircleCurve s, smallCircleCurve_mem s⟩
  contMDiff' _ :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
    Manifold.contMDiff_sphere_of_contDiff contDiff_smallCircleCurve smallCircleCurve_mem
  periodic' _ s := Subtype.ext (by simp [smallCircleCurve])
  mfderiv_ne_zero' _ s :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
    Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
      ((Manifold.contMDiff_sphere_of_contDiff contDiff_smallCircleCurve
        smallCircleCurve_mem).mdifferentiableAt (by simp)) (deriv_smallCircleCurve_ne_zero s)
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    have h' : smallCircleCurve s = smallCircleCurve t := congrArg Subtype.val h
    have h1 : 4 / 5 * Real.cos s = 4 / 5 * Real.cos t := congrFun (congrArg WithLp.ofLp h') 2
    have h2 : 4 / 5 * Real.sin s = 4 / 5 * Real.sin t := congrFun (congrArg WithLp.ofLp h') 3
    exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)

end Published2.ThinPosition
