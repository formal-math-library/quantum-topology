/-
A steep line, a longitude and its finger on the torus, for a triangle that passes a point.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Points
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordFinger

/-!
# A steep line, a longitude and its finger

On the torus with the angles `π + u` and `π + v` the line `v = 4 u` crosses the longitude `u = 0`
once and the finger `u = - cos v` three times, at the zeros of `u + cos 4 u`.  One of them is
negative and two are positive.

## Main definitions

* `FloerTheory.PassingTriangle.pt`: the point of the torus with given coordinates.
* `FloerTheory.PassingTriangle.steep`: the line.
* `FloerTheory.PassingTriangle.crossing`: the three zeros.
* `FloerTheory.PassingTriangle.startCorner`, `topCorner`, `corner`: the crossings of the circles.

## Main results

* `FloerTheory.PassingTriangle.add_cos_eq_zero_iff`: there are no other zeros.
* `FloerTheory.PassingTriangle.add_cos_pos`, `FloerTheory.PassingTriangle.add_cos_neg`: the signs
  between them.
* `FloerTheory.PassingTriangle.mem_steep_inter_finger`: the crossings of the line and the finger.
-/

open Set HeegaardFloer
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerTheory.PassingTriangle

/-! ### The zeros of `u + cos 4 u` -/

/-- On the left of zero the function `u + cos 4 u` increases where it is not negative. -/
theorem strictMonoOn_add_cos : StrictMonoOn (fun u => u + Real.cos (4 * u)) (Icc (-(π / 8)) 0) :=
  fun u hu v hv huv => by
    refine add_lt_add huv ?_
    rw [← Real.cos_neg (4 * u), ← Real.cos_neg (4 * v)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hv.2])
      (by linarith [hu.1, Real.pi_pos]) (by linarith)

/-- Between `π / 8` and `3 π / 8` the function `u + cos 4 u` is strictly convex. -/
theorem strictConvexOn_add_cos :
    StrictConvexOn ℝ (Icc (π / 8) (3 * π / 8)) fun u => u + Real.cos (4 * u) := by
  refine ⟨convex_Icc _ _, fun u hu v hv huv a b ha hb hab => ?_⟩
  have h := strictConcaveOn_cos_Icc.2 (x := 4 * u - π) (y := 4 * v - π)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩
    (fun e => huv (by linarith)) ha hb hab
  simp only [smul_eq_mul, Real.cos_sub_pi] at h ⊢
  rw [show a * (4 * u - π) + b * (4 * v - π) = 4 * (a * u + b * v) - π by
    linear_combination -π * hab, Real.cos_sub_pi] at h
  linarith

/-- Values of `u + cos 4 u`. -/
theorem add_cos_values : -(1 / 4) + Real.cos (4 * -(1 / 4)) > 0 ∧
    1 / 2 + Real.cos (4 * (1 / 2)) > 0 ∧ π / 4 + Real.cos (4 * (π / 4)) < 0 ∧
    19 / 20 + Real.cos (4 * (19 / 20)) > 0 := by
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : Real.cos (π / 3) < Real.cos 1 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi zero_le_one (by linarith) (by linarith)
    rw [Real.cos_pi_div_three] at h
    norm_num
    linarith
  · have h : Real.cos (π - π / 3) < Real.cos 2 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi zero_le_two (by linarith) (by linarith)
    rw [Real.cos_pi_sub, Real.cos_pi_div_three] at h
    norm_num
    linarith
  · rw [mul_div_cancel₀ _ (by norm_num), Real.cos_pi]
    linarith
  · have h := Real.cos_le_one_sub_mul_cos_sq (x := 19 / 5 - π) (by
      rw [abs_le]
      constructor <;> linarith)
    rw [Real.cos_sub_pi] at h
    have h5 : 2 / π ^ 2 * (19 / 5 - π) ^ 2 > 1 / 20 := by
      rw [gt_iff_lt, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      nlinarith
    norm_num
    linarith

/-- The zeros exist. -/
theorem exists_zeros : ∃ c : Fin 3 → ℝ, (∀ i, c i + Real.cos (4 * c i) = 0) ∧
    c 0 ∈ Ioo (-(π / 8)) (-(1 / 4)) ∧ c 1 ∈ Ioo (1 / 2) (π / 4) ∧ c 2 ∈ Ioo (π / 4) (19 / 20) := by
  have hc : Continuous fun u : ℝ => u + Real.cos (4 * u) := by fun_prop
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  obtain ⟨v1, v2, v3, v4⟩ := add_cos_values
  have v0 : -(π / 8) + Real.cos (4 * -(π / 8)) < 0 := by
    rw [show 4 * -(π / 8) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    linarith
  obtain ⟨c0, h0, e0⟩ := intermediate_value_Ioo (by linarith) hc.continuousOn ⟨v0, v1⟩
  obtain ⟨c1, h1, e1⟩ := intermediate_value_Ioo' (by linarith) hc.continuousOn ⟨v3, v2⟩
  obtain ⟨c2, h2, e2⟩ := intermediate_value_Ioo (by linarith) hc.continuousOn ⟨v3, v4⟩
  exact ⟨![c0, c1, c2], fun i => by fin_cases i <;> assumption, h0, h1, h2⟩

/-- The three zeros of `u + cos 4 u`, in their order. -/
def crossing : Fin 3 → ℝ := exists_zeros.choose

/-- They are zeros. -/
theorem crossing_add_cos (i : Fin 3) : crossing i + Real.cos (4 * crossing i) = 0 :=
  exists_zeros.choose_spec.1 i

/-- The place of the first zero. -/
theorem crossing_zero_mem : crossing 0 ∈ Ioo (-(π / 8)) (-(1 / 4)) := exists_zeros.choose_spec.2.1

/-- The place of the second zero. -/
theorem crossing_one_mem : crossing 1 ∈ Ioo (1 / 2) (π / 4) := exists_zeros.choose_spec.2.2.1

/-- The place of the third zero. -/
theorem crossing_two_mem : crossing 2 ∈ Ioo (π / 4) (19 / 20) := exists_zeros.choose_spec.2.2.2

/-- The function is negative before the first zero and between the last two. -/
theorem add_cos_neg {u : ℝ} (h : u < crossing 0 ∨ u ∈ Ioo (crossing 1) (crossing 2)) :
    u + Real.cos (4 * u) < 0 := by
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  have h0 := crossing_zero_mem
  have h1 := crossing_one_mem
  have h2 := crossing_two_mem
  rcases h with h | h
  · rcases lt_or_ge u (-(π / 8)) with h' | h'
    · rcases lt_or_ge u (-1) with h5 | h5
      · linarith [Real.cos_le_one (4 * u)]
      · have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(4 * u)) (by linarith) (by linarith)
        rw [Real.cos_neg] at this
        linarith
    · exact (strictMonoOn_add_cos ⟨h', by linarith [h0.2]⟩ ⟨h0.1.le, by linarith [h0.2]⟩ h).trans_eq
        (crossing_add_cos 0)
  · have := strictConvexOn_add_cos.lt_on_openSegment (x := crossing 1) (y := crossing 2) (z := u)
      ⟨by linarith [h1.1], by linarith [h1.2]⟩ ⟨by linarith [h2.1], by linarith [h2.2]⟩
      (h.1.trans h.2).ne (by rwa [openSegment_eq_Ioo (h.1.trans h.2)])
    simpa only [crossing_add_cos, max_self] using this

/-- The function is positive between the first two zeros and after the last one. -/
theorem add_cos_pos {u : ℝ} (h : u ∈ Ioo (crossing 0) (crossing 1) ∨ crossing 2 < u) :
    0 < u + Real.cos (4 * u) := by
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  have h0 := crossing_zero_mem
  have h1 := crossing_one_mem
  have h2 := crossing_two_mem
  have hm1 : crossing 1 ∈ Icc (π / 8) (3 * π / 8) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hm2 : crossing 2 ∈ Icc (π / 8) (3 * π / 8) := ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h12 : crossing 1 < crossing 2 := h1.2.trans h2.1
  rcases h with h | h
  · rcases le_or_gt u 0 with h' | h'
    · exact (crossing_add_cos 0).symm.trans_lt (strictMonoOn_add_cos ⟨h0.1.le, by linarith [h0.2]⟩
        ⟨by linarith [h0.1, h.1], h'⟩ h.1)
    · rcases le_or_gt u (π / 8) with h5 | h5
      · linarith [Real.cos_nonneg_of_mem_Icc (x := 4 * u) ⟨by linarith, by linarith⟩]
      · by_contra hu
        have := strictConvexOn_add_cos.lt_on_openSegment (x := u) (y := crossing 2)
          (z := crossing 1) ⟨h5.le, by linarith [h.2, hm1.2]⟩ hm2 (h.2.trans h12).ne
          (by rw [openSegment_eq_Ioo (h.2.trans h12)]; exact ⟨h.2, h12⟩)
        rw [crossing_add_cos, crossing_add_cos, max_eq_right (not_lt.1 hu)] at this
        exact lt_irrefl _ this
  · rcases le_or_gt u 1 with h' | h'
    · by_contra hu
      have := strictConvexOn_add_cos.lt_on_openSegment (x := crossing 1) (y := u)
        (z := crossing 2) hm1 ⟨by linarith [hm2.1], by linarith⟩ (h12.trans h).ne
        (by rw [openSegment_eq_Ioo (h12.trans h)]; exact ⟨h12, h⟩)
      rw [crossing_add_cos, crossing_add_cos, max_eq_left (not_lt.1 hu)] at this
      exact lt_irrefl _ this
    · linarith [Real.neg_one_le_cos (4 * u)]

/-- There are no other zeros. -/
theorem add_cos_eq_zero_iff {u : ℝ} : u + Real.cos (4 * u) = 0 ↔ ∃ i, u = crossing i := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => hi ▸ crossing_add_cos i⟩
  by_contra hne
  rw [not_exists] at hne
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · exact (add_cos_neg (.inl h0)).ne h
  rcases lt_or_gt_of_ne (hne 1) with h1 | h1
  · exact (add_cos_pos (.inl ⟨h0, h1⟩)).ne' h
  rcases lt_or_gt_of_ne (hne 2) with h2 | h2
  · exact (add_cos_neg (.inr ⟨h1, h2⟩)).ne h
  · exact (add_cos_pos (.inr h2)).ne' h

/-- The zeros are simple. -/
theorem one_sub_sin_ne_zero (i : Fin 3) : 1 - 4 * Real.sin (4 * crossing i) ≠ 0 := by
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  have h0 := crossing_zero_mem
  have h1 := crossing_one_mem
  have h2 := crossing_two_mem
  match i with
  | 0 =>
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := 4 * crossing 0) (by linarith [h0.2])
      (by linarith [h0.1])
    linarith
  | 1 =>
    intro h
    have hs := Real.sin_sq_add_cos_sq (4 * crossing 1)
    rw [show Real.cos (4 * crossing 1) = -crossing 1 by linarith [crossing_add_cos 1],
      show Real.sin (4 * crossing 1) = 1 / 4 by linarith] at hs
    nlinarith [h1.1, h1.2]
  | 2 =>
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := 4 * crossing 2 - 2 * π)
      (by linarith [h2.2]) (by linarith [h2.1])
    rw [Real.sin_sub_two_pi] at this
    linarith

/-! ### The circles -/

/-- The point of the torus with the angles `π + u` and `π + v`. -/
def pt (u v : ℝ) : AngleTorus := AngleTorus.proj ⟨π + u, π + v⟩

/-- The line `v = 4 u` in the coordinates of `pt`: the point with the angles `π + u` and
`π + 4 u` for each `u` (`steep_exp`). -/
def steep : Fin (1 + 1 - 1) → Circle → AngleTorus := fun _ a =>
  AngleTorus.mk a (Circle.exp π * a ^ 4)

/-- Every point has coordinates. -/
theorem exists_pt (q : AngleTorus) : ∃ u ∈ Ioc (-π) π, ∃ v : ℝ, pt u v = q := by
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Ioc (-π) π, Circle.exp (π + u) = q.1 := by
    refine ⟨Complex.arg ((Circle.exp π)⁻¹ * q.1 : Circle), Complex.arg_mem_Ioc _, ?_⟩
    rw [Circle.exp_add, Circle.exp_arg, mul_inv_cancel_left]
  refine ⟨u, hu, Complex.arg ((Circle.exp π)⁻¹ * q.2 : Circle), Prod.ext hu' ?_⟩
  show Circle.exp (π + _) = q.2
  rw [Circle.exp_add, Circle.exp_arg, mul_inv_cancel_left]

/-- Equal angles about `π`. -/
theorem exp_pi_add_eq_iff {a b : ℝ} :
    Circle.exp (π + a) = Circle.exp (π + b) ↔ ∃ n : ℤ, a = b + n * (2 * π) := by
  rw [Circle.exp_eq_exp]
  exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The line is parametrised by the first angle. -/
theorem steep_exp (k : Fin (1 + 1 - 1)) (u : ℝ) : steep k (Circle.exp (π + u)) = pt u (4 * u) := by
  refine Prod.ext rfl ?_
  show Circle.exp π * Circle.exp (π + u) ^ 4 = Circle.exp (π + 4 * u)
  rw [← Circle.exp_nsmul, ← Circle.exp_add, exp_pi_add_eq_iff]
  exact ⟨2, by simp; ring⟩

/-- The points of the line. -/
theorem pt_mem_steep {k : Fin (1 + 1 - 1)} {u v : ℝ} :
    pt u v ∈ range (steep k) ↔ ∃ n : ℤ, v = 4 * u + n * (2 * π) := by
  rw [← exp_pi_add_eq_iff]
  refine ⟨?_, fun h => ⟨Circle.exp (π + u), (steep_exp k u).trans (Prod.ext rfl h.symm)⟩⟩
  rintro ⟨a, ha⟩
  obtain rfl : a = Circle.exp (π + u) := congrArg Prod.fst ha
  exact (congrArg Prod.snd ((steep_exp k u).symm.trans ha)).symm

/-- The points of the longitude. -/
theorem pt_mem_upper {k : Fin (1 + 1 - 1)} {u v : ℝ} :
    pt u v ∈ range (upperCircle k) ↔ ∃ n : ℤ, u = n * (2 * π) := by
  have h := exp_pi_add_eq_iff (a := u) (b := 0)
  simp only [zero_add, add_zero] at h
  rw [← h]
  refine ⟨?_, fun h => ⟨Circle.exp (π + v), Prod.ext h.symm rfl⟩⟩
  rintro ⟨a, ha⟩
  exact (congrArg Prod.fst ha).symm

/-- The points of the finger. -/
theorem pt_mem_finger {k : Fin (1 + 1 - 1)} {u v : ℝ} :
    pt u v ∈ range (finger k) ↔ ∃ n : ℤ, u = -Real.cos v + n * (2 * π) := by
  have h : finger k (Circle.exp (π + v)) = pt (-Real.cos v) v := by
    refine Prod.ext ?_ rfl
    show Circle.exp (fingerHeight 1 _) = Circle.exp (π + -Real.cos v)
    rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm π v,
      Real.cos_add_pi]
  rw [← exp_pi_add_eq_iff]
  refine ⟨?_, fun h' => ⟨Circle.exp (π + v), h.trans (Prod.ext h'.symm rfl)⟩⟩
  rintro ⟨a, ha⟩
  obtain rfl : a = Circle.exp (π + v) := congrArg Prod.snd ha
  exact (congrArg Prod.fst (h.symm.trans ha)).symm

/-- **The line and the finger** cross at the three zeros. -/
theorem mem_steep_inter_finger {k l : Fin (1 + 1 - 1)} {q : AngleTorus} :
    q ∈ range (steep k) ∩ range (finger l) ↔ ∃ i, q = pt (crossing i) (4 * crossing i) := by
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    obtain ⟨u, hu, v, hv⟩ := exists_pt (steep k a)
    obtain rfl : a = Circle.exp (π + u) := (congrArg Prod.fst hv).symm
    rw [steep_exp] at h ⊢
    obtain ⟨n, hn⟩ := pt_mem_finger.1 h
    have hn0 : n = 0 := by
      have h1 : |(n : ℝ) * (2 * π)| < 1 * (2 * π) := by
        rw [show (n : ℝ) * (2 * π) = u + Real.cos (4 * u) by linarith, abs_lt]
        constructor <;> linarith [hu.1, hu.2, Real.neg_one_le_cos (4 * u), Real.cos_le_one (4 * u),
          Real.pi_gt_three]
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
      have h2 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    subst hn0
    obtain ⟨i, rfl⟩ := add_cos_eq_zero_iff.1 (show u + Real.cos (4 * u) = 0 by
      rw [Int.cast_zero, zero_mul] at hn
      linarith)
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨pt_mem_steep.2 ⟨0, by simp⟩, pt_mem_finger.2 ⟨0, by
      linarith [crossing_add_cos i, (by simp : ((0 : ℤ) : ℝ) * (2 * π) = 0)]⟩⟩

/-- The line and the longitude cross once. -/
theorem mem_steep_inter_upper {k l : Fin (1 + 1 - 1)} {q : AngleTorus} :
    q ∈ range (steep k) ∩ range (upperCircle l) ↔ q = pt 0 0 := by
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    obtain rfl : a = Circle.exp (π + 0) := by
      rw [add_zero]
      exact (congrArg Prod.fst hb).symm
    rw [steep_exp, mul_zero]
  · rintro rfl
    exact ⟨pt_mem_steep.2 ⟨0, by simp⟩, pt_mem_upper.2 ⟨0, by simp⟩⟩

/-- The line in the plane. -/
theorem steep_eq_proj (k : Fin (1 + 1 - 1)) (t : ℝ) : steep k (Circle.exp t) =
    AngleTorus.proj (((0 + 1 * t : ℝ) : ℂ) + ((π + 4 * t : ℝ) : ℂ) * Complex.I) := by
  rw [AngleTorus.proj_ofReal_add, zero_add, one_mul, Circle.exp_add, show 4 * t = 4 • t by simp,
    Circle.exp_nsmul]
  rfl

/-- The velocity of the line. -/
theorem velocity_steep (k : Fin (1 + 1 - 1)) (s : Circle) :
    velocity (steep k) s = 1 + 4 * Complex.I := by
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := steep k) (s := s) (fun θ => by
      have e := steep_eq_proj k ((s : ℂ).arg + θ)
      rw [Circle.exp_add, Circle.exp_arg] at e
      exact e.trans (congrArg _ (show _ = (((s : ℂ).arg + 1 * θ : ℝ) : ℂ) +
        ((π + 4 * (s : ℂ).arg + 4 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring)))
    (AngleTorus.hasDerivAt_affine _ _ 1 4 0)
  unfold velocity
  simpa using h

/-- The line is a smoothly embedded circle. -/
theorem isSmoothEmbedding_steep (k : Fin (1 + 1 - 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (steep k) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun _ _ h => congrArg Prod.fst h)
    (AngleTorus.contMDiff_of_eq_proj (steep_eq_proj k) (AngleTorus.contDiff_affine 0 π 1 4))
    fun s => ?_
  show velocity (steep k) s ≠ 0
  rw [velocity_steep]
  exact fun h => by simpa using congrArg Complex.re h

/-- The line and the longitude cross transversally. -/
theorem transverse_steep_upper {i j : Fin (1 + 1 - 1)} {s t : Circle} :
    ((starRingEnd ℂ) (velocity (steep i) s) * velocity (upperCircle j) t).im ≠ 0 := by
  rw [velocity_steep, show velocity (upperCircle j) t = Complex.I from
    AngleTorus.deriv_chartAt_snd _ t]
  simp

/-- The line and the finger cross transversally. -/
theorem transverse_steep_finger {i j : Fin (1 + 1 - 1)} {s t : Circle}
    (h : steep i s = finger j t) :
    ((starRingEnd ℂ) (velocity (steep i) s) * velocity (finger j) t).im ≠ 0 := by
  obtain ⟨k, hk⟩ := mem_steep_inter_finger.1 ⟨mem_range_self s, t, h.symm⟩
  obtain rfl : t = Circle.exp (π + 4 * crossing k) := congrArg Prod.snd (h.symm.trans hk)
  rw [velocity_steep, velocity_finger, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm π,
    Real.sin_add_pi]
  convert one_sub_sin_ne_zero k using 1
  generalize Real.sin (4 * crossing k) = r
  simp
  ring

/-! ### The corners -/

/-- The crossing of the line and the longitude, as a point of the first symmetric product. -/
def startCorner : SymmetricProductSpace AngleTorus 1 := single (pt 0 0)

/-- The crossing of the longitude and the finger below it. -/
def topCorner : SymmetricProductSpace AngleTorus 1 := single (pt 0 (-(π / 2)))

/-- The crossings of the line and the finger. -/
def corner (i : Fin 3) : SymmetricProductSpace AngleTorus 1 :=
  single (pt (crossing i) (4 * crossing i))

/-- The line and the longitude have one generator. -/
theorem mem_torus_steep_upper {p : SymmetricProductSpace AngleTorus 1} :
    p ∈ torus (range ∘ steep) ∩ torus (range ∘ upperCircle) ↔ p = startCorner := by
  rw [mem_inter_iff, mem_torus_iff, mem_torus_iff]
  exact mem_steep_inter_upper.trans ⟨fun h => by rw [← single_coord p, h, startCorner], fun h => by
    rw [h, startCorner, coord_single]⟩

/-- The line and the finger have three generators. -/
theorem mem_torus_steep_finger {p : SymmetricProductSpace AngleTorus 1} :
    p ∈ torus (range ∘ steep) ∩ torus (range ∘ finger) ↔ ∃ i, p = corner i := by
  rw [mem_inter_iff, mem_torus_iff, mem_torus_iff]
  exact mem_steep_inter_finger.trans (exists_congr fun i => ⟨fun h => by
    rw [← single_coord p, h, corner], fun h => by rw [h, corner, coord_single]⟩)

end FloerTheory.PassingTriangle

end
