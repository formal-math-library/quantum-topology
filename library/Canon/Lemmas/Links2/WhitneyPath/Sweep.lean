import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# The choice of the arcs that sweep out a Whitney disk

A map of the square to the disk that collapses the lower edge to `-i` and the upper edge to `i` and
sends the left and the right edge to the left and the right half of the circle turns a Whitney disk
into a path of arcs.  Up to homotopy the path does not depend on the map.

## Main result

* `Published2.WhitneyPath.homotopic_toPath`: the path of arcs of a Whitney disk read through any
  such map is homotopic to the one read through the horizontal chords.
-/

open Metric HeegaardFloer HeegaardFloer.WhitneyPath

open scoped unitInterval

namespace Published2.WhitneyPath

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}

/-- Half of the length of the chord of the disk at the height `h`. -/
private noncomputable def chord (h : ℝ) : ℝ :=
  √(1 - h ^ 2)

private theorem chord_nonneg (h : ℝ) : 0 ≤ chord h :=
  Real.sqrt_nonneg _

private theorem abs_im_le (z : closedBall (0 : ℂ) 1) : |(z : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 z.2)

private theorem abs_re_le (z : closedBall (0 : ℂ) 1) : |(z : ℂ).re| ≤ chord (z : ℂ).im := by
  have h := mem_closedBall_zero_iff.1 z.2
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at h
  exact Real.abs_le_sqrt (by nlinarith)

private theorem mul_chord_le {r a b : ℝ} (hr : r ∈ I) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (1 - r) * chord a ≤ chord ((1 - r) * a + r * b) := by
  rw [abs_le] at ha hb
  refine Real.le_sqrt_of_sq_le ?_
  rw [chord, mul_pow, Real.sq_sqrt (by nlinarith)]
  nlinarith [mul_nonneg (mul_nonneg hr.1 (sub_nonneg.2 hr.2)) (show 0 ≤ 1 - a * b by nlinarith),
    mul_nonneg (sq_nonneg r) (show 0 ≤ 1 - b ^ 2 by nlinarith)]

/-- The height at the time `r` of the deformation of the map `q` of the square to the standard
one. -/
private noncomputable def height (q : C(I × I, closedBall (0 : ℂ) 1)) (p : I × I × I) : ℝ :=
  (1 - (p.1 : ℝ)) * (q p.2 : ℂ).im + p.1 * Real.sin (Real.pi * ((p.2.1 : ℝ) - 1 / 2))

private theorem abs_height_le (q : C(I × I, closedBall (0 : ℂ) 1)) (p : I × I × I) :
    |height q p| ≤ 1 := by
  have h1 := abs_le.1 (abs_im_le (q p.2))
  have h2 := abs_le.1 (Real.abs_sin_le_one (Real.pi * ((p.2.1 : ℝ) - 1 / 2)))
  rw [height, abs_le]
  constructor <;> nlinarith [p.1.2.1, p.1.2.2]

/-- The deformation of the map `q` of the square to the standard one. -/
private noncomputable def blend (q : C(I × I, closedBall (0 : ℂ) 1)) :
    C(I × I × I, closedBall (0 : ℂ) 1) where
  toFun p := ⟨⟨(1 - (p.1 : ℝ)) * (q p.2 : ℂ).re + (2 * (p.2.2 : ℝ) - 1) *
    (chord (height q p) - (1 - (p.1 : ℝ)) * chord (q p.2 : ℂ).im), height q p⟩, by
      have h1 := mul_chord_le p.1.2 (abs_im_le (q p.2)) (Real.abs_sin_le_one
        (Real.pi * ((p.2.1 : ℝ) - 1 / 2)))
      have h2 := abs_le.1 (abs_re_le (q p.2))
      have h3 := (sq_le_one_iff_abs_le_one _).2 (abs_height_le q p)
      have h4 := Real.sq_sqrt (sub_nonneg.2 h3)
      have h5 := p.1.2
      have h6 := p.2.2.2
      rw [← height] at h1
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply, ← sq, ← sq, ← le_sub_iff_add_le, ← h4]
      refine sq_le_sq' ?_ ?_ <;> rw [← chord] <;> nlinarith [mul_nonneg h6.1 (sub_nonneg.2 h1),
        mul_nonneg (sub_nonneg.2 h6.2) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h5.2)
          (neg_le_iff_add_nonneg.1 h2.1), mul_nonneg (sub_nonneg.2 h5.2) (sub_nonneg.2 h2.2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun p : I × I × I => Complex.equivRealProdCLM.symm
        ((1 - (p.1 : ℝ)) * (q p.2 : ℂ).re + (2 * (p.2.2 : ℝ) - 1) *
          (chord (height q p) - (1 - (p.1 : ℝ)) * chord (q p.2 : ℂ).im), height q p) := by
      unfold chord height
      fun_prop
    exact h.congr fun p => by apply Complex.ext <;> simp

private theorem norm_eq_one_of_abs_re {z : ℂ} (h : |z.im| ≤ 1) (h' : |z.re| = chord z.im) :
    ‖z‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply, ← sq, ← sq, ← sq_abs, h', chord,
    Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 h)), sub_add_cancel]

private theorem abs_re_eq {z : ℂ} (h : ‖z‖ = 1) : |z.re| = chord z.im := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply] at h
  rw [chord, ← Real.sqrt_sq_eq_abs]
  congr 1
  linarith

/-- **The path of arcs of a Whitney disk does not depend on the way in which the disk is swept
out.** If the map `q` of the square to the disk collapses the lower and the upper edge to `-i` and
`i` and sends the left and the right edge to the left and the right half of the circle, then the
path of arcs of the disk `u` read through `q` is homotopic to the standard one. -/
theorem homotopic_toPath {hx : x ∈ Tα ∩ Tβ} {hy : y ∈ Tα ∩ Tβ}
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    {q : C(I × I, closedBall (0 : ℂ) 1)} (h0 : ∀ s, (q (0, s) : ℂ) = -Complex.I)
    (h1 : ∀ s, (q (1, s) : ℂ) = Complex.I)
    (hl : ∀ t, ‖(q (t, 0) : ℂ)‖ = 1 ∧ (q (t, 0) : ℂ).re ≤ 0)
    (hr : ∀ t, ‖(q (t, 1) : ℂ)‖ = 1 ∧ 0 ≤ (q (t, 1) : ℂ).re)
    {γ : Path (constArc x hx) (constArc y hy)} (hγ : ∀ t s, (γ t).1 s = u.1 (q (t, s))) :
    γ.Homotopic (toPath u) := by
  let G : C((I × I) × I, X) := ⟨fun p => u.1 (blend q (p.1.1, p.1.2, p.2)), by fun_prop⟩
  refine ⟨{ toFun := fun p => ⟨G.curry p, ?_, ?_⟩
            continuous_toFun := Continuous.subtype_mk G.curry.continuous _
            map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun s => ?_)
            map_one_left := fun t => Subtype.ext (ContinuousMap.ext fun s => ?_)
            prop' := ?_ }⟩
  · have h := abs_re_eq (hl p.2).1
    rw [abs_of_nonpos (hl p.2).2] at h
    have e : (blend q (p.1, p.2, 0) : ℂ).re = -chord (height q (p.1, p.2, 0)) := by
      change (1 - (p.1 : ℝ)) * (q (p.2, 0) : ℂ).re + (2 * ((0 : I) : ℝ) - 1) *
        (chord (height q (p.1, p.2, 0)) - (1 - (p.1 : ℝ)) * chord (q (p.2, 0) : ℂ).im) = _
      rw [← h, Set.Icc.coe_zero]
      ring
    refine u.2.2.2.2 _ (norm_eq_one_of_abs_re (abs_height_le q _) ?_) ?_
    · rw [e, abs_neg, abs_of_nonneg (chord_nonneg _)]
      rfl
    · rw [e]
      exact neg_nonpos.2 (chord_nonneg _)
  · have h := abs_re_eq (hr p.2).1
    rw [abs_of_nonneg (hr p.2).2] at h
    have e : (blend q (p.1, p.2, 1) : ℂ).re = chord (height q (p.1, p.2, 1)) := by
      change (1 - (p.1 : ℝ)) * (q (p.2, 1) : ℂ).re + (2 * ((1 : I) : ℝ) - 1) *
        (chord (height q (p.1, p.2, 1)) - (1 - (p.1 : ℝ)) * chord (q (p.2, 1) : ℂ).im) = _
      rw [← h, Set.Icc.coe_one]
      ring
    refine u.2.2.2.1 _ (norm_eq_one_of_abs_re (abs_height_le q _) ?_) ?_
    · rw [e, abs_of_nonneg (chord_nonneg _)]
      rfl
    · rw [e]
      exact chord_nonneg _
  · refine Eq.trans (congrArg u.1 (Subtype.ext ?_)) (hγ t s).symm
    apply Complex.ext <;> simp [blend, height]
  · refine congrArg u.1 (Subtype.ext ?_)
    rw [coe_strip]
    apply Complex.ext
    · have h : chord (Real.sin (Real.pi * ((t : ℝ) - 1 / 2))) =
          Real.cos (Real.pi * ((t : ℝ) - 1 / 2)) := by
        rw [chord, ← Real.cos_sq', Real.sqrt_sq (cos_angle_nonneg t)]
      rw [← h]
      simp [blend, height]
    · simp [blend, height]
  · rintro r t (rfl | rfl)
    · refine Subtype.ext (ContinuousMap.ext fun s => Eq.trans (congrArg u.1 (Subtype.ext ?_))
        (hγ 0 s).symm)
      have e : Real.pi * (((0 : I) : ℝ) - 1 / 2) = -(Real.pi / 2) := by
        rw [Set.Icc.coe_zero]
        ring
      have h : height q (r, 0, s) = -1 := by
        rw [height, e, h0]
        simp
        ring
      apply Complex.ext
      · simp [blend, h, h0, chord]
      · simp [blend, h, h0]
    · refine Subtype.ext (ContinuousMap.ext fun s => Eq.trans (congrArg u.1 (Subtype.ext ?_))
        (hγ 1 s).symm)
      have e : Real.pi * (((1 : I) : ℝ) - 1 / 2) = Real.pi / 2 := by
        rw [Set.Icc.coe_one]
        ring
      have h : height q (r, 1, s) = 1 := by
        rw [height, e, h1]
        simp
      apply Complex.ext
      · simp [blend, h, h1, chord]
      · simp [blend, h, h1]

end Published2.WhitneyPath
