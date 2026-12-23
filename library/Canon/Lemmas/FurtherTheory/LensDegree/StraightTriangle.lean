/-
Straight triangles on the torus of two angles, with their index and multiplicities.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle

/-!
# Straight triangles on the torus

A triangle of the plane with the corners `p`, `p + w`, `p + v` in clockwise order, whose sides
project to three subsets of the torus of two angles, gives a class of Whitney triangles.  Its index
is zero and its multiplicity at a point off the three subsets is the number of the points of the
open triangle over it.

## Main definitions

* `FloerAnalysis.IsStraightTriangle A B C x y z p v w`: the triangle has its sides over `A`, `B`,
  `C` and its corners over `x`, `y`, `z`.
* `FloerAnalysis.IsStraightTriangle.triangleClass`: its class.

## Main results

* `FloerAnalysis.IsStraightTriangle.isTriangleIndex_zero`: its index.
* `FloerAnalysis.IsStraightTriangle.isTriangleMultiplicity_card`: its multiplicities.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Complex Metric Set Filter
open HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

namespace FloerAnalysis

namespace StraightTriangle

open TorusTriangle TriangleModel PlaneTriangle ScaledTriangle

/-- The point with the coordinates `a.re`, `a.im` in the frame `v`, `w` at `p`. -/
def framePoint (p v w a : ℂ) : ℂ := p + a.re * v + a.im * w

/-- The point depends continuously on the coordinates. -/
theorem continuous_framePoint (p v w : ℂ) : Continuous (framePoint p v w) := by
  unfold framePoint
  fun_prop

/-- The plane triangle in the frame, projected to the first power of the torus. -/
def disk (p v w : ℂ) : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus) :=
  ⟨fun z _ => proj (framePoint p v w (triangleMap z)), continuous_pi fun _ =>
    continuous_proj.comp ((continuous_framePoint p v w).comp triangleDisk.continuous)⟩

/-- The extension of the disk. -/
theorem diskExtension_disk (p v w : ℂ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (disk p v w) z =
      fun _ => proj (framePoint p v w (diskExtension triangleDisk z)) := by
  unfold diskExtension
  rw [dif_pos hz, dif_pos hz]
  rfl

/-- The direction of a line that projects into a subset of the torus is tangent to it. -/
theorem isTangentVector_line {A : Set AngleTorus} {q v : ℂ}
    (h : ∀ t : ℝ, proj (q + t * v) ∈ A) (s : ℝ) : IsTangentVector A (proj (q + s * v)) v := by
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chart_proj (proj (q + s * v)) (q + s * v)
    (mem_chart_source ℂ (proj (q + s * v)))
  have hcont : Continuous fun t : ℝ => q + ((s + t : ℝ) : ℂ) * v := by fun_prop
  refine ⟨fun t => proj (q + ((s + t : ℝ) : ℂ) * v), by simp, fun t => h _,
    (continuous_proj.comp hcont).continuousAt, ?_⟩
  have hd : HasDerivAt (fun t : ℝ => q + ((s + t : ℝ) : ℂ) * v + c) v 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).const_add s).ofReal_comp.mul_const v).const_add
      q).add_const c
  exact hd.congr_of_eventuallyEq ((hcont.tendsto' 0 (q + s * v) (by simp)).eventually hc)

/-- An arc that lies over a line has the constant boundary angle of the line. -/
theorem isBoundaryAngle_line {A : Set AngleTorus} {q v : ℂ} {t₀ t₁ : ℝ} (hv : v ≠ 0)
    (hA : ∀ t : ℝ, proj (q + t * v) ∈ A) {W : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    (hW : ∀ t ∈ Icc t₀ t₁, ∃ s : ℝ, W (circlePt t) 0 = proj (q + s * v)) :
    IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (single A) W
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) t₀ t₁ fun _ => 2 * v.arg := by
  refine ⟨continuousOn_const, fun t => W (circlePt t), fun _ _ => v, fun _ => v,
    fun t ht => ⟨?_, fun k => ?_, ?_, hv, ?_⟩⟩
  · have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  · obtain rfl := Subsingleton.elim 0 k
    obtain ⟨s, hs⟩ := hW t ht
    show W (circlePt t) 0 ∈ A ∧ IsTangentVector A (W (circlePt t) 0) v
    rw [hs]
    exact ⟨hA s, isTangentVector_line hA s⟩
  · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
      (Complex.exp (t * I)) (W (circlePt t)) fun _ => v).trans (by simp [scalar])).symm
  · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf

/-- The quotient of the vectors of a positive frame has a positive imaginary part. -/
theorem im_div_pos {v w : ℂ} (h : 0 < ((starRingEnd ℂ) v * w).im) : 0 < (w / v).im := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp at h
  have e : w / v = ((Complex.normSq v)⁻¹ : ℝ) * ((starRingEnd ℂ) v * w) := by
    rw [div_eq_mul_inv, Complex.inv_def]
    ring
  rw [e, Complex.im_ofReal_mul]
  exact mul_pos (inv_pos.2 (Complex.normSq_pos.2 hv)) h

/-- The exterior angle of a triangle is the sum of the two opposite interior angles. -/
theorem lineAngle_sub {v w : ℂ} (h : 0 < ((starRingEnd ℂ) v * w).im) :
    lineAngle v (w - v) = lineAngle v w + lineAngle w (w - v) := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp at h
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
  have h1 := im_div_pos h
  have h2 : 0 < ((w - v) / v).im := im_div_pos (by simpa [mul_sub, mul_comm] using h)
  have h3 : 0 < ((w - v) / w).im := im_div_pos (by
    have e : ((starRingEnd ℂ) w * (w - v)).im = ((starRingEnd ℂ) v * w).im := by
      simp
      ring
    rwa [e])
  have hI : ∀ {z : ℂ}, 0 < z.im → 0 < z.arg ∧ z.arg < π := fun {z} hz =>
    ⟨(Complex.arg_nonneg_iff.2 hz.le).lt_of_ne' fun h0 => hz.ne' (Complex.arg_eq_zero_iff.1 h0).2,
      (Complex.arg_le_pi z).lt_of_ne fun h0 => hz.ne' (Complex.arg_eq_pi_iff.1 h0).2⟩
  rw [lineAngle, lineAngle, lineAngle, if_pos h1, if_pos h2, if_pos h3]
  have ne : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun {z} hz h0 => by simp [h0] at hz
  have key := Complex.arg_mul_coe_angle (ne h1) (ne h3)
  rw [show w / v * ((w - v) / w) = (w - v) / v by field_simp, ← Real.Angle.coe_add] at key
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 key
  obtain ⟨a1, a2⟩ := hI h1
  obtain ⟨b1, b2⟩ := hI h2
  obtain ⟨c1, c2⟩ := hI h3
  have hπ := Real.pi_pos
  have k1 : (k : ℝ) < 1 := by nlinarith
  have k2 : -1 < (k : ℝ) := by nlinarith
  have k0 : k = 0 := by
    have i1 : k < 1 := by exact_mod_cast k1
    have i2 : -1 < k := by exact_mod_cast k2
    omega
  rw [k0, Int.cast_zero, mul_zero] at hk
  linarith

/-- The three arcs of the circle go to the lines through the sides. -/
theorem disk_mem_lines (p v w : ℂ) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    (0 ≤ (z : ℂ).re → ∃ s : ℝ, disk p v w z 0 = proj (p + s * v)) ∧
    ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → ∃ s : ℝ, disk p v w z 0 = proj (p + v + s * (w - v))) ∧
    ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → ∃ s : ℝ, disk p v w z 0 = proj (p + s * w)) := by
  obtain ⟨ha, hc, hb⟩ := triangleDisk_mem z hz
  refine ⟨fun h => ⟨(triangleMap z).re, congrArg proj ?_⟩,
    fun h hi => ⟨(triangleMap z).im, congrArg proj ?_⟩,
    fun h hi => ⟨(triangleMap z).im, congrArg proj ?_⟩⟩
  · have e : (triangleMap z).im = 0 := ha h
    simp [framePoint, e]
  · have e : (triangleMap z).re + (triangleMap z).im = 1 := hc h hi
    rw [framePoint, eq_sub_of_add_eq e]
    push_cast
    ring
  · have e : (triangleMap z).re = 0 := hb h hi
    simp [framePoint, e]

/-- The determinant of the derivative of the disk at an inner point of the triangle. -/
theorem det_frameLinear (v w : ℂ) :
    (imCLM.smulRight v - reCLM.smulRight w : ℂ →L[ℝ] ℂ).det = ((starRingEnd ℂ) v * w).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  ring

end StraightTriangle

open StraightTriangle TorusTriangle TriangleModel PlaneTriangle ScaledTriangle

/-- The triangle with the corners `p`, `p + w`, `p + v` is one between the subsets `A`, `B`, `C` of
the torus and their common points `x`, `y`, `z`: the lines through its sides project into `A`, `B`,
`C` and its corners to `x`, `y`, `z`, and `v`, `w` is a positive frame of the plane. -/
structure IsStraightTriangle (A B C : Set AngleTorus) (x y z : AngleTorus) (p v w : ℂ) :
    Prop where
  first : ∀ t : ℝ, proj (p + t * v) ∈ A
  second : ∀ t : ℝ, proj (p + t * w) ∈ B
  third : ∀ t : ℝ, proj (p + v + t * (w - v)) ∈ C
  proj_left : proj p = x
  proj_top : proj (p + w) = y
  proj_right : proj (p + v) = z
  pos : 0 < ((starRingEnd ℂ) v * w).im

namespace IsStraightTriangle

variable {A B C : Set AngleTorus} {x y z : AngleTorus} {p v w : ℂ}

/-- The vectors of the frame are not zero, nor is their difference. -/
theorem ne_zero (h : IsStraightTriangle A B C x y z p v w) : v ≠ 0 ∧ w ≠ 0 ∧ w - v ≠ 0 := by
  have hp := h.pos
  refine ⟨?_, ?_, fun e => ?_⟩
  · rintro rfl
    simp at hp
  · rintro rfl
    simp at hp
  · rw [sub_eq_zero.1 e] at hp
    simp [mul_comm] at hp

/-- The projected triangle is a Whitney triangle. -/
theorem isWhitneyTriangle (h : IsStraightTriangle A B C x y z p v w) :
    IsWhitneyTriangle (torus (single A)) (torus (single B)) (torus (single C))
      (SymmetricProductSpace.mk fun _ => x) (SymmetricProductSpace.mk fun _ => y)
      (SymmetricProductSpace.mk fun _ => z)
      ((torusSym.toHomeomorph : C(Fin 1 → AngleTorus,
          SymmetricProductSpace AngleTorus 1)).comp (disk p v w)) := by
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  obtain ⟨ha, hb, hc, rfl, rfl, rfl, -⟩ := h
  refine ⟨fun z hz => congrArg SymmetricProductSpace.mk (funext fun _ => ?_),
    fun z hz => congrArg SymmetricProductSpace.mk (funext fun _ => ?_),
    fun z hz => congrArg SymmetricProductSpace.mk (funext fun _ => ?_),
    fun z hz hr => (mk_mem_torus_single_iff _).2 ?_,
    fun z hz hr hi => (mk_mem_torus_single_iff _).2 ?_,
    fun z hz hr hi => (mk_mem_torus_single_iff _).2 ?_⟩
  · show proj (framePoint p v w (triangleMap z)) = proj p
    rw [hz, h0]
    simp [framePoint]
  · show proj (framePoint p v w (triangleMap z)) = proj (p + w)
    rw [hz, hI]
    simp [framePoint]
  · show proj (framePoint p v w (triangleMap z)) = proj (p + v)
    rw [hz, h1]
    simp [framePoint]
  · obtain ⟨s, hs⟩ := (disk_mem_lines p v w z hz).1 hr
    exact hs ▸ ha s
  · obtain ⟨s, hs⟩ := (disk_mem_lines p v w z hz).2.2 hr hi
    exact hs ▸ hb s
  · obtain ⟨s, hs⟩ := (disk_mem_lines p v w z hz).2.1 hr hi
    exact hs ▸ hc s

/-- The class of the projected triangle. -/
def triangleClass (h : IsStraightTriangle A B C x y z p v w) :
    TriangleClass (torus (single A)) (torus (single B)) (torus (single C))
      (SymmetricProductSpace.mk fun _ => x) (SymmetricProductSpace.mk fun _ => y)
      (SymmetricProductSpace.mk fun _ => z) :=
  Quot.mk _ ⟨_, h.isWhitneyTriangle⟩

/-- **The index of a straight triangle is zero.** -/
theorem isTriangleIndex_zero (h : IsStraightTriangle A B C x y z p v w) :
    IsTriangleIndex (single A) (single B) (single C) h.triangleClass 0 := by
  have hπ := Real.pi_pos
  obtain ⟨hv, hw, hvw⟩ := h.ne_zero
  obtain rfl := h.proj_left
  obtain rfl := h.proj_top
  obtain rfl := h.proj_right
  have edge := fun t => disk_mem_lines p v w (circlePt t) (norm_circlePt t)
  refine ⟨_, h.isWhitneyTriangle, rfl, _, fun _ => 2 * v.arg, fun _ => 2 * w.arg,
    fun _ => 2 * (w - v).arg, lineAngle v w, lineAngle w (w - v), lineAngle v (w - v),
    MaslovTransport.isTrivialization_comp torusSym ((TorusModel.isTrivialization_iff _
      fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_line hv h.first
      fun t ht => (edge t).1 (by rw [re_circlePt]; exact cos_nonneg_of_mem ht))
  · exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_line hvw h.third
      fun t ht => (edge t).2.1
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩)
        (by rw [im_circlePt]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2))
  · exact MaslovTransport.isBoundaryAngle_comp torusSym (isBoundaryAngle_line hw h.second
      fun t ht => (edge t).2.2
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1], ht.2⟩)
        (by rw [im_circlePt, show Real.sin t = -Real.sin (t - π) by simp [Real.sin_sub_pi]]
            exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
              (by linarith [ht.2]))))
  · exact MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus
      (by simpa using h.first 0) (by simpa using isTangentVector_line h.first 0) hv
      (by simpa using isTangentVector_line h.second 0) hw)
  · exact MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus
      (by simpa using h.second 1) (by simpa using isTangentVector_line h.second 1) hw
      (by simpa using isTangentVector_line h.third 1) hvw)
  · exact MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus
      (by simpa using h.first 1) (by simpa using isTangentVector_line h.first 1) hv
      (by simpa using isTangentVector_line h.third 0) hvw)
  · rw [lineAngle_sub h.pos]
    push_cast
    ring

/-- **The multiplicity of a straight triangle** at a point off the three subsets is the number of
the points of the open triangle over it. -/
theorem isTriangleMultiplicity_card (h : IsStraightTriangle A B C x y z p v w) {q : AngleTorus}
    (hq : q ∉ A ∪ B ∪ C) (T : Finset ℂ)
    (hT : ∀ a : ℂ, a ∈ T ↔
      0 < a.re ∧ 0 < a.im ∧ a.re + a.im < 1 ∧ proj (framePoint p v w a) = q) :
    IsTriangleMultiplicity q h.triangleClass T.card := by
  classical
  refine ⟨_, h.isWhitneyTriangle, rfl,
    (ComplexTransport.hasMultiplicity_comp_iff torusSym.toHomeomorph.injective (fun _ => rfl)
      _ _ _).2 ?_⟩
  have hinj : Function.Injective preimagePoint := fun a b h =>
    Complex.ext (congrArg Complex.im h) (neg_injective (congrArg Complex.re h))
  have hdisc : ∀ a ∈ T, ‖preimagePoint a‖ < 1 := by
    intro a ha
    obtain ⟨h1, h2, h3, -⟩ := (hT a).1 ha
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp [preimagePoint, abs_of_pos h1, abs_of_pos h2]
    linarith
  refine ⟨T.image preimagePoint, fun _ => 1, fun z hz => ?_, fun z₀ hz₀ => ?_, ?_⟩
  · have hmap : diskExtension triangleDisk z = triangleMap z := dif_pos hz
    constructor
    · rintro ⟨r, hr, k, hk⟩
      have hk' : proj (framePoint p v w (triangleMap z)) = q := by
        have := congrFun hr k
        rw [diskExtension_disk p v w hz, hmap] at this
        exact this.symm.trans hk
      obtain ⟨b1, b2, b3⟩ := triangleMap_bounds hz
      have c1 : 0 < (triangleMap z).re := b1.lt_of_ne fun e => hq (Or.inl (Or.inr (by
        rw [← hk', framePoint, ← e]
        simpa using h.second (triangleMap z).im)))
      have c2 : 0 < (triangleMap z).im := b2.lt_of_ne fun e => hq (Or.inl (Or.inl (by
        rw [← hk', framePoint, ← e]
        simpa using h.first (triangleMap z).re)))
      have c3 : (triangleMap z).re + (triangleMap z).im < 1 := b3.lt_of_ne fun e => hq (Or.inr (by
        have e' := h.third (triangleMap z).im
        rw [← hk', framePoint, eq_sub_of_add_eq e]
        convert e' using 2
        push_cast
        ring))
      refine Finset.mem_image.2 ⟨_, (hT _).2 ⟨c1, c2, c3, hk'⟩, ?_⟩
      exact ((diskExtension_eq_iff c1 c2 c3 hz).1 hmap).symm
    · intro hzT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hzT
      obtain ⟨h1, h2, h3, h4⟩ := (hT a).1 ha
      refine ⟨_, rfl, 0, ?_⟩
      rw [diskExtension_disk p v w hz, (diskExtension_eq_iff h1 h2 h3 hz).2 rfl]
      exact h4
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz₀
    obtain ⟨h1, h2, h3, h4⟩ := (hT a).1 ha
    have hn := hdisc a ha
    have hzb : preimagePoint a ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
    have he : diskExtension triangleDisk (preimagePoint a) = a :=
      (diskExtension_eq_iff h1 h2 h3 hzb).2 rfl
    set L : ℂ →L[ℝ] ℂ := imCLM.smulRight v - reCLM.smulRight w with hL
    have hLd : HasFDerivAt (fun z => framePoint p v w (diskExtension triangleDisk z)) L
        (preimagePoint a) := by
      refine (L.hasFDerivAt.const_add p).congr_of_eventuallyEq ?_
      have o : IsOpen {z : ℂ | z.re < 0 ∧ 0 < z.im ∧ -z.re + z.im < 1} :=
        (isOpen_lt continuous_re continuous_const).inter
          ((isOpen_lt continuous_const continuous_im).inter
            (isOpen_lt (continuous_re.neg.add continuous_im) continuous_const))
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn),
        o.mem_nhds (show preimagePoint a ∈ _ from ⟨by simp [preimagePoint, h2],
          by simp [preimagePoint, h1], by simp [preimagePoint]; linarith⟩)] with z hz hzo
      obtain ⟨g1, g2, g3⟩ := hzo
      rw [(diskExtension_eq_iff (w := -I * z) (by simpa using g2) (by simpa using g1)
        (by simp; linarith) (ball_subset_closedBall hz)).2 (by apply Complex.ext <;> simp)]
      simp [hL, framePoint]
      ring
    obtain ⟨c, hc⟩ := AngleTorus.eventually_chart_proj q (framePoint p v w a)
      (h4.symm ▸ mem_chart_source ℂ q)
    have hcont : Tendsto (fun z => framePoint p v w (diskExtension triangleDisk z))
        (𝓝 (preimagePoint a)) (𝓝 (framePoint p v w a)) := by
      conv => arg 3; rw [← he]
      exact hLd.continuousAt
    refine ⟨hn, fun r hr => ?_, fun z => proj (framePoint p v w (diskExtension triangleDisk z)),
      L, by show proj _ = _; rw [he, h4], continuous_proj.continuousAt.comp hLd.continuousAt, ?_,
      (hLd.add_const c).congr_of_eventuallyEq ((hcont.eventually hc).mono fun z hz => hz),
      Or.inl rfl, ?_⟩
    · rw [diskExtension_disk p v w hzb] at hr
      refine ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩
      rw [← h4, ← he]
      exact congrFun hr 0
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)] with z hz
      exact ⟨_, (diskExtension_disk p v w (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · rw [hL, det_frameLinear]
      simpa using h.pos
  · rw [Finset.sum_const, Finset.card_image_of_injective _ hinj]
    simp

end IsStraightTriangle

end FloerAnalysis
