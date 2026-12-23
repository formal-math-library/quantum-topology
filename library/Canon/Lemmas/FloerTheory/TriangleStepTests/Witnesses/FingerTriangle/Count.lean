/-
The one holomorphic triangle of the finger move for the complex structure.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.PlaneRegion
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.PlaneUnique
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Points
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordFinger
import Canon.Lemmas.FloerAnalysis.HS.ImmersedChart
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.Naturality.LevelCountAll
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps

/-!
# A count of triangles in genus one for the complex structure

For the finger move of the longitude, with corners the crossing `x` of the meridian and the
longitude, the crossing `θ` of the longitude and the finger next to it and the crossing `v` of the
meridian and the finger, a triangle that is holomorphic for the complex structure lifts to the
plane, where its image lies in the curved triangle, so it is the conformal map onto that triangle.
Its index and its multiplicity at the basepoint are zero: the count is one at level difference
zero and zero at all others.

## Main definitions

* `FloerTheory.FingerTriangle.xCorner`, `thetaCorner`, `vCorner`: the three corners.

## Main results

* `FloerTheory.FingerTriangle.exists_conformalTriangle`: the triangle.
* `FloerTheory.FingerTriangle.eq_of_holomorphic`: it is the only one.
* `FloerTheory.FingerTriangle.triangleLevelCount_finger`: the count.
* `FloerTheory.FingerTriangle.eq_vCorner`: `v` is the only crossing of the meridian and the finger.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter Complex HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open HeegaardFloer.TorusDisk
open FloerAnalysis.CliffordFinger TorusSphereMaps

noncomputable section

namespace FloerTheory.FingerTriangle

/-- The crossing of the meridian and the longitude. -/
def xCorner : SymmetricProductSpace AngleTorus 1 :=
  single (AngleTorus.mk (Circle.exp π) (Circle.exp π))

/-- The crossing of the longitude and the finger at the angle `π / 2`. -/
def thetaCorner : SymmetricProductSpace AngleTorus 1 :=
  single (AngleTorus.mk (Circle.exp π) (Circle.exp (π / 2)))

/-- The crossing of the meridian and the finger. -/
def vCorner : SymmetricProductSpace AngleTorus 1 :=
  single (AngleTorus.mk (Circle.exp (π - 1)) (Circle.exp π))

/-! ### Lifts to the plane -/

/-- A point of the circle in the lower left quarter. -/
theorem mem_quarterArcs {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    (z.im ≤ 0 → ∃ t ∈ Icc π (3 * π / 2), circlePt t = ⟨z, mem_closedBall_zero_iff.2 hz.le⟩) ∧
      (0 ≤ z.im → ∃ t ∈ Icc (π / 2) π, circlePt t = ⟨z, mem_closedBall_zero_iff.2 hz.le⟩) := by
  have h := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, hz, Complex.ofReal_one, one_mul] at h
  have hexp : ∀ s : ℝ, Complex.exp (((s + π : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((s : ℂ) * Complex.I) := fun s => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have harg := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
    (show 0 ≤ (-z).re by simpa using hre))
  refine ⟨fun him => ⟨arg (-z) + π, ⟨?_, by linarith [harg.2]⟩, Subtype.ext ?_⟩, fun him => ?_⟩
  · linarith [Complex.arg_nonneg_iff.2 (show 0 ≤ (-z).im by simpa using him)]
  · rw [coe_circlePt, hexp, h, neg_neg]
  · have h' := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h'
    refine ⟨arg z, ⟨?_, Complex.arg_le_pi z⟩, Subtype.ext ((coe_circlePt _).trans h')⟩
    rcases hre.lt_or_eq with hlt | heq
    · by_contra hlt'
      have := Complex.abs_arg_le_pi_div_two_iff.1 (abs_le.2
        ⟨by linarith [Complex.arg_nonneg_iff.2 him, Real.pi_pos], (not_le.1 hlt').le⟩)
      linarith
    · have : z = Complex.I := by
        have hn := Complex.sq_norm z
        rw [Complex.normSq_apply, hz, heq] at hn
        exact Complex.ext (by simp [heq]) (by simp only [Complex.I_im]; nlinarith)
      rw [this, Complex.arg_I]

/-- The middle of the box. -/
def boxCentre : ℂ := (3 : ℝ) + (2 : ℝ) * Complex.I

/-- The first coordinate about the middle of the box covers the curved triangle. -/
theorem sub_boxCentre_mem_target {w : ℂ} (hw : w ∈ curvedTriangle) :
    w - boxCentre ∈ (AngleTorus.chart (AngleTorus.proj boxCentre)).target := by
  obtain ⟨b1, b2, a1, a2⟩ := hw
  have := Real.neg_one_le_cos w.im
  refine ⟨?_, ?_⟩
  · show (w - boxCentre).re ∈ Ioo (-π) π
    simp [boxCentre]
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
  · show (w - boxCentre).im ∈ Ioo (-π) π
    simp [boxCentre]
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]

/-- A point over the line `y = π` is on the meridian. -/
theorem proj_right {w : ℂ} (h : w.im = π) :
    AngleTorus.proj w = lowerCircle 0 (Circle.exp w.re) := by
  show AngleTorus.mk _ (Circle.exp _) = _
  rw [h]
  rfl

/-- A point over the line `x = π` is on the longitude. -/
theorem proj_lower {w : ℂ} (h : w.re = π) :
    AngleTorus.proj w = upperCircle 0 (Circle.exp w.im) := by
  show AngleTorus.mk (Circle.exp _) _ = _
  rw [h]
  rfl

/-- A point over the curve `x = π + cos y` is on the finger. -/
theorem proj_upper {w : ℂ} (h : w.re = π + Real.cos w.im) :
    AngleTorus.proj w = finger 0 (Circle.exp w.im) := by
  show AngleTorus.mk (Circle.exp _) _ = AngleTorus.mk (Circle.exp _) _
  rw [h, fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The inverse chart about the middle of the box is the projection moved by it. -/
theorem chart_symm_boxCentre (w : ℂ) :
    (AngleTorus.chart (AngleTorus.proj boxCentre)).symm w = AngleTorus.proj (w + boxCentre) := by
  rw [AngleTorus.chart_symm_eq_proj]
  have h3 : Complex.arg ((Circle.exp boxCentre.re : Circle) : ℂ) = 3 := by
    rw [show boxCentre.re = 3 by simp [boxCentre],
      Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
  have h2 : Complex.arg ((Circle.exp boxCentre.im : Circle) : ℂ) = 2 := by
    rw [show boxCentre.im = 2 by simp [boxCentre],
      Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
  congr 1
  simp only [AngleTorus.proj, AngleTorus.mk, h3, h2]
  rfl

/-- The squared direction of a non-zero number with a given argument. -/
theorem turn_eq_of_eq {v : ℂ} {r L : ℝ} (hr : 0 < r) (h : v = r * Complex.exp (L * Complex.I)) :
    ClassMaslov.turn v = Complex.exp ((2 * L : ℝ) * Complex.I) := by
  subst h
  rw [ClassMaslov.turn, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
    Real.norm_eq_abs, abs_of_pos hr, mul_one, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne'),
    sq, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The velocity in a chart of a curve given in the plane. -/
theorem chartVelocity_eq_deriv {p : AngleTorus} {δ : Circle → AngleTorus} {s : Circle}
    {f : ℝ → ℂ} {f' : ℂ} (hf : ∀ θ : ℝ, δ (s * Circle.exp θ) = AngleTorus.proj (f θ))
    (hd : HasDerivAt f f' 0) (hs : δ s ∈ (AngleTorus.chart p).source) :
    chartVelocity (AngleTorus.chart p) δ s = f' := by
  have h0 : δ s = AngleTorus.proj (f 0) := by simpa using hf 0
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chart_proj p (f 0) (h0 ▸ hs)
  refine ((hd.add_const k).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hd.continuousAt.eventually hk] with θ hθ
  rw [hf, hθ]

theorem isCurveFamily_lower : CurveFamily.IsCurveFamily lowerCircle :=
  Diag.isCurveFamily_of_isSmoothEmbedding
    (fun i => TorusCircles.isSmoothEmbedding_meridianCurve (Circle.exp π) i)
    fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h

theorem isCurveFamily_upper : CurveFamily.IsCurveFamily upperCircle :=
  Diag.isCurveFamily_of_isSmoothEmbedding
    (fun i => fingerAt_zero ▸ isSmoothEmbedding_fingerAt 0 i)
    fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h

theorem isCurveFamily_finger : CurveFamily.IsCurveFamily finger :=
  Diag.isCurveFamily_of_isSmoothEmbedding (isSmoothEmbedding_fingerAt 1)
    fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h

/-! ### The triangle -/

/-- A triangle given in the plane on the curved triangle with its sides has index zero. -/
theorem isTriangleIndex_of_lift {W : ℂ → ℂ} (hW : ContinuousOn W (closedBall 0 1))
    (hK : MapsTo W (closedBall 0 1) curvedTriangle) (hm : W (-1) = ⟨π, π / 2⟩)
    (hi : W Complex.I = ⟨π - 1, π⟩)
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (W z).im = π)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (W z).re = π + Real.cos (W z).im)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (W z).re = π)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (huW : ∀ z, u z = single (AngleTorus.proj (W z)))
    (hu' : IsWhitneyTriangle (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
      (torus (range ∘ finger)) xCorner thetaCorner vCorner u) :
    IsTriangleIndex (range ∘ lowerCircle) (range ∘ upperCircle) (range ∘ finger)
      (Quot.mk _ ⟨u, hu'⟩ : TriangleClass _ _ _ _ _ _) 0 := by
  set p := AngleTorus.proj boxCentre
  set χ := AngleTorus.chart p
  have hS : ∀ {w : ℂ}, w - boxCentre ∈ χ.target → AngleTorus.proj w ∈ χ.source := fun {w} hw => by
    rw [← sub_add_cancel w boxCentre, ← chart_symm_boxCentre]
    exact χ.map_target hw
  have hcirc : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hsrc : ∀ t : ℝ,
      AngleTorus.proj (W (Complex.exp (t * Complex.I))) ∈ χ.source := fun t =>
    hS (sub_boxCentre_mem_target (hK (hcirc t)))
  have hquad : ∀ t : ℝ, (Complex.exp (t * Complex.I)).re = Real.cos t ∧
      (Complex.exp (t * Complex.I)).im = Real.sin t := fun t =>
    ⟨Complex.exp_ofReal_mul_I_re t, Complex.exp_ofReal_mul_I_im t⟩
  have hA : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      0 ≤ (Complex.exp (t * Complex.I)).re := fun t ht => by
    rw [(hquad t).1]; exact Real.cos_nonneg_of_mem_Icc ht
  have hC : ∀ t ∈ Icc (π / 2) π, (Complex.exp (t * Complex.I)).re ≤ 0 ∧
      0 ≤ (Complex.exp (t * Complex.I)).im := fun t ht => by
    rw [(hquad t).1, (hquad t).2]
    exact ⟨Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos]),
      Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩⟩
  have hB : ∀ t ∈ Icc π (3 * π / 2), (Complex.exp (t * Complex.I)).re ≤ 0 ∧
      (Complex.exp (t * Complex.I)).im ≤ 0 := fun t ht => by
    rw [(hquad t).1, (hquad t).2]
    refine ⟨Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
      (by linarith [ht.2]), ?_⟩
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2, Real.pi_pos])
      (by linarith [ht.1])
  let F : ℝ → ℂ := fun t => W (Complex.exp (t * Complex.I))
  have hFc : Continuous F := hW.comp_continuous (by fun_prop) hcirc
  refine isTriangleIndex_immersedTriangle (d := 1) (h := fun _ w => AngleTorus.proj (w + boxCentre))
    (O := fun _ => χ.target) (χ := fun _ _ => χ) (w := fun _ z => W z - boxCentre)
    (fun _ => ⟨χ.open_target, fun _ _ => IsManifold.subset_maximalAtlas (mem_range_self p),
      fun _ hz => hz, fun _ _ w _ => chart_symm_boxCentre w⟩)
    (fun _ => hW.sub continuousOn_const)
    (fun _ z hz => sub_boxCentre_mem_target (hK hz))
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun z => by simp only [sub_add_cancel]; exact huW z) hu'
    isCurveFamily_lower isCurveFamily_upper isCurveFamily_finger 1 1 1
    (σa := fun t _ => Circle.exp (F t).re) (σb := fun t _ => Circle.exp (F t).im)
    (σc := fun t _ => Circle.exp (F t).im)
    (La := fun _ _ => 0) (Lb := fun _ _ => π / 2)
    (Lc := fun t _ => π / 2 + Real.arctan (Real.sin (F t).im))
    ?_ ?_ ?_ (fun _ => continuousOn_const)
    (fun _ => (continuous_const.add (Real.continuous_arctan.comp (Real.continuous_sin.comp
      (Complex.continuous_im.comp hFc)))).continuousOn)
    (fun _ => continuousOn_const) ?_ ?_ ?_ (mx := fun _ => 0) (my := fun _ => 0)
    (mv := fun _ => 0) ?_ ?_ ?_ (fun _ => by simp)
  · intro t ht k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [sub_add_cancel, Equiv.Perm.one_apply]
    exact (proj_right (hr _ (Complex.norm_exp_ofReal_mul_I t) (hA t ht))).symm
  · intro t ht k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [sub_add_cancel, Equiv.Perm.one_apply]
    exact (proj_upper (hu _ (Complex.norm_exp_ofReal_mul_I t) (hC t ht).1 (hC t ht).2)).symm
  · intro t ht k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [sub_add_cancel, Equiv.Perm.one_apply]
    exact (proj_lower (hl _ (Complex.norm_exp_ofReal_mul_I t) (hB t ht).1 (hB t ht).2)).symm
  · intro t ht k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hp := proj_right (hr _ (Complex.norm_exp_ofReal_mul_I t) (hA t ht))
    rw [chartVelocity_eq_deriv (f := fun θ : ℝ => (((F t).re + θ : ℝ) : ℂ) + (π : ℝ) * Complex.I)
      (f' := 1) (fun θ => ?_) ?_ ?_]
    · exact turn_eq_of_eq one_pos (by simp)
    · simpa using (((hasDerivAt_id (0 : ℝ)).const_add (F t).re).ofReal_comp).add_const
        ((π : ℂ) * Complex.I)
    · exact hp ▸ hsrc t
    · rw [AngleTorus.proj_ofReal_add, Circle.exp_add]
      rfl
  · intro t ht k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hp := proj_upper (hu _ (Complex.norm_exp_ofReal_mul_I t) (hC t ht).1 (hC t ht).2)
    rw [chartVelocity_eq_deriv (f := fun θ : ℝ => ((π + Real.cos ((F t).im + θ) : ℝ) : ℂ) +
      (((F t).im + θ : ℝ) : ℂ) * Complex.I)
      (f' := ((-Real.sin (F t).im : ℝ) : ℂ) + Complex.I) (fun θ => ?_) ?_ ?_]
    · refine turn_eq_of_eq (r := √(1 + Real.sin (F t).im ^ 2))
        (Real.sqrt_pos.2 (by positivity)) ?_
      have h0 : (0 : ℝ) < √(1 + Real.sin (F t).im ^ 2) := Real.sqrt_pos.2 (by positivity)
      apply Complex.ext
      · rw [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.re_ofReal_mul,
          Complex.exp_ofReal_mul_I_re, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Real.sin_arctan]
        field_simp
        ring
      · rw [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, Complex.im_ofReal_mul,
          Complex.exp_ofReal_mul_I_im, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
          Real.cos_arctan]
        field_simp
        ring
    · have h1 : HasDerivAt (fun θ : ℝ => (F t).im + θ) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add _
      simpa [Pi.add_def] using
        (h1.cos.const_add π).ofReal_comp.add (h1.ofReal_comp.mul_const Complex.I)
    · exact hp ▸ hsrc t
    · rw [AngleTorus.proj_ofReal_add, ← Circle.exp_add]
      show AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _ = _
      rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · intro t ht k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hp := proj_lower (hl _ (Complex.norm_exp_ofReal_mul_I t) (hB t ht).1 (hB t ht).2)
    rw [chartVelocity_eq_deriv
      (f := fun θ : ℝ => ((π : ℝ) : ℂ) + (((F t).im + θ : ℝ) : ℂ) * Complex.I)
      (f' := Complex.I) (fun θ => ?_) ?_ ?_]
    · exact turn_eq_of_eq one_pos (by simp [Complex.exp_pi_div_two_mul_I])
    · simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (F t).im).ofReal_comp).mul_const
        Complex.I).const_add (π : ℂ)
    · exact hp ▸ hsrc t
    · rw [AngleTorus.proj_ofReal_add, Circle.exp_add]
      rfl
  · intro k
    simp only [Int.cast_zero, zero_mul, add_zero, sub_zero, mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · intro k
    have h : W (Complex.exp (π * Complex.I)) = ⟨π, π / 2⟩ := by
      rw [Complex.exp_pi_mul_I]; exact hm
    simp only [F, h, Int.cast_zero, zero_mul, add_zero, Real.sin_pi_div_two, Real.arctan_one,
      mem_Ioo]
    constructor <;> linarith [Real.pi_pos]
  · intro k
    have h : W (Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I)) = ⟨π - 1, π⟩ := by
      rw [show Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I by
        push_cast; exact Complex.exp_pi_div_two_mul_I]
      exact hi
    simp only [F, h, Int.cast_zero, zero_mul, add_zero, sub_zero, Real.sin_pi, Real.arctan_zero,
      mem_Ioo]
    constructor <;> linarith [Real.pi_pos]

/-- The basepoint is off the three circles. -/
theorem point_notMem (k : Fin 1) :
    point ∉ range (lowerCircle k) ∧ point ∉ range (upperCircle k) ∧ point ∉ range (finger k) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have := eq_of_exp_eq (a := π) (b := -(π / 2)) (by
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
      (congrArg (fun p : AngleTorus => p.2) hu)
    linarith [Real.pi_pos]
  · rintro ⟨u, hu⟩
    have := eq_of_exp_eq (a := π) (b := 0) (by
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos])
      ((congrArg (fun p : AngleTorus => p.1) hu).trans Circle.exp_zero.symm)
    linarith [Real.pi_pos]
  · intro h
    have := re_fst_fingerAt (t := 1) ⟨zero_le_one, le_rfl⟩ h
    simp [point, AngleTorus.mk] at this
    linarith

/-- **The triangle**: a holomorphic triangle of the complex structure with these corners whose
class has index zero and multiplicity zero at the basepoint. -/
theorem exists_conformalTriangle :
    ∃ (Φ Ψ : ℂ → ℂ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1))
      (h : IsWhitneyTriangle (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
        (torus (range ∘ finger)) xCorner thetaCorner vCorner u),
      IsTriangleRegion curvedTriangle meridianLine leftSides Φ Ψ ∧
      Ψ (-Complex.I) = ⟨π, π⟩ ∧ Ψ Complex.I = ⟨π - 1, π⟩ ∧ Ψ (-1) = ⟨π, π / 2⟩ ∧
      (∀ z, u z = single (AngleTorus.proj (Ψ z))) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI u ∧
      IsTriangleIndex (range ∘ lowerCircle) (range ∘ upperCircle) (range ∘ finger)
        (Quot.mk _ ⟨u, h⟩ : TriangleClass _ _ _ _ _ _) 0 ∧
      IsTriangleMultiplicity point (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ lowerCircle))
        (torus (range ∘ upperCircle)) (torus (range ∘ finger)) xCorner thetaCorner vCorner) 0 := by
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, sr, su, sl⟩ := exists_planeRegion
  obtain ⟨u, hu, hol⟩ := exists_productDisc (S := AngleTorus)
    (Ψ := fun _ : Fin 1 => fun z => AngleTorus.proj (Ψ z))
    (fun _ => AngleTorus.continuous_proj.comp_continuousOn hR.inv_continuousOn)
    fun _ z hz => ((contMDiff_proj (Ψ z)).mdifferentiableAt (by simp)).comp z
      (hR.inv_mdifferentiable z hz)
  have h : IsWhitneyTriangle (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
      (torus (range ∘ finger)) xCorner thetaCorner vCorner u := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z h1 h2 => ?_,
      fun z h1 h2 h3 => ?_, fun z h1 h2 h3 => ?_⟩
    · rw [hu, hz, v0]; rfl
    · rw [hu, hz, v2]; rfl
    · rw [hu, hz, v1]; rfl
    all_goals refine (mem_torus_iff _ _).2 ?_
    all_goals rw [hu, show coord (SymmetricProductSpace.mk fun _ : Fin 1 => _) = _ from
      coord_single _]
    · exact proj_right (sr z h1 h2) ▸ mem_range_self _
    · exact proj_lower (sl z h1 h2 h3) ▸ mem_range_self _
    · exact proj_upper (su z h1 h2 h3) ▸ mem_range_self _
  refine ⟨Φ, Ψ, u, h, hR, v0, v1, v2, hu, hol,
    isTriangleIndex_of_lift hR.inv_continuousOn hR.inv_mapsTo v2 v1 sr su sl hu h,
    u, h, rfl, ∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty z), by simp,
    by simp⟩
  rintro ⟨q, hq, k, hk⟩
  obtain ⟨b1, b2, a1, a2⟩ := hR.inv_mapsTo hz
  rw [show diskExtension u z = u ⟨z, hz⟩ from dif_pos hz, hu] at hq
  have h1 : q k = AngleTorus.proj (Ψ z) := congrFun (TorusModel.mk_injective hq) k
  rw [hk] at h1
  have := Real.neg_one_le_cos (Ψ z).im
  have := eq_of_exp_eq (a := (Ψ z).re) (b := 0) (by
    rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three, Real.pi_pos])
    (((congrArg (fun p : AngleTorus => p.1) h1).symm).trans Circle.exp_zero.symm)
  linarith [Real.pi_gt_three]

/-- **Uniqueness**: every holomorphic triangle with these corners is the conformal one. -/
theorem eq_of_holomorphic {Φ Ψ : ℂ → ℂ}
    (hR : IsTriangleRegion curvedTriangle meridianLine leftSides Φ Ψ)
    (v0 : Ψ (-Complex.I) = ⟨π, π⟩) (v1 : Ψ Complex.I = ⟨π - 1, π⟩) (v2 : Ψ (-1) = ⟨π, π / 2⟩)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : IsWhitneyTriangle (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
      (torus (range ∘ finger)) xCorner thetaCorner vCorner u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI u) (z : closedBall (0 : ℂ) 1) :
    u z = single (AngleTorus.proj (Ψ z)) := by
  obtain ⟨hx, hy, -, hr, hl, hup⟩ := hu
  have hcb : ∀ {ζ : ℂ}, ‖ζ‖ ≤ 1 → ζ ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h
  have hcI : (circlePt (-(π / 2)) : ℂ) = -Complex.I := coe_circlePt_neg_pi_div_two
  obtain ⟨w, hw0, hw⟩ := TorusDisk.exists_lift
    ⟨fun ζ => coord (u ζ), contMDiff_coord.continuous.comp u.continuous⟩ (circlePt (-(π / 2)))
    ⟨π, π⟩ (by
      show _ = coord (u _)
      rw [hx _ hcI, xCorner, coord_single]
      rfl)
  replace hw : ∀ ζ, AngleTorus.proj (w ζ) = coord (u ζ) := hw
  set G := diskExtension w
  have hG : ∀ {ζ : ℂ} (h : ζ ∈ closedBall (0 : ℂ) 1), G ζ = w ⟨ζ, h⟩ := fun h => dif_pos h
  have hGc : ContinuousOn G (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact w.continuous.congr fun ζ => by simp [Set.domRestrict_apply, G, diskExtension, ζ.2]
  let re' : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).re, by fun_prop⟩
  let im' : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).im, by fun_prop⟩
  let cv : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).re - Real.cos (w ζ).im, by fun_prop⟩
  -- the three sides
  have sideA : ∀ t ∈ Icc (-(π / 2)) (π / 2), Circle.exp (im' (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hr (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht))
    exact ((congrArg Prod.snd (hb.trans (hw _).symm)).symm :)
  have sideB : ∀ t ∈ Icc π (3 * π / 2), Circle.exp (re' (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hl (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2])) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])))
    exact ((congrArg Prod.fst (hb.trans (hw _).symm)).symm :)
  have sideC : ∀ t ∈ Icc (π / 2) π, Circle.exp (cv (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hup (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2))
    obtain rfl : b = Circle.exp (w (circlePt t)).im :=
      congrArg Prod.snd (hb.trans (hw _).symm)
    have e : Circle.exp (fingerHeight 1 _) = Circle.exp (w (circlePt t)).re :=
      congrArg Prod.fst (hb.trans (hw _).symm)
    rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at e
    show Circle.exp ((w (circlePt t)).re - Real.cos (w (circlePt t)).im) = _
    rw [Circle.exp_sub, ← e, ← Circle.exp_sub, add_sub_cancel_right]
  have hπ := Real.pi_pos
  -- the height at `-1`
  have h1 : (circlePt π : ℂ) = -1 := Complex.exp_pi_mul_I
  have hre1 : (w (circlePt π)).re = π := by
    have := apply_circlePt_eq re' sideB ⟨le_rfl, by linarith⟩
      (t' := 3 * π / 2) ⟨by linarith, le_rfl⟩
    rw [circlePt_three_pi_div_two] at this
    exact this.trans (congrArg Complex.re hw0)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (w (circlePt π)).im = π / 2 + k * (2 * π) := by
    refine Circle.exp_eq_exp.1 ?_
    have := (hw (circlePt π)).trans (by rw [hy _ h1, thetaCorner, coord_single])
    exact congrArg Prod.snd this
  -- the lines through the lifted sides
  have lineA : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 ≤ ζ.re → (G ζ).im = π := by
    intro ζ hζ hre
    obtain ⟨t, ht, e⟩ := (mem_halfArc hζ).1 hre
    rw [hG (hcb hζ.le), show (⟨ζ, hcb hζ.le⟩ : closedBall (0 : ℂ) 1) = circlePt t from
      Subtype.ext e.symm]
    exact (apply_circlePt_eq im' sideA ht (t' := -(π / 2)) ⟨le_rfl, by linarith⟩).trans
      (congrArg Complex.im hw0)
  have lineB : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ.re ≤ 0 → ζ.im ≤ 0 → (G ζ).re = π := by
    intro ζ hζ hre him
    obtain ⟨t, ht, e⟩ := (mem_quarterArcs hζ hre).1 him
    rw [hG (hcb hζ.le), ← e]
    exact (apply_circlePt_eq re' sideB ht (t' := π) ⟨le_rfl, by linarith⟩).trans hre1
  have lineC : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ.re ≤ 0 → 0 ≤ ζ.im →
      (G ζ).re = π + Real.cos (G ζ).im := by
    intro ζ hζ hre him
    obtain ⟨t, ht, e⟩ := (mem_quarterArcs hζ hre).2 him
    rw [hG (hcb hζ.le), ← e]
    have hc : (w (circlePt π)).re - Real.cos (w (circlePt π)).im = π := by
      rw [hk, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two, sub_zero, hre1]
    have : (w (circlePt t)).re - Real.cos (w (circlePt t)).im = π :=
      (apply_circlePt_eq cv sideC ht (t' := π) ⟨by linarith, le_rfl⟩).trans hc
    linarith
  have hG1 : G (-1) = w (circlePt π) := by
    rw [hG (hcb (by simp))]
    exact congrArg w (Subtype.ext h1.symm)
  have hmem := fun {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) =>
    mem_curvedTriangle_of_holomorphic hGc (differentiableOn_lift hol hw) k
      (by rw [hG1]; exact Complex.ext hre1 hk) lineA lineB lineC hζ
  have hK : MapsTo G (closedBall 0 1) curvedTriangle := fun ζ hζ => hmem hζ
  have heq : EqOn G Ψ (closedBall 0 1) := by
    refine hR.eqOn_inverse hGc hK (fun ζ hζ => mdifferentiableAt_iff_differentiableAt.2
        ((differentiableOn_lift hol hw).differentiableAt (isOpen_ball.mem_nhds hζ)))
      lineA (fun ζ hζ hre => ?_) (fun ζ hζ => ?_)
    · rcases le_total ζ.im 0 with h | h
      exacts [Or.inl (lineB ζ hζ hre h), Or.inr (lineC ζ hζ hre h)]
    · rcases hζ with rfl | rfl | rfl
      · rw [v0, hG (hcb (by simp)), ← hw0]
        exact congrArg w (Subtype.ext hcI.symm)
      · obtain ⟨m1, m2, -, -⟩ := hmem (hcb (show ‖(-1 : ℂ)‖ ≤ 1 by simp))
        rw [v2, hG1]
        rw [hG1, hk] at m1 m2
        obtain rfl : k = 0 := by
          rcases lt_trichotomy k 0 with h | h | h
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
            nlinarith
          · exact h
          · have : (1 : ℝ) ≤ k := by exact_mod_cast h
            nlinarith
        exact Complex.ext hre1 (by simpa using hk)
      · rw [v1]
        have hi := lineA Complex.I (by simp) (by simp)
        have hr' := lineC Complex.I (by simp) (by simp) (by simp)
        rw [hi, Real.cos_pi, ← sub_eq_add_neg] at hr'
        exact Complex.ext hr' hi
  rw [← single_coord (u z), ← hw, ← hG z.2, heq z.2]

/-- **The count**: for the complex structure it is one at level difference zero and zero at
all others. -/
theorem triangleLevelCount_finger (n : ℤ) :
    triangleLevelCount (range ∘ lowerCircle) (range ∘ upperCircle) (range ∘ finger) point
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1))
      xCorner thetaCorner vCorner n = if n = 0 then 1 else 0 := by
  obtain ⟨Φ, Ψ, u, h, hR, v0, v1, v2, hu, hol, hi, hm⟩ := exists_conformalTriangle
  have hμ : ∀ μ, IsTriangleIndex (range ∘ lowerCircle) (range ∘ upperCircle) (range ∘ finger)
      (Quot.mk _ ⟨u, h⟩ : TriangleClass _ _ _ _ _ _) μ ↔ μ = 0 := by
    obtain ⟨μ, -, hμu⟩ := Polygon.existsUnique_isTriangleIndex isCurveFamily_lower
      isCurveFamily_upper isCurveFamily_finger
      (fun i j s t _ => by
        rw [show velocity (lowerCircle i) s = 1 from AngleTorus.deriv_chartAt_fst _ s,
          show velocity (upperCircle j) t = Complex.I from AngleTorus.deriv_chartAt_snd _ t]
        simp)
      (fun i j s t h => transverse_upper_finger h)
      (fun i j s t _ => transverse_lower_finger)
      (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ lowerCircle))
        (torus (range ∘ upperCircle)) (torus (range ∘ finger)) xCorner thetaCorner vCorner)
    have h0 : μ = 0 := (hμu 0 hi).symm
    exact fun m => ⟨fun h' => (hμu m h').trans h0, fun h' => h' ▸ hi⟩
  have hmu : ∀ m, IsTriangleMultiplicity point (Quot.mk _ ⟨u, h⟩ : TriangleClass
      (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle)) (torus (range ∘ finger))
      xCorner thetaCorner vCorner) m ↔ m = 0 := fun m =>
    ⟨fun h' => isTriangleMultiplicity_unique (fun k => point_notMem k) h' hm, fun h' => h' ▸ hm⟩
  have heq : ∀ {u'} {ψ : TriangleClass (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
      (torus (range ∘ finger)) xCorner thetaCorner vCorner},
      u' ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ → u' = u := by
    rintro u' ψ ⟨h', -, hs, he⟩
    exact ContinuousMap.ext fun z =>
      (eq_of_holomorphic hR v0 v1 v2 h' ⟨hs, he⟩ z).trans (hu z).symm
  refine (triangleLevelCount_univ _ _ _ _ _ _ _ _ n).trans ?_
  split_ifs with hn
  · subst hn
    convert Nat.cast_one (R := ZMod 2)
    convert Set.ncard_singleton u using 2
    exact Set.eq_singleton_iff_unique_mem.2
      ⟨⟨_, hμ, hmu, h, rfl, hol.1, hol.2⟩, fun u' ⟨_, _, _, hu'⟩ => heq hu'⟩
  · convert Nat.cast_zero (R := ZMod 2)
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (ncard_empty _)
    rintro u' ⟨ψ, -, hφ, hu'⟩
    obtain rfl := heq hu'
    obtain ⟨h', rfl, -⟩ := hu'
    exact hn (((hφ 0).1 ((hmu 0).2 rfl)).symm)

/-- The meridian and the finger cross once. -/
theorem eq_vCorner {p : SymmetricProductSpace AngleTorus 1}
    (hp : p ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ finger)) : p = vCorner := by
  obtain ⟨a, ha⟩ := (mem_torus_iff _ _).1 hp.1
  obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 hp.2
  rw [← single_coord p, vCorner]
  refine congrArg single ?_
  rw [← hb]
  obtain rfl : b = Circle.exp π := congrArg (fun q : AngleTorus => q.2) (hb.trans ha.symm)
  show AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _ = _
  rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi,
    ← sub_eq_add_neg]

end FloerTheory.FingerTriangle

end
