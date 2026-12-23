/-
The diagram of the solid torus with a finger of the meridian across an arc.
-/
import Canon.Lemmas.BorderedFloer.TorusDiagrams

/-!
# The solid torus with a finger

On the torus of two angles `x`, `y`, with the two coordinate circles as arcs through the puncture,
the graph `y = -cos x` is isotopic to the meridian `y = π` of the standard diagram away from the
puncture.  It crosses the vertical arc once, and the horizontal one twice.

## Main definitions

* `BorderedFloer.FingerTorus.finger`: the circle.
* `BorderedFloer.FingerTorus.fingerTorus`: the diagram.
-/

namespace BorderedFloer.FingerTorus

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer
open BorderedFloer.AnalyticDiagramTest

/-- The circle `y = -cos x`. -/
noncomputable def finger (u : Circle) : AngleTorus := AngleTorus.mk u (Circle.exp (-(u : ℂ).re))

/-- The circle as a set. -/
theorem range_finger : range finger = {q : AngleTorus | q.2 = Circle.exp (-(q.1 : ℂ).re)} :=
  Set.ext fun q => ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩

/-- The circle in angles. -/
theorem finger_exp (x : ℝ) :
    finger (Circle.exp x) = proj ((x : ℂ) + ((-Real.cos x : ℝ) : ℂ) * Complex.I) := by
  rw [proj_ofReal_add, finger, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The graph of `-cos` in the plane is smooth, with slope `sin`. -/
theorem graph_spec : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) + ((-Real.cos x : ℝ) : ℂ) * Complex.I) ∧
    ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) + ((-Real.cos x : ℝ) : ℂ) * Complex.I)
      (1 + (Real.sin x : ℂ) * Complex.I) x := by
  refine ⟨?_, fun x => ?_⟩
  · have h : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
    exact h.add ((h.comp Real.contDiff_cos.neg).mul contDiff_const)
  · have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => ((-Real.cos x : ℝ) : ℂ)) (Real.sin x : ℂ) x := by
      simpa using (Real.hasDerivAt_cos x).neg.ofReal_comp
    exact h1.add (h2.mul_const Complex.I)

/-- The velocity of the circle. -/
theorem velocity_finger (s : Circle) :
    velocity finger s = 1 + ((s : ℂ).im : ℂ) * Complex.I := by
  have hs : Real.sin (s : ℂ).arg = (s : ℂ).im := by rw [Complex.sin_arg, Circle.norm_coe, div_one]
  have h := deriv_chartAt_of_eq_proj (c := finger) (s := s)
    (φ := fun θ : ℝ => (((s : ℂ).arg + θ : ℝ) : ℂ) +
      ((-Real.cos ((s : ℂ).arg + θ) : ℝ) : ℂ) * Complex.I)
    (fun θ => by rw [← finger_exp, Circle.exp_add, Circle.exp_arg])
    ((graph_spec.2 _).comp_const_add (s : ℂ).arg 0)
  simpa [velocity, hs] using h

/-- The circle is smoothly embedded. -/
theorem isSmoothEmbedding_finger : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ finger := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (finger ∘ Circle.exp) :=
    contMDiff_of_eq_proj finger_exp graph_spec.1
  rw [← Manifold.circleDescent_comp_exp finger]
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) hsm
    (Circle.periodic_exp.comp finger) (fun t => mfderiv_ne_zero_of_deriv hsm t ?_) fun s t h => ?_
  · have e : deriv (fun θ => chartAt ℂ ((finger ∘ Circle.exp) t)
          ((finger ∘ Circle.exp) (t + θ))) 0 =
        deriv (fun θ => chartAt ℂ ((finger ∘ Circle.exp) t) ((finger ∘ Circle.exp) θ)) t := by
      rw [deriv_comp_const_add (f := fun θ => chartAt ℂ ((finger ∘ Circle.exp) t)
        ((finger ∘ Circle.exp) θ)), add_zero]
    have e' := velocity_finger (Circle.exp t)
    simp only [velocity, ← Circle.exp_add] at e'
    rw [← e]
    exact e'.trans_ne fun h => by simpa using congrArg Complex.re h
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h)
    exact ⟨m, by linarith⟩

/-- A number between `-π` and `π` is determined by its point of the circle. -/
theorem eq_of_exp_eq {a b : ℝ} (h : Circle.exp a = Circle.exp b) (hab : |a - b| < 2 * π) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  obtain ⟨h1, h2⟩ := abs_lt.1 hab
  have h3 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h4 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
  have : m < 1 := by exact_mod_cast h3
  have : -1 < m := by exact_mod_cast h4
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- There is no point of the circle near the puncture. -/
theorem finger_disjoint : Disjoint (range finger) (endChart (AngleTorus.mk 1 1)).source := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ hs
  obtain ⟨h1, h2⟩ := (mem_endChart_source _ _).1 hs
  set z := AngleTorus.chart (AngleTorus.mk 1 1) (finger u)
  have hz : finger u = AngleTorus.mk (1 * Circle.exp z.re) (1 * Circle.exp z.im) :=
    ((AngleTorus.chart _).left_inv h1).symm.trans (chart_symm_apply _ _)
  rw [one_mul, one_mul] at hz
  have hu : u = Circle.exp z.re := congrArg Prod.fst hz
  have hv : Circle.exp (-(u : ℂ).re) = Circle.exp z.im := congrArg Prod.snd hz
  rw [hu, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hv
  have him := (Complex.abs_im_le_norm z).trans_lt h2
  have e := eq_of_exp_eq hv (by
    have := abs_sub (-Real.cos z.re) z.im
    rw [abs_neg] at this
    linarith [Real.abs_cos_le_one z.re, Real.pi_gt_three])
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply, ← e] at hn
  have hsin := Real.sin_sq_le_sq (x := z.re)
  nlinarith [Real.sin_sq_add_cos_sq z.re, norm_nonneg z]

/-- Off the circle and the puncture the torus is connected. -/
theorem isConnected_compl_finger : IsConnected ({AngleTorus.mk 1 1} ∪ range finger)ᶜ := by
  let e : Circle → Circle := fun u => Circle.exp (-(u : ℂ).re)
  have he : Continuous e := by fun_prop
  let σ : AngleTorus → AngleTorus := fun q => AngleTorus.mk q.1 (q.2 * e q.1)
  have hσ : Continuous σ := continuous_mk AngleTorus.continuous_fst
    (AngleTorus.continuous_snd.mul (he.comp AngleTorus.continuous_fst))
  have e1 : e 1 = (Circle.exp 1)⁻¹ := by rw [← Circle.exp_neg]; simp [e]
  have hh := isConnected_compl_horizontal 1 (AngleTorus.mk 1 (Circle.exp 1)) one_pos
    (by linarith [Real.pi_gt_three]) 1 (one_mul _).symm
  convert hh.image σ hσ.continuousOn using 1
  rw [range_finger]
  ext q
  constructor
  · intro hq
    refine ⟨AngleTorus.mk q.1 (q.2 / e q.1), ?_, Prod.ext rfl (div_mul_cancel q.2 _)⟩
    rintro (h | h)
    · have h1 : q.1 = 1 := congrArg Prod.fst h
      have h2 : q.2 / e q.1 = Circle.exp 1 := congrArg Prod.snd h
      rw [h1, e1, div_inv_eq_mul, mul_eq_right] at h2
      exact hq (Or.inl (Prod.ext h1 h2))
    · exact hq (Or.inr (div_eq_one.1 h))
  · rintro ⟨r, hr, rfl⟩ (h | h)
    · have h1 : r.1 = 1 := congrArg Prod.fst h
      have h2 : r.2 * e r.1 = 1 := congrArg Prod.snd h
      rw [h1, e1, mul_inv_eq_one] at h2
      exact hr (Or.inl (Prod.ext h1 h2))
    · exact hr (Or.inr (mul_eq_right.1 (h : r.2 * e r.1 = e r.1)))

/-- The circle crosses the arcs transversely. -/
theorem finger_transverse (i : Fin (2 * 1)) (s t : Circle) (h : coordinateCircle i s = finger t) :
    ((starRingEnd ℂ) (velocity (coordinateCircle i) s) * velocity finger t).im ≠ 0 := by
  rw [velocity_finger]
  fin_cases i
  · change ((starRingEnd ℂ) (velocity (horizontal 1) s) * _).im ≠ 0
    rw [(velocity_circles 1 s).1]
    have h2 : Circle.exp 0 = Circle.exp (-(t : ℂ).re) := by
      rw [Circle.exp_zero]
      exact congrArg Prod.snd h
    have hre := (Complex.abs_re_le_norm (t : ℂ)).trans_eq (Circle.norm_coe t)
    have e := eq_of_exp_eq h2 (by
      rw [zero_sub, neg_neg]
      linarith [Real.pi_gt_three])
    have hn := Complex.sq_norm (t : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply, neg_eq_zero.1 e.symm] at hn
    intro h0
    have h1 : (t : ℂ).im = 0 := by simpa using h0
    norm_num [h1] at hn
  · change ((starRingEnd ℂ) (velocity (vertical 1) s) * _).im ≠ 0
    rw [(velocity_circles 1 s).2]
    simp

/-- The diagram of genus one with the coordinate circles as arcs and the circle `y = -cos x` as
`β`. -/
noncomputable def fingerTorus : AnalyticBorderedDiagram torusCircle where
  Surface := AngleTorus
  alphaCount := 0
  genus_spec := torus_genus_one
  puncture := AngleTorus.mk 1 1
  endChart := endChart (AngleTorus.mk 1 1)
  endChart_spec := endChart_spec _
  angle := directions
  angle_spec := solidTorus.angle_spec
  beta _ := finger
  alpha i := i.elim0
  arc := coordinateCircle
  circle_spec := ⟨fun _ => ⟨isSmoothEmbedding_finger, finger_disjoint⟩,
    fun i => i.elim0, fun i j h => absurd (Fin.ext (by omega)) h, fun i => i.elim0⟩
  arc_spec := solidTorus.arc_spec
  arc_rays := coordinate_rays
  transverse := ⟨fun i => i.elim0, fun i _ s t h => finger_transverse i s t h⟩
  connected := ⟨coordinate_complement _, by
    rw [iUnion_const]
    exact isConnected_compl_finger⟩

end BorderedFloer.FingerTorus
