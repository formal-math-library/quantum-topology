/-
Tubes of the round circle of space with every framing.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.TubeTwist

/-!
# The round circle with every framing

The exponential tube of the round circle, turned `c` times, has as parallel a curve that can be
pushed, off the circle, to a push-off of a normal field turning `c` times; its linking number with
the circle is `-c`.  The round circle thus serves as an example wherever formulas involve framings.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FoamCat

open KirbyColour.HandledUnknot (unknotTube)

/-- The distance from the axis along the curves from the parallel of the turned tube to a push-off
at distance `δ`. -/
def pushRadius (c : ℤ) (δ u t : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * Real.exp (Real.cos (c * t)) +
    Real.smoothTransition u * (1 + δ * Real.cos (c * t))

/-- The curves from the parallel of the turned tube to a push-off at distance `δ`. -/
def pushPath (c : ℤ) (δ u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[pushRadius c δ u t * Real.cos t, pushRadius c δ u t * Real.sin t,
    ((1 - Real.smoothTransition u) + Real.smoothTransition u * δ) * Real.sin (c * t)]

/-- None of these curves meets the circle. -/
theorem unknotCurve_ne_pushPath {c : ℤ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (u s t : ℝ) :
    Knot.unknotCurve s ≠ pushPath c δ u t := by
  intro h
  have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  simp [Knot.unknotCurve, pushPath] at e0 e1 e2
  have a0 := Real.smoothTransition.nonneg u
  have a1 := Real.smoothTransition.le_one u
  have hz : 0 < (1 - Real.smoothTransition u) + Real.smoothTransition u * δ := by
    nlinarith [mul_nonneg a0 h0.le]
  have hsin : Real.sin (c * t) = 0 := e2.resolve_left hz.ne'
  have hr : pushRadius c δ u t * pushRadius c δ u t = 1 := by
    have := Real.sin_sq_add_cos_sq s
    rw [e0, e1] at this
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [pushRadius] at hr
  have hcos : Real.cos (c * t) * Real.cos (c * t) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((c : ℝ) * t)]
  rcases mul_self_eq_one_iff.1 hcos with hc | hc <;> rw [hc] at hr
  · have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : 1 < (1 - Real.smoothTransition u) * Real.exp 1 +
        Real.smoothTransition u * (1 + δ * 1) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 a1), hz]
    nlinarith
  · have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (1 - Real.smoothTransition u) * Real.exp (-1) +
        Real.smoothTransition u * (1 + δ * -1) < 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 a1), hz]
    have hpos : 0 ≤ (1 - Real.smoothTransition u) * Real.exp (-1) +
        Real.smoothTransition u * (1 + δ * -1) :=
      add_nonneg (mul_nonneg (sub_nonneg.2 a1) (Real.exp_pos (-1)).le)
        (mul_nonneg a0 (by linarith))
    nlinarith [mul_self_lt_mul_self hpos this]

/-- The curves are smooth in both variables. -/
theorem contDiff_pushPath (c : ℤ) (δ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => pushPath c δ p.1 p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (c * p.2) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (c * p.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushRadius c δ p.1 p.2 :=
    ((contDiff_const.sub hs).mul (Real.contDiff_exp.comp hc)).add
      (hs.mul (contDiff_const.add (contDiff_const.mul hc)))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hr.mul (Real.contDiff_cos.comp contDiff_snd)
  · exact hr.mul (Real.contDiff_sin.comp contDiff_snd)
  · exact ((contDiff_const.sub hs).add (hs.mul contDiff_const)).mul hn

/-- The exponential tube turned `c` times has framing `-c`. -/
theorem linkingNumber_corePair_unknotTube_twist (c : ℤ) (i : Fin 1) :
    ((unknotTube.twist fun _ => c).corePair i).linkingNumber 0 1 = -c := by
  have h0 : ((unknotTube.twist fun _ => c).corePair i) 0 = Knot.unknotCurve := funext fun t => by
    rw [Knot.Tube.corePair_zero]; rfl
  obtain ⟨K, hK, hv⟩ := Knot.FramedLink.exists_unknot_twisted c
  obtain ⟨ε₀, hε₀, h⟩ := Knot.FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot c hK hv
  set δ : ℝ := min ε₀ (1 / 2)
  have hδ : 0 < δ := lt_min hε₀ (by norm_num)
  have hδ' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h1 : ((unknotTube.twist fun _ => c).corePair i) 1 = pushPath c δ 0 := funext fun t => by
    rw [Knot.Tube.corePair_one]
    show Knot.ExpTube.tubeFun (t, Complex.exp (c * (t : ℂ) * Complex.I) * 1) = _
    rw [mul_one, show (c : ℂ) * (t : ℂ) = (((c : ℝ) * t : ℝ) : ℂ) by push_cast; rfl]
    simp only [Knot.ExpTube.tubeFun, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp [pushPath, pushRadius]
  have hp : (K.pushoff 0 δ : ℝ → EuclideanSpace ℝ (Fin 3)) = pushPath c δ 1 := funext fun t => by
    show K.toFun 0 t + δ • K.framing 0 t = _
    rw [hv, show K.toFun 0 = Knot.unknot 0 by rw [hK]]
    ext j
    fin_cases j <;>
      simp [Knot.unknot, Knot.Link.ofContDiff, Knot.unknotCurve, pushPath, pushRadius] <;> ring
  have hd := h δ hδ (min_le_left _ _)
  rw [hp, show K.toFun 0 = Knot.unknot 0 by rw [hK]] at hd
  have hper : ∀ u, Function.Periodic (pushPath c δ u) (2 * Real.pi) := fun u t => by
    have hc : Real.cos (c * (t + 2 * Real.pi)) = Real.cos (c * t) := by
      rw [mul_add, Real.cos_add_int_mul_two_pi]
    have hs : Real.sin (c * (t + 2 * Real.pi)) = Real.sin (c * t) := by
      rw [mul_add, Real.sin_add_int_mul_two_pi]
    simp [pushPath, pushRadius, hc, hs]
  rw [Knot.Link.linkingNumber_of_ne _ zero_ne_one, h0, h1,
    Knot.linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => Knot.unknotCurve s)
      (g₂ := fun u t => pushPath c δ u t)
      ((Knot.contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out)
      ((contDiff_pushPath c δ).of_le ENat.LEInfty.out) (fun _ => Knot.periodic_unknotCurve)
      hper (unknotCurve_ne_pushPath hδ hδ') 0 1,
    show Knot.unknotCurve = Knot.unknot 0 from rfl, hd,
    mul_div_cancel_left₀ _ (by positivity), round_intCast]

/-- The round circle has a tube of every framing. -/
theorem exists_tube_unknot_linkingNumber (f : ℤ) :
    ∃ T : Knot.Tube Knot.unknot, (T.corePair 0).linkingNumber 0 1 = f :=
  ⟨unknotTube.twist fun _ => -f,
    (linkingNumber_corePair_unknotTube_twist (-f) 0).trans (neg_neg f)⟩

end FoamCat

end
