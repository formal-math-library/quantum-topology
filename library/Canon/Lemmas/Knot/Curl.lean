/-
A diagram of the unknot with one crossing.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SegmentIsotopy

/-!
# The curl: a one-crossing diagram of the unknot

The curve `t ↦ (cos t, sin 2t, sin t)` is a knot in `ℝ³` isotopic to the unknot (the segment to the
plane circle consists of knots), and its vertical projection, the figure eight
`t ↦ (cos t, sin 2t)`, has exactly one double point.  So the unknot has a plane diagram with one
crossing.

## Main definitions and results

* `Knot.curl`: the knot `t ↦ (cos t, sin 2t, sin t)`; `Knot.curl_isotopic_unknot`.
* `Knot.curlDiagram`: its plane diagram; `Knot.curlDiagram_isDiagramOf_unknot` and
  `Knot.crossingNumber_curlDiagram`: it is a diagram of the unknot with exactly one crossing.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The curl curve `t ↦ (cos t, sin 2t, sin t)`. -/
def curlCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t, Real.sin (2 * t), Real.sin t]

/-- The curl curve is smooth. -/
theorem contDiff_curlCurve : ContDiff ℝ ∞ curlCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin

/-- The curl curve has period `2π`. -/
theorem periodic_curlCurve : Function.Periodic curlCurve (2 * Real.pi) := by
  intro t
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [curlCurve, h2, Real.cos_add_two_pi, Real.sin_add_two_pi,
    Real.sin_add_nat_mul_two_pi]

/-- The velocity of the curl curve at `t` is `(-sin t, 2 cos 2t, cos t)`. -/
theorem hasDerivAt_curlCurve (t : ℝ) : HasDerivAt curlCurve
    (!₂[-Real.sin t, 2 * Real.cos (2 * t), Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact hasDerivAt_sin_mul 2 t
  · exact Real.hasDerivAt_sin t

/-- The velocity of the curl curve vanishes nowhere. -/
theorem deriv_curlCurve_ne_zero (t : ℝ) : deriv curlCurve t ≠ 0 := by
  rw [(hasDerivAt_curlCurve t).deriv]
  intro h
  have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 2
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The curl curve is injective modulo its period. -/
theorem curlCurve_injective {s t : ℝ} (h : curlCurve s = curlCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h2 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h2

/-- The curl: the parametrized knot `t ↦ (cos t, sin 2t, sin t)` in `ℝ³`. -/
def curl : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => curlCurve) (fun _ => contDiff_curlCurve)
    (fun _ => periodic_curlCurve) (fun _ => deriv_curlCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curlCurve_injective h⟩)

/-- The points of the curl. -/
theorem curl_apply (i : Fin 1) (t : ℝ) : curl i t = curlCurve t := rfl

/-- The curl is isotopic to the unknot: every point of the segment from the curl to the plane
circle is a knot. -/
theorem curl_isotopic_unknot : curl.IsotopicB unknot := by
  have unknot_apply : ∀ (i : Fin 1) (t : ℝ), unknot i t = unknotCurve t := fun _ _ => rfl
  refine Link.isotopic_of_segment curl unknot ?_ ?_
  · intro a ha i t h
    have hc : deriv (curl i) t = !₂[-Real.sin t, 2 * Real.cos (2 * t), Real.cos t] :=
      (hasDerivAt_curlCurve t).deriv
    have hu : deriv (unknot i) t = !₂[-Real.sin t, Real.cos t, 0] :=
      (hasDerivAt_unknotCurve t).deriv
    rw [hc, hu] at h
    have h0 : (1 - a) * -Real.sin t + a * -Real.sin t = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 - a) * (2 * Real.cos (2 * t)) + a * Real.cos t = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (1 - a) * Real.cos t + a * 0 = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 2
    have hs : Real.sin t = 0 := by linarith
    have hcos : Real.cos t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have hcos0 : Real.cos t ≠ 0 := by
      intro h0'
      rw [h0'] at hcos
      norm_num at hcos
    have ha1 : 1 - a = 0 := by
      rcases mul_eq_zero.1 (by linarith : (1 - a) * Real.cos t = 0) with h' | h'
      · exact h'
      · exact absurd h' hcos0
    have : a * Real.cos t = 0 := by rw [ha1] at h1; linarith
    have ha : a = 1 := by linarith
    rw [ha] at this
    exact hcos0 (by linarith)
  · intro a ha i j s t h
    refine ⟨Subsingleton.elim i j, ?_⟩
    rw [curl_apply, curl_apply, unknot_apply, unknot_apply] at h
    have h0 : (1 - a) * Real.cos s + a * Real.cos s = (1 - a) * Real.cos t + a * Real.cos t := by
      simpa [curlCurve, unknotCurve] using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 - a) * Real.sin (2 * s) + a * Real.sin s =
        (1 - a) * Real.sin (2 * t) + a * Real.sin t := by
      simpa [curlCurve, unknotCurve] using congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (1 - a) * Real.sin s + a * 0 = (1 - a) * Real.sin t + a * 0 := by
      simpa [curlCurve, unknotCurve] using congrFun (congrArg WithLp.ofLp h) 2
    have hc : Real.cos s = Real.cos t := by linarith
    have hs : Real.sin s = Real.sin t := by
      by_cases ha1 : 1 - a = 0
      · have ha' : a = 1 := by linarith
        rw [ha1, ha'] at h1
        linarith
      · have : (1 - a) * (Real.sin s - Real.sin t) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' ha1
        · linarith
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs

/-- The planar part of the velocity of the curl. -/
theorem vertProj_deriv_curl (i : Fin 1) (t : ℝ) :
    Diagram.vertProj (deriv (curl i) t) = !₂[-Real.sin t, 2 * Real.cos (2 * t)] := by
  have hc : deriv (curl i) t = !₂[-Real.sin t, 2 * Real.cos (2 * t), Real.cos t] :=
    (hasDerivAt_curlCurve t).deriv
  rw [hc]
  simp [Diagram.vertProj]

/-- The vertical projection of the curl is the figure eight `t ↦ (cos t, sin 2t)`. -/
theorem vertProj_curl (i : Fin 1) (t : ℝ) :
    Diagram.vertProj (curl i t) = !₂[Real.cos t, Real.sin (2 * t)] := by
  simp [Diagram.vertProj, curl_apply, curlCurve]

/-- Two distinct points of the circle with the same image on the figure eight: both are zeros of
the cosine, with opposite sines. -/
theorem curl_double_point {i j : Fin 1} {s t : ℝ}
    (h : Diagram.vertProj (curl i s) = Diagram.vertProj (curl j t))
    (hne : ¬ Diagram.SameParam i j s t) :
    Real.cos s = 0 ∧ Real.cos t = 0 ∧ Real.sin t = -Real.sin s := by
  rw [vertProj_curl, vertProj_curl] at h
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin (2 * s) = Real.sin (2 * t) := congrFun (congrArg WithLp.ofLp h) 1
  have hsin : Real.sin s ≠ Real.sin t := fun hs =>
    hne ⟨Subsingleton.elim i j, exists_int_sub_eq_of_cos_eq_of_sin_eq h0 hs⟩
  have hsq : Real.sin s ^ 2 = Real.sin t ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq s
    have e2 := Real.sin_sq_add_cos_sq t
    rw [h0] at e1
    linarith
  have hneg : Real.sin t = -Real.sin s := by
    have : (Real.sin s - Real.sin t) * (Real.sin s + Real.sin t) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by linarith) hsin
    · linarith
  have hs0 : Real.sin s ≠ 0 := by
    intro h'
    apply hsin
    rw [hneg, h']
    simp
  rw [Real.sin_two_mul, Real.sin_two_mul, hneg, ← h0] at h1
  have hcs : Real.sin s * Real.cos s = 0 := by linarith
  have hc : Real.cos s = 0 := (mul_eq_zero.1 hcs).resolve_left hs0
  exact ⟨hc, h0 ▸ hc, hneg⟩

/-- The diagram of the curl: the figure eight with its one crossing. -/
def curlDiagram : Diagram.PlaneDiagram 1 :=
  Diagram.PlaneDiagram.ofLink curl
    (fun i t => by
      rw [vertProj_deriv_curl]
      intro h
      have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : 2 * Real.cos (2 * t) = 0 := congrFun (congrArg WithLp.ofLp h) 1
      rw [Real.cos_two_mul] at h1
      nlinarith [Real.sin_sq_add_cos_sq t])
    (fun i j s t h hne => by
      obtain ⟨hs, ht, hst⟩ := curl_double_point h hne
      rw [vertProj_deriv_curl, vertProj_deriv_curl, LinearIndependent.pair_iff]
      intro a b hab
      have h0 : a * -Real.sin s + b * -Real.sin t = 0 := by
        simpa using congrFun (congrArg WithLp.ofLp hab) 0
      have h1 : a * (2 * Real.cos (2 * s)) + b * (2 * Real.cos (2 * t)) = 0 := by
        simpa using congrFun (congrArg WithLp.ofLp hab) 1
      rw [Real.cos_two_mul, Real.cos_two_mul, hs, ht] at h1
      rw [hst] at h0
      have hs1 : Real.sin s ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq s]
      have hs0 : Real.sin s ≠ 0 := by
        intro h'
        rw [h'] at hs1
        norm_num at hs1
      have hab' : (b - a) * Real.sin s = 0 := by linarith
      have hba : b - a = 0 := (mul_eq_zero.1 hab').resolve_right hs0
      constructor <;> linarith)
    (fun i j k s t u h h' => by
      by_contra hcon
      have h1 : ¬ Diagram.SameParam i j s t := fun hc => hcon (Or.inl hc)
      have h2 : ¬ Diagram.SameParam j k t u := fun hc => hcon (Or.inr (Or.inl hc))
      have h3 : ¬ Diagram.SameParam i k s u := fun hc => hcon (Or.inr (Or.inr hc))
      obtain ⟨hs, ht, hst⟩ := curl_double_point h h1
      obtain ⟨_, hu, htu⟩ := curl_double_point h' h2
      exact h3 ⟨Subsingleton.elim i k,
        exists_int_sub_eq_of_cos_eq_of_sin_eq (hs.trans hu.symm) (by rw [htu, hst, neg_neg])⟩)

/-- The figure eight is a diagram of the unknot. -/
theorem curlDiagram_isDiagramOf_unknot : curlDiagram.IsDiagramOf unknot := by
  obtain ⟨L', h1, h2⟩ := Diagram.PlaneDiagram.isDiagramOf_ofLink curl _ _ _
  exact ⟨L', curl_isotopic_unknot.symm.trans h1, h2⟩

/-- The only crossing of the figure eight is the origin. -/
theorem crossings_curlDiagram : curlDiagram.crossings = {0} := by
  ext p
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    have h1' : Diagram.vertProj (curl i s) = p := h1
    have h2' : Diagram.vertProj (curl j t) = p := h2
    obtain ⟨hs, _, _⟩ := curl_double_point (h1'.trans h2'.symm) hne
    rw [← h1', vertProj_curl, Real.sin_two_mul, hs]
    ext k
    fin_cases k <;> simp
  · rintro rfl
    refine ⟨0, 0, Real.pi / 2, -(Real.pi / 2), ?_, ?_, ?_⟩
    · show Diagram.vertProj (curl 0 (Real.pi / 2)) = 0
      rw [vertProj_curl]
      have : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [this, Real.cos_pi_div_two, Real.sin_pi]
      ext k
      fin_cases k <;> simp
    · show Diagram.vertProj (curl 0 (-(Real.pi / 2))) = 0
      rw [vertProj_curl]
      have : 2 * (-(Real.pi / 2)) = -Real.pi := by ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi]
      ext k
      fin_cases k <;> simp
    · rintro ⟨_, k, hk⟩
      have hpi : Real.pi = k * (2 * Real.pi) := by linarith
      have h1 : (1 : ℝ) = 2 * k := by
        have := Real.pi_pos
        have h' : Real.pi * 1 = Real.pi * (2 * k) := by linarith
        exact mul_left_cancel₀ this.ne' h'
      have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
      omega

/-- The figure eight has exactly one crossing. -/
theorem crossingNumber_curlDiagram : curlDiagram.crossingNumber = 1 := by
  rw [Diagram.PlaneDiagram.crossingNumber, crossings_curlDiagram, Set.ncard_singleton]

/-- The unknot has a plane diagram with exactly one crossing. -/
theorem exists_isDiagramOf_unknot_crossingNumber_eq_one :
    ∃ D : Diagram.PlaneDiagram 1, D.IsDiagramOf unknot ∧ D.crossingNumber = 1 :=
  ⟨curlDiagram, curlDiagram_isDiagramOf_unknot, crossingNumber_curlDiagram⟩

end Knot
