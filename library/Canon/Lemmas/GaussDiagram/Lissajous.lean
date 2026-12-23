/-
A knot diagram with two crossings whose Gauss diagram changes when the circle is reversed.
-/
import Canon.GaussDiagram.Basic
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Lemmas.Knot.StandardCurves

/-!
# A Lissajous knot diagram with two crossings  The curve `t ↦ (sin t, cos 3t, sin 2t)` is a knot in `ℝ³` whose
vertical projection `t ↦ (sin t, cos 3t)` has exactly two double points.  Along the circle
`[0, 2π)` the four parameters over them are `π/6`, `5π/6`, `7π/6`, `11π/6`; the first crossing is
the pair `π/6`, `5π/6`, the second one the pair `7π/6`, `11π/6`, in both the first parameter lies on
the upper branch, and both crossings are negative.  So the Gauss diagram of this plane diagram has
the cyclic word *tail 0, head 0, tail 1, head 1*, which is not the word read backwards, whatever
the numbering of the arrows: the diagram tells the direction of the circle.

## Main definitions and results

* `Knot.lissajous`, `Knot.lissajousDiagram`: the knot and its plane diagram.
* `Knot.lissajousDiagram_cross_iff`: the pairs (upper parameter, lower parameter) of its crossings.
* `Knot.lissajousDiagram_cross_iff_of_mem_Ico`: those with parameters in `[0, 2π)`.
* `Knot.localWrithe_lissajousDiagram`: both crossings are negative.
* `GaussDiagramB.rel_or_rel_of_cycle_eq`: in a list for the cyclic word `x₀ y₀ x₁ y₁`, the entry
  `x₀` comes before `y₀` or the entry `x₁` comes before `y₁`.
* `Diagram.Example.kinkPlane_cross_iff_of_mem_Ico`, `Diagram.Example.localWrithe_kinkPlane_zero`:
  the same facts for the figure-eight curve with one crossing.
-/

open scoped Manifold ContDiff

noncomputable section

namespace GaussDiagramB

/-- In every list that represents the cyclic word `x₀ y₀ x₁ y₁`, the entry `x₀` comes before `y₀`
or the entry `x₁` comes before `y₁`: a relation that holds between each entry of the list and all
later ones holds for one of these two pairs. -/
theorem rel_or_rel_of_cycle_eq {α : Type*} {x₀ y₀ x₁ y₁ : α} {l : List α} {R : α → α → Prop}
    (hc : (↑[x₀, y₀, x₁, y₁] : Cycle α) = (l : Cycle α)) (hl : l.Pairwise R) :
    R x₀ y₀ ∨ R x₁ y₁ := by
  have hr : [x₀, y₀, x₁, y₁] ~r l := Cycle.coe_eq_coe.1 hc
  rw [List.isRotated_iff_mem_map_range] at hr
  simp only [List.length_cons, List.length_nil, List.mem_map, List.mem_range] at hr
  obtain ⟨k, hk, rfl⟩ := hr
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl
  · change List.Pairwise R [x₀, y₀, x₁, y₁] at hl
    exact Or.inl ((List.pairwise_cons.1 hl).1 _ (by simp))
  · change List.Pairwise R [y₀, x₁, y₁, x₀] at hl
    exact Or.inr ((List.pairwise_cons.1 (List.pairwise_cons.1 hl).2).1 _ (by simp))
  · change List.Pairwise R [x₁, y₁, x₀, y₀] at hl
    exact Or.inr ((List.pairwise_cons.1 hl).1 _ (by simp))
  · change List.Pairwise R [y₁, x₀, y₀, x₁] at hl
    exact Or.inl ((List.pairwise_cons.1 (List.pairwise_cons.1 hl).2).1 _ (by simp))
  · rw [show [x₀, y₀, x₁, y₁].rotate 4 = [x₀, y₀, x₁, y₁] from List.rotate_length _] at hl
    exact Or.inl ((List.pairwise_cons.1 hl).1 _ (by simp))

/-- On one circle every arrow end lies in every list that represents the cyclic word. -/
theorem mem_of_circle_eq (G : GaussDiagramB 1) {l : List (Fin G.arrows × Bool)}
    (hc : G.circle 0 = (l : Cycle (Fin G.arrows × Bool))) (e : Fin G.arrows × Bool) : e ∈ l := by
  obtain ⟨k, hk⟩ := G.mem_iff e
  have h := (hk 0).2 (Subsingleton.elim _ _)
  rwa [hc, Cycle.mem_coe_iff] at h

end GaussDiagramB

namespace Knot

/-- The Lissajous curve `t ↦ (sin t, cos 3t, sin 2t)`. -/
def lissajousCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.cos (3 * t), Real.sin (2 * t)]

/-- The Lissajous curve is smooth. -/
theorem contDiff_lissajousCurve : ContDiff ℝ ∞ lissajousCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The Lissajous curve has period `2π`. -/
theorem periodic_lissajousCurve : Function.Periodic lissajousCurve (2 * Real.pi) := by
  intro t
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [lissajousCurve, h2, h3, Real.sin_add_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi]

/-- The velocity of the Lissajous curve at `t` is `(cos t, -3 sin 3t, 2 cos 2t)`. -/
theorem hasDerivAt_lissajousCurve (t : ℝ) : HasDerivAt lissajousCurve
    (!₂[Real.cos t, -(3 * Real.sin (3 * t)), 2 * Real.cos (2 * t)] : EuclideanSpace ℝ (Fin 3))
    t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_cos_mul 3 t
  · exact hasDerivAt_sin_mul 2 t

/-- Two parameters that are not the same point of the circle and have the same image on the plane
curve `t ↦ (sin t, cos 3t)`: their cosines are opposite, with square `3/4`. -/
theorem lissajous_double_point {s t : ℝ} (h0 : Real.sin s = Real.sin t)
    (h1 : Real.cos (3 * s) = Real.cos (3 * t)) (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Real.cos s ^ 2 = 3 / 4 ∧ Real.cos t = -Real.cos s := by
  have hcne : Real.cos s ≠ Real.cos t := fun hc =>
    hne (exists_int_sub_eq_of_cos_eq_of_sin_eq hc h0)
  have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq s
    have e2 := Real.sin_sq_add_cos_sq t
    rw [h0] at e1
    linarith
  have hneg : Real.cos t = -Real.cos s := by
    have : (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by linarith) hcne
    · linarith
  have hc0 : Real.cos s ≠ 0 := by
    intro h'
    apply hcne
    rw [hneg, h']
    simp
  rw [Real.cos_three_mul, Real.cos_three_mul, hneg] at h1
  have h3 : Real.cos s * (4 * Real.cos s ^ 2 - 3) = 0 := by ring_nf; ring_nf at h1; linarith
  have h4 : 4 * Real.cos s ^ 2 - 3 = 0 := (mul_eq_zero.1 h3).resolve_left hc0
  exact ⟨by linarith, hneg⟩

/-- The velocity of the Lissajous curve vanishes nowhere. -/
theorem deriv_lissajousCurve_ne_zero (t : ℝ) : deriv lissajousCurve t ≠ 0 := by
  rw [(hasDerivAt_lissajousCurve t).deriv]
  intro h
  have h0 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : -(3 * Real.sin (3 * t)) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  rw [Real.sin_three_mul] at h1
  have hs : Real.sin t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have h2 : Real.sin t * (3 - 4 * Real.sin t ^ 2) = 0 := by ring_nf; ring_nf at h1; linarith
  rw [hs] at h2
  have h3 : Real.sin t = 0 := by linarith
  rw [h3] at hs
  norm_num at hs

/-- The Lissajous curve is injective modulo its period. -/
theorem lissajousCurve_injective {s t : ℝ} (h : lissajousCurve s = lissajousCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.cos (3 * s) = Real.cos (3 * t) := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : Real.sin (2 * s) = Real.sin (2 * t) := congrFun (congrArg WithLp.ofLp h) 2
  by_contra hne
  obtain ⟨hsq, hneg⟩ := lissajous_double_point h0 h1 hne
  rw [Real.sin_two_mul, Real.sin_two_mul, hneg, ← h0] at h2
  have h3 : Real.sin s * Real.cos s = 0 := by linarith
  have hc0 : Real.cos s ≠ 0 := by
    intro h'
    rw [h'] at hsq
    norm_num at hsq
  have hs0 : Real.sin s = 0 := (mul_eq_zero.1 h3).resolve_right hc0
  have := Real.sin_sq_add_cos_sq s
  rw [hs0, hsq] at this
  norm_num at this

/-- The Lissajous knot: the parametrized knot `t ↦ (sin t, cos 3t, sin 2t)` in `ℝ³`. -/
def lissajous : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => lissajousCurve) (fun _ => contDiff_lissajousCurve)
    (fun _ => periodic_lissajousCurve) (fun _ => deriv_lissajousCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, lissajousCurve_injective h⟩)

/-- The points of the Lissajous knot. -/
theorem lissajous_apply (i : Fin 1) (t : ℝ) : lissajous i t = lissajousCurve t := rfl

/-- The planar part of the velocity of the Lissajous knot. -/
theorem vertProj_deriv_lissajous (i : Fin 1) (t : ℝ) :
    Diagram.vertProj (deriv (lissajous i) t) = !₂[Real.cos t, -(3 * Real.sin (3 * t))] := by
  have hc : deriv (lissajous i) t =
      !₂[Real.cos t, -(3 * Real.sin (3 * t)), 2 * Real.cos (2 * t)] :=
    (hasDerivAt_lissajousCurve t).deriv
  rw [hc]
  simp [Diagram.vertProj]

/-- The vertical projection of the Lissajous knot is the plane curve `t ↦ (sin t, cos 3t)`. -/
theorem vertProj_lissajous (i : Fin 1) (t : ℝ) :
    Diagram.vertProj (lissajous i t) = !₂[Real.sin t, Real.cos (3 * t)] := by
  simp [Diagram.vertProj, lissajous_apply, lissajousCurve]

/-- Two points of the plane curve `t ↦ (sin t, cos 3t)` are equal exactly if the sines and the
cosines of the triple angles agree. -/
theorem vertProj_lissajous_eq_iff (i j : Fin 1) (s t : ℝ) :
    Diagram.vertProj (lissajous i s) = Diagram.vertProj (lissajous j t) ↔
      Real.sin s = Real.sin t ∧ Real.cos (3 * s) = Real.cos (3 * t) := by
  rw [vertProj_lissajous, vertProj_lissajous]
  constructor
  · intro h
    exact ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1]

/-- A double point of the projection of the Lissajous knot, in terms of the two parameters. -/
theorem lissajous_double_point' {i j : Fin 1} {s t : ℝ}
    (h : Diagram.vertProj (lissajous i s) = Diagram.vertProj (lissajous j t))
    (hne : ¬ Diagram.SameParam i j s t) :
    Real.cos s ^ 2 = 3 / 4 ∧ Real.cos t = -Real.cos s ∧ Real.sin t = Real.sin s := by
  obtain ⟨h0, h1⟩ := (vertProj_lissajous_eq_iff i j s t).1 h
  obtain ⟨hsq, hneg⟩ := lissajous_double_point h0 h1
    fun hk => hne ⟨Subsingleton.elim i j, hk⟩
  exact ⟨hsq, hneg, h0.symm⟩

/-- At a parameter of a double point, `sin 3s = 2 sin s`. -/
theorem sin_three_mul_of_cos_sq {s : ℝ} (h : Real.cos s ^ 2 = 3 / 4) :
    Real.sin (3 * s) = 2 * Real.sin s := by
  have hs : Real.sin s ^ 2 = 1 / 4 := by nlinarith [Real.sin_sq_add_cos_sq s]
  rw [Real.sin_three_mul]
  have : Real.sin s ^ 3 = Real.sin s * Real.sin s ^ 2 := by ring
  rw [this, hs]
  ring

/-- At a parameter of a double point, `cos 3s = 0`. -/
theorem cos_three_mul_of_cos_sq {s : ℝ} (h : Real.cos s ^ 2 = 3 / 4) :
    Real.cos (3 * s) = 0 := by
  rw [Real.cos_three_mul]
  have : Real.cos s ^ 3 = Real.cos s * Real.cos s ^ 2 := by ring
  rw [this, h]
  ring

/-- The determinant of the planar velocities at the two parameters of a double point of the
projection of the Lissajous knot. -/
theorem planeDet_vertProj_deriv_lissajous {i j : Fin 1} {s t : ℝ}
    (hsq : Real.cos s ^ 2 = 3 / 4) (hneg : Real.cos t = -Real.cos s)
    (hsin : Real.sin t = Real.sin s) :
    Diagram.planeDet (Diagram.vertProj (deriv (lissajous i) s))
      (Diagram.vertProj (deriv (lissajous j) t)) = -12 * (Real.sin s * Real.cos s) := by
  have hsq' : Real.cos t ^ 2 = 3 / 4 := by rw [hneg]; linarith [hsq, neg_sq (Real.cos s)]
  rw [vertProj_deriv_lissajous, vertProj_deriv_lissajous]
  have hd : Diagram.planeDet (!₂[Real.cos s, -(3 * Real.sin (3 * s))] : EuclideanSpace ℝ (Fin 2))
      !₂[Real.cos t, -(3 * Real.sin (3 * t))] =
      Real.cos s * -(3 * Real.sin (3 * t)) - -(3 * Real.sin (3 * s)) * Real.cos t := rfl
  rw [hd, sin_three_mul_of_cos_sq hsq, sin_three_mul_of_cos_sq hsq', hneg, hsin]
  ring

/-- At a parameter of a double point neither the sine nor the cosine vanishes. -/
theorem sin_mul_cos_ne_zero_of_cos_sq {s : ℝ} (hsq : Real.cos s ^ 2 = 3 / 4) :
    Real.sin s * Real.cos s ≠ 0 := by
  intro h1
  have hc0 : Real.cos s ≠ 0 := by
    intro h'
    rw [h'] at hsq
    norm_num at hsq
  have hs0 : Real.sin s = 0 := (mul_eq_zero.1 h1).resolve_right hc0
  have := Real.sin_sq_add_cos_sq s
  rw [hs0, hsq] at this
  norm_num at this

/-- The diagram of the Lissajous knot: the plane curve `t ↦ (sin t, cos 3t)` with its two
crossings. -/
def lissajousDiagram : Diagram.PlaneDiagram 1 :=
  Diagram.PlaneDiagram.ofLink lissajous
    (fun i t => by
      rw [vertProj_deriv_lissajous]
      intro h
      have h0 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : -(3 * Real.sin (3 * t)) = 0 := congrFun (congrArg WithLp.ofLp h) 1
      rw [Real.sin_three_mul] at h1
      have hs : Real.sin t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
      have h2 : Real.sin t * (3 - 4 * Real.sin t ^ 2) = 0 := by ring_nf; ring_nf at h1; linarith
      rw [hs] at h2
      have h3 : Real.sin t = 0 := by linarith
      rw [h3] at hs
      norm_num at hs)
    (fun i j s t h hne => by
      obtain ⟨hsq, hneg, hsin⟩ := lissajous_double_point' h hne
      apply Diagram.linearIndependent_of_planeDet_ne_zero
      rw [planeDet_vertProj_deriv_lissajous hsq hneg hsin]
      exact mul_ne_zero (by norm_num) (sin_mul_cos_ne_zero_of_cos_sq hsq))
    (fun i j k s t u h h' => by
      by_contra hcon
      have h1 : ¬ Diagram.SameParam i j s t := fun hc => hcon (Or.inl hc)
      have h2 : ¬ Diagram.SameParam j k t u := fun hc => hcon (Or.inr (Or.inl hc))
      have h3 : ¬ Diagram.SameParam i k s u := fun hc => hcon (Or.inr (Or.inr hc))
      obtain ⟨-, hst, hst'⟩ := lissajous_double_point' h h1
      obtain ⟨-, htu, htu'⟩ := lissajous_double_point' h' h2
      exact h3 ⟨Subsingleton.elim i k,
        exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [htu, hst, neg_neg]) (by rw [htu', hst'])⟩)

/-- The points of the Lissajous diagram. -/
theorem lissajousDiagram_apply (i : Fin 1) (t : ℝ) :
    lissajousDiagram i t = !₂[Real.sin t, Real.cos (3 * t)] :=
  vertProj_lissajous i t

/-- The overcrossing parameters of the Lissajous diagram: the parameters of double points at which
`sin s * cos s`, half the height `sin 2s`, is positive. -/
theorem lissajousDiagram_isOver_iff (i : Fin 1) (s : ℝ) :
    lissajousDiagram.IsOver i s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s := by
  unfold lissajousDiagram
  rw [Diagram.PlaneDiagram.isOver_ofLink_iff]
  constructor
  · rintro ⟨j, t, h, hne, hlt⟩
    obtain ⟨hsq, hneg, hsin⟩ := lissajous_double_point' h hne
    refine ⟨hsq, ?_⟩
    have e1 : lissajous j t 2 = Real.sin (2 * t) := rfl
    have e2 : lissajous i s 2 = Real.sin (2 * s) := rfl
    rw [e1, e2, Real.sin_two_mul, Real.sin_two_mul, hneg, hsin] at hlt
    linarith
  · rintro ⟨hsq, hpos⟩
    have hsq' : Real.cos (Real.pi - s) ^ 2 = 3 / 4 := by
      rw [Real.cos_pi_sub]
      linarith [hsq, neg_sq (Real.cos s)]
    refine ⟨i, Real.pi - s, ?_, ?_, ?_⟩
    · rw [vertProj_lissajous_eq_iff]
      exact ⟨(Real.sin_pi_sub s).symm,
        by rw [cos_three_mul_of_cos_sq hsq, cos_three_mul_of_cos_sq hsq']⟩
    · rintro ⟨-, k, hk⟩
      have hs : s = Real.pi - s + k * (2 * Real.pi) := by linarith
      have hc : Real.cos s = -Real.cos s := by
        conv_lhs => rw [hs, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
      have hc0 : Real.cos s = 0 := by linarith
      rw [hc0] at hsq
      norm_num at hsq
    · have e1 : lissajous i (Real.pi - s) 2 = Real.sin (2 * (Real.pi - s)) := rfl
      have e2 : lissajous i s 2 = Real.sin (2 * s) := rfl
      rw [e1, e2, Real.sin_two_mul, Real.sin_two_mul, Real.sin_pi_sub, Real.cos_pi_sub]
      linarith

/-- The crossings of the Lissajous diagram, each given by the parameter `s` of its upper branch
and the parameter `t` of its lower branch. -/
theorem lissajousDiagram_cross_iff (i j : Fin 1) (s t : ℝ) :
    (lissajousDiagram i s = lissajousDiagram j t ∧ lissajousDiagram.IsOver i s ∧
        ¬ lissajousDiagram.IsOver j t) ↔
      Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s ∧ Real.sin t = Real.sin s ∧
        Real.cos t = -Real.cos s := by
  constructor
  · rintro ⟨h, ho, hu⟩
    have hne : ¬ Diagram.SameParam i j s t := lissajousDiagram.not_sameParam_of_over ho hu
    obtain ⟨hsq, hneg, hsin⟩ := lissajous_double_point' h hne
    exact ⟨hsq, ((lissajousDiagram_isOver_iff i s).1 ho).2, hsin, hneg⟩
  · rintro ⟨hsq, hpos, hsin, hneg⟩
    have hsq' : Real.cos t ^ 2 = 3 / 4 := by rw [hneg]; linarith [hsq, neg_sq (Real.cos s)]
    refine ⟨?_, (lissajousDiagram_isOver_iff i s).2 ⟨hsq, hpos⟩, ?_⟩
    · exact (vertProj_lissajous_eq_iff i j s t).2
        ⟨hsin.symm, by rw [cos_three_mul_of_cos_sq hsq, cos_three_mul_of_cos_sq hsq']⟩
    · rw [lissajousDiagram_isOver_iff]
      rintro ⟨-, h⟩
      rw [hsin, hneg] at h
      linarith

/-- Moving both parameters of a crossing of the Lissajous diagram once around the circle gives the
same crossing. -/
theorem lissajousDiagram_cross_add_two_pi {i j : Fin 1} {s t : ℝ}
    (h : lissajousDiagram i s = lissajousDiagram j t ∧ lissajousDiagram.IsOver i s ∧
      ¬ lissajousDiagram.IsOver j t) :
    lissajousDiagram i (s + 2 * Real.pi) = lissajousDiagram j (t + 2 * Real.pi) ∧
      lissajousDiagram.IsOver i (s + 2 * Real.pi) ∧
        ¬ lissajousDiagram.IsOver j (t + 2 * Real.pi) := by
  rw [lissajousDiagram_cross_iff] at h ⊢
  simpa only [Real.sin_add_two_pi, Real.cos_add_two_pi] using h

/-- A parameter in `[0, 2π)` is determined by its sine and its cosine. -/
theorem eq_of_sin_eq_of_cos_eq_of_mem_Ico {s t : ℝ} (hs : s ∈ Set.Ico 0 (2 * Real.pi))
    (ht : t ∈ Set.Ico 0 (2 * Real.pi)) (hsin : Real.sin s = Real.sin t)
    (hcos : Real.cos s = Real.cos t) : s = t :=
  (Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Ico (n := 1) (i := 0) (j := 0)
    ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin⟩ hs ht).2

/-- The crossings of the Lissajous diagram with parameters in `[0, 2π)`: the upper branch at
`π/6` over the lower branch at `5π/6`, and the upper branch at `7π/6` over the lower branch at
`11π/6`. -/
theorem lissajousDiagram_cross_iff_of_mem_Ico {i j : Fin 1} {s t : ℝ}
    (hs : s ∈ Set.Ico 0 (2 * Real.pi)) (ht : t ∈ Set.Ico 0 (2 * Real.pi)) :
    (lissajousDiagram i s = lissajousDiagram j t ∧ lissajousDiagram.IsOver i s ∧
        ¬ lissajousDiagram.IsOver j t) ↔
      (s = Real.pi / 6 ∧ t = 5 * Real.pi / 6) ∨
        (s = 7 * Real.pi / 6 ∧ t = 11 * Real.pi / 6) := by
  have hpi := Real.pi_pos
  have hc6 := Real.sq_cos_pi_div_six
  have hs6 := Real.sin_pi_div_six
  have hc6pos : 0 < Real.cos (Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e5 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  have e7 : 7 * Real.pi / 6 = Real.pi / 6 + Real.pi := by ring
  have e11 : 11 * Real.pi / 6 = 2 * Real.pi - Real.pi / 6 := by ring
  rw [lissajousDiagram_cross_iff]
  constructor
  · rintro ⟨hsq, hpos, hsin, hneg⟩
    have hsin2 : Real.sin s ^ 2 = 1 / 4 := by nlinarith [Real.sin_sq_add_cos_sq s]
    have h1 : (Real.cos s - Real.cos (Real.pi / 6)) * (Real.cos s + Real.cos (Real.pi / 6)) =
        0 := by
      have e : (Real.cos s - Real.cos (Real.pi / 6)) * (Real.cos s + Real.cos (Real.pi / 6)) =
          Real.cos s ^ 2 - Real.cos (Real.pi / 6) ^ 2 := by ring
      rw [e, hsq, hc6, sub_self]
    have h2 : (Real.sin s - 1 / 2) * (Real.sin s + 1 / 2) = 0 := by
      have e : (Real.sin s - 1 / 2) * (Real.sin s + 1 / 2) = Real.sin s ^ 2 - 1 / 4 := by ring
      rw [e, hsin2, sub_self]
    rcases mul_eq_zero.1 h1 with hc | hc <;> rcases mul_eq_zero.1 h2 with hs' | hs'
    · left
      have hs1 : s = Real.pi / 6 :=
        eq_of_sin_eq_of_cos_eq_of_mem_Ico hs ⟨by linarith, by linarith⟩
          (by rw [hs6]; linarith) (by linarith)
      refine ⟨hs1, ?_⟩
      refine eq_of_sin_eq_of_cos_eq_of_mem_Ico ht ⟨by linarith, by linarith⟩ ?_ ?_
      · rw [e5, Real.sin_pi_sub, hsin, hs1]
      · rw [e5, Real.cos_pi_sub, hneg, hs1]
    · exfalso
      have h3 : Real.sin s = -(1 / 2) := by linarith
      have h4 : Real.cos s = Real.cos (Real.pi / 6) := by linarith
      rw [h3, h4] at hpos
      linarith
    · exfalso
      have h3 : Real.sin s = 1 / 2 := by linarith
      have h4 : Real.cos s = -Real.cos (Real.pi / 6) := by linarith
      rw [h3, h4] at hpos
      linarith
    · right
      have hs1 : s = 7 * Real.pi / 6 := by
        refine eq_of_sin_eq_of_cos_eq_of_mem_Ico hs ⟨by linarith, by linarith⟩ ?_ ?_
        · rw [e7, Real.sin_add_pi, hs6]
          linarith
        · rw [e7, Real.cos_add_pi]
          linarith
      refine ⟨hs1, ?_⟩
      refine eq_of_sin_eq_of_cos_eq_of_mem_Ico ht ⟨by linarith, by linarith⟩ ?_ ?_
      · rw [e11, Real.sin_two_pi_sub, hsin, hs1, e7, Real.sin_add_pi]
      · rw [e11, Real.cos_two_pi_sub, hneg, hs1, e7, Real.cos_add_pi, neg_neg]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨hc6, ?_, ?_, ?_⟩
      · rw [hs6]
        linarith
      · rw [e5, Real.sin_pi_sub]
      · rw [e5, Real.cos_pi_sub]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e7, Real.cos_add_pi]
        linarith [neg_sq (Real.cos (Real.pi / 6))]
      · rw [e7, Real.sin_add_pi, Real.cos_add_pi, hs6]
        linarith
      · rw [e11, Real.sin_two_pi_sub, e7, Real.sin_add_pi]
      · rw [e11, Real.cos_two_pi_sub, e7, Real.cos_add_pi, neg_neg]

/-- At every crossing of the Lissajous diagram with parameters in `[0, 2π)` the parameter of the
upper branch is the smaller one. -/
theorem lissajousDiagram_lt_of_cross {i j : Fin 1} {s t : ℝ}
    (hs : s ∈ Set.Ico 0 (2 * Real.pi)) (ht : t ∈ Set.Ico 0 (2 * Real.pi))
    (h : lissajousDiagram i s = lissajousDiagram j t ∧ lissajousDiagram.IsOver i s ∧
      ¬ lissajousDiagram.IsOver j t) : s < t := by
  have hpi := Real.pi_pos
  rcases (lissajousDiagram_cross_iff_of_mem_Ico hs ht).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- The velocity of the Lissajous diagram is the planar part of the velocity of the knot. -/
theorem deriv_lissajousDiagram (i : Fin 1) (t : ℝ) :
    deriv (lissajousDiagram i) t = Diagram.vertProj (deriv (lissajous i) t) :=
  Diagram.deriv_vertProj_comp (hasDerivAt_lissajousCurve t).differentiableAt

/-- Both crossings of the Lissajous diagram are negative. -/
theorem localWrithe_lissajousDiagram {i j : Fin 1} {s t : ℝ}
    (h : lissajousDiagram i s = lissajousDiagram j t ∧ lissajousDiagram.IsOver i s ∧
      ¬ lissajousDiagram.IsOver j t) :
    lissajousDiagram.localWrithe (lissajousDiagram i s) = -1 := by
  obtain ⟨hsq, hpos, hsin, hneg⟩ := (lissajousDiagram_cross_iff i j s t).1 h
  refine lissajousDiagram.localWrithe_eq_neg_one h.1 h.2.1 h.2.2 ?_
  rw [deriv_lissajousDiagram, deriv_lissajousDiagram,
    planeDet_vertProj_deriv_lissajous hsq hneg hsin]
  linarith

/-- A plane diagram on the curve `t ↦ (sin t, cos 3t)` with the overcrossings of the Lissajous
knot is the Lissajous diagram. -/
theorem eq_lissajousDiagram {D : Diagram.PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s) :
    D = lissajousDiagram := by
  refine Diagram.PlaneDiagram.ext (fun i t => ?_) (fun i t => ?_)
  · rw [Subsingleton.elim i 0, hD, lissajousDiagram_apply]
  · rw [Subsingleton.elim i 0, hover, lissajousDiagram_isOver_iff]

end Knot

namespace Diagram.Example

/-- The crossing of the figure-eight diagram with parameters in `[0, 2π)`: the upper branch at `0`
over the lower branch at `π`. -/
theorem kinkPlane_cross_iff_of_mem_Ico {i j : Fin 1} {s t : ℝ}
    (hs : s ∈ Set.Ico 0 (2 * Real.pi)) (ht : t ∈ Set.Ico 0 (2 * Real.pi)) :
    (kinkPlane i s = kinkPlane j t ∧ kinkPlane.IsOver i s ∧ ¬ kinkPlane.IsOver j t) ↔
      s = 0 ∧ t = Real.pi := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨h, ho, hu⟩
    rw [kinkPlane_isOver_iff] at ho hu
    have hs0 : Real.sin s = 0 := by nlinarith [Real.sin_sq_add_cos_sq s]
    have hs1 : s = 0 :=
      Knot.eq_of_sin_eq_of_cos_eq_of_mem_Ico hs ⟨le_refl 0, by linarith⟩
        (by rw [hs0, Real.sin_zero]) (by rw [ho, Real.cos_zero])
    refine ⟨hs1, ?_⟩
    rw [kinkPlane_apply, kinkPlane_apply, (kinkCurve_eq_zero_iff s).2 hs0] at h
    have ht0 : Real.sin t = 0 := (kinkCurve_eq_zero_iff t).1 h.symm
    have ht1 : Real.cos t = -1 := (cos_eq_one_or_neg_one_of_sin_eq_zero ht0).resolve_left hu
    exact Knot.eq_of_sin_eq_of_cos_eq_of_mem_Ico ht ⟨by linarith, by linarith⟩
      (by rw [ht0, Real.sin_pi]) (by rw [ht1, Real.cos_pi])
  · rintro ⟨rfl, rfl⟩
    exact ⟨kinkPlane_zero_eq_pi i j, kinkPlane_isOver_zero i, kinkPlane_not_isOver_pi j⟩

/-- The parameters `2π` and `π` are also an upper and a lower parameter of the crossing of the
figure-eight diagram. -/
theorem kinkPlane_cross_two_pi_pi (i j : Fin 1) :
    kinkPlane i (2 * Real.pi) = kinkPlane j Real.pi ∧ kinkPlane.IsOver i (2 * Real.pi) ∧
      ¬ kinkPlane.IsOver j Real.pi := by
  refine ⟨?_, ?_, kinkPlane_not_isOver_pi j⟩
  · rw [kinkPlane_apply, kinkPlane_apply, (kinkCurve_eq_zero_iff _).2 Real.sin_two_pi,
      (kinkCurve_eq_zero_iff _).2 Real.sin_pi]
  · rw [kinkPlane_isOver_iff, Real.cos_two_pi]

/-- A plane diagram on the figure-eight curve `t ↦ (sin t, sin t * cos t)` whose overcrossings are
the parameters with cosine `1` is the figure-eight diagram. -/
theorem eq_kinkPlane {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.sin t * Real.cos t])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s = 1) : D = kinkPlane := by
  refine PlaneDiagram.ext (fun i t => ?_) (fun i t => ?_)
  · rw [Subsingleton.elim i 0, hD]
    rfl
  · rw [Subsingleton.elim i 0, hover, kinkPlane_isOver_iff]

/-- The crossing of the figure-eight diagram is positive. -/
theorem localWrithe_kinkPlane_zero (i : Fin 1) : kinkPlane.localWrithe (kinkPlane i 0) = 1 :=
  kinkPlane.localWrithe_eq_one (kinkPlane_zero_eq_pi i i) (kinkPlane_isOver_zero i)
    (kinkPlane_not_isOver_pi i) (by rw [planeDet_deriv_kinkPlane_zero_pi]; norm_num)

end Diagram.Example
