/-
The loops of a left piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Loops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode

/-!
# The loops of a left piece

In a left piece the chart of the extra point of the code is the chart at the puncture turned by
an eighth of a turn, and the four half axes there lie on the two arcs.  So they are the four
rays, in their order, and the arcs in reversed order leave the puncture backwards as loops do.

## Main results

* `FloerTheory.BorderedUniqueness.exp_mul_I_inj`: directions in one turn.
* `FloerTheory.BorderedUniqueness.IsLeftPiece.angle_backEnd`: the rays at the back ends.
* `FloerTheory.BorderedUniqueness.IsLeftPiece.isLoopPairAt`: the arcs as loops.
-/

open scoped Real Topology
open Set Filter HeegaardFloer BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.LoopExchange FloerTheory.DiagonalPiece FloerTheory.BorderedUniqueness.Mirror
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Two angles less than a turn apart with one direction are equal. -/
theorem exp_mul_I_inj {a b : ℝ} (ha : a ∈ Ioo (-(2 * π)) 0) (hb : b ∈ Ioo (-(2 * π)) 0)
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hr : a = b + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hn0 : n = 0 := by
    have h1 : (-1 : ℝ) < n := by nlinarith [ha.1, ha.2, hb.1, hb.2, Real.pi_pos]
    have h2 : (n : ℝ) < 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2, Real.pi_pos]
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  simpa [hn0] using hr

/-- A direction turned by an eighth of a turn. -/
theorem exp_eighth_mul {u : ℂ} {b θ : ℝ} (k : ℤ) (hu : Complex.exp ((b : ℂ) * Complex.I) = u)
    (h : -(π / 4) + b = θ + k * (2 * π)) :
    Complex.exp ((-(π / 4) : ℝ) * Complex.I) * u = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [← hu, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, h]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  push_cast
  ring

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {L : AnalyticBorderedDiagram torusCircle.reverse}
  {N : TypeD (BorderedGenerators p₀ low up)} {hi : ∀ x, N.idem x = generatorIdem low x.1}
  {eL : BorderedGenerators p₀ low up → L.Generator}

/-- **The rays at the back ends.** -/
theorem IsLeftPiece.angle_backEnd (hL : IsLeftPiece L N hi edge P eL) :
    L.angle (backEnd 0) = -(π / 4) ∧ L.angle (backEnd 1) = -(7 * π / 4) := by
  obtain ⟨α, β, pt, c, w, h, -, hchart, -⟩ := hL.read
  obtain ⟨-, -, hax⟩ := h.2.2.1 (oldPoint p₀)
  -- each half axis is a ray
  have key : ∀ (u : ℂ) (θ : ℝ), θ ∈ Ioo (-(2 * π)) 0 → ‖u‖ = 1 / 2 → (u.im = 0 ∨ u.re = 0) →
      Complex.exp ((-(π / 4) : ℝ) * Complex.I) * u =
        (1 / 2 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I) →
      ∃ q, L.angle q = θ := by
    intro u θ hθ hu hax' he
    have hball : u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hu]
      norm_num
    obtain ⟨h0, h1, -⟩ := hax u hball
    rw [if_pos rfl] at h0 h1
    have hpt : ∃ i, L.endChart.symm (Complex.exp ((-(π / 4) : ℝ) * Complex.I) * u) ∈
        range (L.arc i) := by
      rcases hax' with hz | hz
      · exact ⟨_, hchart u hball ▸ h0.2 hz⟩
      · exact ⟨_, hchart u hball ▸ h1.2 hz⟩
    obtain ⟨i, hi'⟩ := hpt
    rw [he] at hi'
    have hn : ‖((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 / 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      norm_num
    rcases (L.arc_rays i _ (by rw [mem_ball_zero_iff, hn]; norm_num)).1 hi' with h00 | ⟨q, -, hq⟩
    · rw [h00, norm_zero] at hn
      norm_num at hn
    · rw [hn] at hq
      exact ⟨q, (exp_mul_I_inj hθ (L.angle_spec.2 q)
        (mul_left_cancel₀ (by norm_num) hq)).symm⟩
  have hπ := Real.pi_pos
  have hI : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hI' : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hI, Complex.inv_I]
  obtain ⟨q0, hq0⟩ := key (1 / 2 : ℝ) (-(π / 4)) ⟨by linarith, by linarith⟩ (by norm_num)
    (Or.inl (Complex.ofReal_im _)) (mul_comm _ _)
  obtain ⟨q1, hq1⟩ := key ((1 / 2 : ℝ) * Complex.I) (-(7 * π / 4)) ⟨by linarith, by linarith⟩
    (by norm_num) (Or.inr (by simp)) (by
      rw [mul_left_comm, exp_eighth_mul 1 hI]
      push_cast
      ring)
  obtain ⟨q2, hq2⟩ := key ((1 / 2 : ℝ) * (-1)) (-(5 * π / 4)) ⟨by linarith, by linarith⟩
    (by norm_num) (Or.inl (by simp)) (by
      rw [mul_left_comm, exp_eighth_mul 1 Complex.exp_pi_mul_I]
      push_cast
      ring)
  obtain ⟨q3, hq3⟩ := key ((1 / 2 : ℝ) * (-Complex.I)) (-(3 * π / 4))
    ⟨by linarith, by linarith⟩ (by norm_num) (Or.inr (by simp)) (by
      rw [mul_left_comm, exp_eighth_mul 0 hI']
      push_cast
      ring)
  have hlt : ∀ {a b : Fin (4 * 1)}, L.angle b < L.angle a → a.val < b.val := fun h' =>
    L.angle_spec.1.lt_iff_gt.1 h'
  have h03 := hlt (show L.angle q3 < L.angle q0 by linarith)
  have h32 := hlt (show L.angle q2 < L.angle q3 by linarith)
  have h21 := hlt (show L.angle q1 < L.angle q2 by linarith)
  have hb0 : backEnd 0 = q0 := Fin.ext (by show 0 = q0.val; omega)
  have hb1 : backEnd 1 = q1 := Fin.ext (by show 3 = q1.val; omega)
  exact ⟨hb0 ▸ hq0, hb1 ▸ hq1⟩

/-- **The arcs of a left piece, in reversed order, are loops at the back ends.** -/
theorem IsLeftPiece.isLoopPairAt (hL : IsLeftPiece L N hi edge P eL) :
    IsLoopPairAt L fun t : Fin 2 => L.arc t.rev := by
  obtain ⟨ha0, ha1⟩ := hL.angle_backEnd
  obtain ⟨α, β, pt, c, w, h, -, hchart, -⟩ := hL.read
  obtain ⟨ε, hε, hdir⟩ := h.2.2.2.1
  have hmatch : ∀ s : Fin 2, torusCircle.reverse.matching (backEnd s) = s.rev := by decide
  refine fun s => ⟨(L.arc_spec.1 _).1, by rw [hmatch], (L.arc_spec.1 _).2.1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have hball : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
    intro r hr u hu
    rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := hdir t ht
  have hr1 : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mul_one (r : ℂ) ▸ hball r hr 1 norm_one
  fin_cases s
  · refine ⟨r, hr, (e.trans (hchart _ hr1)).trans ?_⟩
    simp only [chartPolar, Fin.zero_eta, ha0]
    rw [mul_comm]
  · refine ⟨r', hr', (e'.trans (hchart _ (hball r' hr' _ Complex.norm_I))).trans ?_⟩
    simp only [chartPolar, Fin.mk_one, ha1]
    rw [mul_left_comm, exp_eighth_mul (θ := -(7 * π / 4)) (b := π / 2) 1
      (by push_cast; exact Complex.exp_pi_div_two_mul_I)]
    push_cast
    ring

end FloerTheory.BorderedUniqueness

end
