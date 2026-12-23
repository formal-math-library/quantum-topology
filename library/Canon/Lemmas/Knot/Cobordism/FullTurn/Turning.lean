/-
Curves of frames that do not turn, and angles of functions without zeros.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.SpinLift
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curves of frames that do not turn

The lifts of a loop of matrices of positive determinant to the spin group are closed or change
their sign.  They are closed for a loop of lower triangular matrices at the identity, and so for a
loop of block triangular matrices of size four in which one column of each block has an angle that
returns to zero.  Such angles are found from a function without zeros on a rectangle whose real
part is positive on three of the four sides.

## Main results

* `Knot.FullTurn.exists_angle`: the angle on the fourth side of a rectangle.
* `Knot.FullTurn.hasTurning_one_of_blocks`: block triangular matrices that do not turn.
-/

open Set Matrix FieldTheoryResults.FramedCurves FurtherNotions.SpinReduction InnerProductSpace
open scoped Topology

noncomputable section

namespace Knot

namespace FullTurn

/-! ### Angles -/

/-- A continuous function whose cosine is positive stays in the interval `(-π / 2, π / 2)`. -/
theorem abs_lt_of_cos_pos {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ s ∈ Icc a b, 0 < Real.cos (g s)) (ha : |g a| < Real.pi / 2) :
    |g b| < Real.pi / 2 := by
  by_contra h
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hab hg.abs.continuousOn ⟨ha.le, not_lt.1 h⟩
  have h1 := hc s hs
  rw [← Real.cos_abs, show |g s| = Real.pi / 2 from he, Real.cos_pi_div_two] at h1
  exact h1.false

/-- The argument on one side of a rectangle. A continuous function of the plane without zeros
whose real part is positive on three sides of a rectangle, and which is real at the corners of the
fourth side, has on this side a continuous angle that vanishes at the corners. -/
theorem exists_angle {h : ℝ × ℝ → ℂ} (hc : Continuous h) (h0 : ∀ x, h x ≠ 0) {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ s ∈ Icc 0 b, 0 < (h (s, 0)).re) (hr : ∀ s ∈ Icc 0 b, 0 < (h (s, 1)).re)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (h (b, t)).re) (h00 : (h (0, 0)).im = 0)
    (h01 : (h (0, 1)).im = 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ θ 1 = 0 ∧
      ∀ t, h (0, t) = ‖h (0, t)‖ * Complex.exp (θ t * Complex.I) := by
  have hn : ∀ x, (‖h x‖ : ℂ) ≠ 0 := fun x => by simp [h0]
  have hm : ∀ x, (‖h x‖ : ℂ)⁻¹ * h x ∈ Submonoid.unitSphere ℂ := fun x => by
    simp [Submonoid.unitSphere, h0]
  let N : C(ℝ × ℝ, Circle) := ⟨fun x => ⟨_, hm x⟩,
    (((Complex.continuous_ofReal.comp hc.norm).inv₀ hn).mul hc).subtype_mk hm⟩
  have hN : ∀ x, (N x : ℂ) = (‖h x‖ : ℂ)⁻¹ * h x := fun _ => rfl
  have hpos : ∀ x, 0 < ‖h x‖ := fun x => norm_pos_iff.2 (h0 x)
  have hN0 : Circle.exp 0 = N (0, 0) := by
    rw [Circle.exp_zero]
    apply Subtype.ext
    have h1 : h (0, 0) = ‖h (0, 0)‖ := by
      have h2 : h (0, 0) = ((h (0, 0)).re : ℂ) := Complex.ext rfl h00
      rw [h2, Complex.norm_real, Real.norm_of_nonneg (hl 0 ⟨le_rfl, hb⟩).le]
    show (1 : ℂ) = (‖h (0, 0)‖ : ℂ)⁻¹ * h (0, 0)
    conv_rhs => rw [h1]
    simp [h0]
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts N (0, 0) 0
    hN0
  have hGN : ∀ x, Complex.exp (G x * Complex.I) = (‖h x‖ : ℂ)⁻¹ * h x := fun x => by
    rw [← hN, ← congrFun hG x]
    rfl
  have hcos : ∀ x, Real.cos (G x) = ‖h x‖⁻¹ * (h x).re := fun x => by
    rw [← Complex.exp_ofReal_mul_I_re, hGN, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hsin : ∀ x, Real.sin (G x) = ‖h x‖⁻¹ * (h x).im := fun x => by
    rw [← Complex.exp_ofReal_mul_I_im, hGN, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
  have hcp : ∀ x, 0 < (h x).re → 0 < Real.cos (G x) := fun x hx => by
    rw [hcos]
    exact mul_pos (inv_pos.2 (hpos x)) hx
  have h1 : |G (b, 0)| < Real.pi / 2 := abs_lt_of_cos_pos (g := fun s => G (s, 0)) (by fun_prop) hb
    (fun s hs => hcp _ (hl s hs)) (by simp [hG0, Real.pi_pos])
  have h2 : |G (b, 1)| < Real.pi / 2 := abs_lt_of_cos_pos (g := fun t => G (b, t)) (by fun_prop)
    zero_le_one (fun t h => hcp _ (ht t h)) h1
  have h3 : |G (0, 1)| < Real.pi / 2 := by
    have := abs_lt_of_cos_pos (g := fun s => G (b - s, 1)) (by fun_prop) hb
      (fun s hs => hcp _ (hr _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)) (by simpa using h2)
    simpa using this
  refine ⟨fun t => G (0, t), by fun_prop, hG0, ?_, fun t => ?_⟩
  · obtain ⟨h4, h5⟩ := abs_lt.1 h3
    refine (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 ?_
    rw [hsin, h01, mul_zero]
  · rw [hGN, ← mul_assoc, mul_inv_cancel₀ (hn _), one_mul]

/-- The slopes of a family of curves with continuous velocities, with the velocities at the
origin. -/
theorem exists_slope {f f' : ℝ × ℝ → ℂ} (hc : Continuous f')
    (hd : ∀ s t, HasDerivAt (fun s => f (s, t)) (f' (s, t)) s) :
    ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ (∀ s t, s * g (s, t) = f (s, t) - f (0, t)) ∧
      ∀ t, g (0, t) = f' (0, t) := by
  refine ⟨fun p => ∫ u in (0 : ℝ)..1, f' (u * p.1, p.2),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) u => f' (u * p.1, p.2)) (hc.comp (by fun_prop)) 0 1,
    fun s t => ?_, fun t => by simp⟩
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun u => f' (u, t)) s
  rw [zero_mul, one_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u t)
    ((hc.comp (by fun_prop)).intervalIntegrable _ _)] at h
  rw [← h, Complex.real_smul]

/-- A continuous angle of a differentiable function with values in the unit circle is
differentiable. -/
theorem hasDerivAt_angle {θ : ℝ → ℝ} (hθ : Continuous θ) {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) (h : ∀ t, f t = Complex.exp (θ t * Complex.I)) :
    HasDerivAt θ (v / f t).im t := by
  have h0 : f t ≠ 0 := h t ▸ Complex.exp_ne_zero _
  have h1 : HasDerivAt (fun s => θ t + (Complex.log (f s / f t)).im) (v / f t).im t := by
    have h2 : HasDerivAt (fun s => f s / f t) (v / f t) t := hf.div_const _
    have h3 := h2.clog_real (by simp [h0])
    rw [div_self h0, div_one] at h3
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h3).const_add (θ t)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(hθ.tendsto t).eventually (Metric.ball_mem_nhds (θ t) Real.pi_pos)] with s hs
  obtain ⟨h4, h5⟩ := abs_lt.1 (Real.dist_eq (θ s) (θ t) ▸ Metric.mem_ball.1 hs)
  rw [h, h, ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, Complex.log_exp] <;> simp <;>
    linarith

/-! ### Turnings -/

section Turning

variable {n : ℕ} {γ : ℝ → Matrix (Fin n) (Fin n) ℝ} {r : spin (EuclideanSpace ℝ (Fin n))}

/-- A continuous function without zeros on a connected space that is positive somewhere. -/
theorem pos_of_ne_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) {x₀ : X} (hx : 0 < f x₀) (x : X) : 0 < f x := by
  by_contra h
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨x, not_lt.1 h⟩ ⟨x₀, hx.le⟩
  exact h0 y hy

/-- The rows of the product of a rotation of a coordinate plane with a matrix. -/
theorem planeRotation_mul_apply (i j : Fin n) (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (l k : Fin n) : (planeRotation i j (Circle.exp a) * A) l k =
      if l = i then Real.cos a * A i k - Real.sin a * A j k
      else if l = j then Real.sin a * A i k + Real.cos a * A j k else A l k := by
  rw [Matrix.mul_apply]
  simp only [planeRotation_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  split_ifs <;> simp [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Rotations of a coordinate plane by angles that vanish at both ends keep the turning. -/
theorem hasTurning_of_planeRotation (hγ : Continuous γ) (hp : ∀ t, γ t ∈ DetPos (Fin n))
    {i j : Fin n} (hij : i ≠ j) {θ : ℝ → ℝ} (hθ : Continuous θ) (h0 : θ 0 = 0) (h1 : θ 1 = 0)
    (h : HasTurning (fun t => planeRotation i j (Circle.exp (θ t)) * γ t) r) :
    HasTurning γ r := by
  have key := HasTurning.of_homotopy_of_ends
    (H := fun x => planeRotation i j (Circle.exp (x.1 * θ x.2)) * γ x.2) (s := 1)
    (((continuous_planeRotation i j).comp (by fun_prop)).matrix_mul (by fun_prop))
    (fun x => by
      show (0 : ℝ) < det _
      rw [det_mul]
      exact mul_pos (det_planeRotation_pos hij _) (hp _))
    (Or.inl fun s => by simp [h0, h1]) (by simpa using h) 0
  simpa [planeRotation_one] using key

/-- A constant curve does not turn. -/
theorem hasTurning_const_one : HasTurning (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) 1 :=
  ⟨fun _ => 1, continuous_const, fun _ => by simp [polar, invSqrt_one], (one_mul 1).symm⟩

/-- A loop of lower triangular matrices of positive determinant at the identity does not turn. -/
theorem hasTurning_one_of_triangular (hγ : Continuous γ) (hp : ∀ t, γ t ∈ DetPos (Fin n))
    (ht : ∀ t i j, i < j → γ t i j = 0) (h0 : γ 0 = 1) (h1 : γ 1 = 1) : HasTurning γ 1 := by
  have hdet : ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, i < j → A i j = 0) → A.det = ∏ i, A i i :=
    fun A hA => det_of_isLowerTriangular A fun i j hij => hA i j hij
  have hpos : ∀ i t, 0 < γ t i i := fun i => pos_of_ne_zero (by fun_prop) (fun t h => by
    have h2 : 0 < (γ t).det := hp t
    rw [hdet _ (ht t), Finset.prod_eq_zero (f := fun i => γ t i i) (Finset.mem_univ i) h] at h2
    exact h2.false) (x₀ := 0) (by simp [h0])
  have key := HasTurning.of_homotopy_of_ends (r := 1) (s := Real.pi / 2)
    (H := fun x => Real.cos x.1 ^ 2 • γ x.2 + Real.sin x.1 ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    (by fun_prop) (fun x => by
      show (0 : ℝ) < det _
      rw [hdet _ fun i j hij => by simp [ht _ i j hij, Matrix.one_apply_ne hij.ne]]
      refine Finset.prod_pos fun i _ => ?_
      have h2 := hpos i x.2
      have h3 := Real.sin_sq_add_cos_sq x.1
      have h4 : (Real.cos x.1 ^ 2 • γ x.2 + Real.sin x.1 ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i i =
        Real.cos x.1 ^ 2 * γ x.2 i i + Real.sin x.1 ^ 2 := by simp
      rw [h4]
      rcases (sq_nonneg (Real.cos x.1)).eq_or_lt with h5 | h5
      · rw [← h5] at h3 ⊢
        linarith
      · nlinarith [mul_pos h5 h2, sq_nonneg (Real.sin x.1)])
    (Or.inr fun s => by simp [h0, h1]) (by simpa using hasTurning_const_one) 0
  simpa using key

/-- The determinant of a block triangular matrix. -/
theorem det_of_blocks {A : Matrix (Fin 4) (Fin 4) ℝ}
    (h : (A 0 2 = 0 ∧ A 0 3 = 0) ∧ A 1 2 = 0 ∧ A 1 3 = 0) :
    A.det = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 2 2 * A 3 3 - A 2 3 * A 3 2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h1, h2, h3, h4]
  ring

/-- A loop at the identity of block triangular matrices, in which one column of each block has an
angle that vanishes at both ends, does not turn. -/
theorem hasTurning_one_of_blocks {γ : ℝ → Matrix (Fin 4) (Fin 4) ℝ} (hγ : Continuous γ)
    (hp : ∀ t, γ t ∈ DetPos (Fin 4)) (h0 : γ 0 = 1) (h1 : γ 1 = 1)
    (hz : ∀ t, (γ t 0 2 = 0 ∧ γ t 0 3 = 0) ∧ γ t 1 2 = 0 ∧ γ t 1 3 = 0) {θ η : ℝ → ℝ}
    (hθ : Continuous θ) (hη : Continuous η) (hθ' : θ 0 = 0 ∧ θ 1 = 0) (hη' : η 0 = 0 ∧ η 1 = 0)
    (eθ : ∀ t, Real.cos (θ t) * γ t 0 1 + Real.sin (θ t) * γ t 1 1 = 0)
    (eη : ∀ t, Real.cos (η t) * γ t 2 3 + Real.sin (η t) * γ t 3 3 = 0) : HasTurning γ 1 := by
  have hmul : ∀ {i j : Fin 4} (_ : i ≠ j) (z : Circle) {A : Matrix (Fin 4) (Fin 4) ℝ},
      A ∈ DetPos (Fin 4) → planeRotation i j z * A ∈ DetPos (Fin 4) := fun hij z A hA => by
    show (0 : ℝ) < det _
    rw [det_mul]
    exact mul_pos (det_planeRotation_pos hij z) hA
  have hc : ∀ (i j : Fin 4) {α : ℝ → ℝ} {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ}, Continuous α →
      Continuous A → Continuous fun t => planeRotation i j (Circle.exp (α t)) * A t :=
    fun i j _ _ hα hA => ((continuous_planeRotation i j).comp (by fun_prop)).matrix_mul hA
  refine hasTurning_of_planeRotation hγ hp (i := 0) (j := 1) (by decide) hθ.neg
    (by simp [hθ'.1]) (by simp [hθ'.2]) ?_
  refine hasTurning_of_planeRotation (hc 0 1 hθ.neg hγ) (fun t => hmul (by decide) _ (hp t))
    (i := 2) (j := 3) (by decide) hη.neg (by simp [hη'.1]) (by simp [hη'.2]) ?_
  refine hasTurning_one_of_triangular (hc 2 3 hη.neg (hc 0 1 hθ.neg hγ))
    (fun t => hmul (by decide) _ (hmul (by decide) _ (hp t))) (fun t i j hij => ?_)
    (by simp [hθ'.1, hη'.1, h0, planeRotation_one]) (by simp [hθ'.2, hη'.2, h1, planeRotation_one])
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz t
  have e1 := eθ t
  have e2 := eη t
  simp only [planeRotation_mul_apply]
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [z1, z2, z3, z4, e1, e2]

end Turning

end FullTurn

end Knot
