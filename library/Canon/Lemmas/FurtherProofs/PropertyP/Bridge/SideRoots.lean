/-
The square roots on the sides of a tube which joins two holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubePiece

/-!
# The roots on the sides of a tube

The sides of a tube are mapped to a plane with a hole by the map `γ` of `IsTubePlane`.  On the tube
the frame turns once; the function `sideRoot` is a square root of this turn, up to numbers with
positive real part, and also that of the functions which define the coverings.

## Main definitions

* `FurtherProofs.PropertyP.sideRoot`: the square root.

## Main results

* `FurtherProofs.PropertyP.IsTubePlane.sideRoot_pos`: it is a square root of the turn of the frame
  and of the coverings.
* `FurtherProofs.PropertyP.pi_add_arg_neg`: the angle between `0` and `2 π`.
-/

open scoped ComplexConjugate Topology
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- Points of the circle near `1`. -/
theorem cos_lt_re_iff {u : ℂ} (hu : ‖u‖ = 1) {d : ℝ} (hd : d ∈ Icc 0 Real.pi) :
    Real.cos d < u.re ↔ |Complex.arg u| < d := by
  have h1 : u.re = Real.cos |Complex.arg u| := by
    rw [Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.1 (hu ▸ one_ne_zero)), hu, div_one]
  rw [h1]
  exact Real.strictAntiOn_cos.lt_iff_gt hd ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩

/-- The angle between `0` and `2 π` of a point of the circle. -/
theorem pi_add_arg_neg {u : ℂ} (hu : ‖u‖ = 1) (h : Complex.arg u ≠ 0) :
    Real.pi + Complex.arg (-u) = Complex.arg u + if 0 < Complex.arg u then 0 else 2 * Real.pi := by
  have h1 := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at h1
  have h2 : ∀ t ∈ Ioc (-Real.pi) Real.pi, Complex.exp (t * Complex.I) = -u →
      Complex.arg (-u) = t := fun t ht h => by
    rw [← h, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨ht.1, by linarith [ht.2]⟩
  have h3 := Complex.arg_mem_Ioc u
  split_ifs with h0
  · rw [h2 (Complex.arg u - Real.pi) ⟨by linarith, by linarith [h3.2, Real.pi_pos]⟩ (by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1, Complex.exp_pi_mul_I, div_neg,
        div_one])]
    ring
  · have h4 : Complex.arg u < 0 := lt_of_le_of_ne (not_lt.1 h0) h
    rw [h2 (Complex.arg u + Real.pi) ⟨by linarith [h3.1, Real.pi_pos], by linarith⟩ (by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, h1, Complex.exp_pi_mul_I, mul_neg_one])]
    ring

theorem re_lt_cos_iff {u : ℂ} (hu : ‖u‖ = 1) {d : ℝ} (hd : d ∈ Icc 0 Real.pi) :
    u.re < Real.cos d ↔ d < |Complex.arg u| := by
  have h1 : u.re = Real.cos |Complex.arg u| := by
    rw [Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.1 (hu ▸ one_ne_zero)), hu, div_one]
  rw [h1]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hd

/-- A number `p` above the real line and `q` above or on it. -/
theorem div_mem_slitPlane {p q : ℂ} (hp : 0 < p.im) (hq : 0 ≤ q.im) (hq0 : q ≠ 0) :
    p / q ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro h
  obtain ⟨h1, h2⟩ := Complex.le_def.1 h
  have h3 : p = ((p / q).re : ℝ) * q := by
    have h4 : ((p / q).re : ℂ) = p / q := Complex.ext (by simp) (by simpa using h2.symm)
    rw [h4, div_mul_cancel₀ _ hq0]
  have h4 := congrArg Complex.im h3
  rw [Complex.im_ofReal_mul] at h4
  exact hp.not_ge (h4.trans_le (mul_nonpos_of_nonpos_of_nonneg (by simpa using h1) hq))

theorem holeFunction_exp' (t ψ : ℝ) : holeFunction t (Complex.exp (ψ * Complex.I)) =
    2 * Complex.exp (((ψ - Real.pi) / 2 : ℝ) * Complex.I) *
      ⟨Real.sin (ψ / 2), -(t * Real.cos (ψ / 2))⟩ := by
  have h1 : Complex.exp (((ψ - Real.pi) / 2 : ℝ) * Complex.I) =
      -Complex.I * Complex.exp (ψ / 2 * Complex.I) := by
    have h2 : (((ψ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I =
        ψ / 2 * Complex.I - Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, Complex.div_I]
    ring
  rw [holeFunction_exp, h1]
  have h3 : -Complex.I * (⟨Real.sin (ψ / 2), -(t * Real.cos (ψ / 2))⟩ : ℂ) =
      -⟨t * Real.cos (ψ / 2), Real.sin (ψ / 2)⟩ := by
    refine Complex.ext ?_ ?_ <;> simp
  linear_combination (-2 * Complex.exp (ψ / 2 * Complex.I)) * h3

/-- A path of functions from the conjugate of `z` to `1`. -/
def sideRoot (κ : ℝ) (z : Circle) : ℂ := κ * conj (z : ℂ) + (1 - κ)

theorem sideRoot_one (z : Circle) : sideRoot 1 z = conj (z : ℂ) := by simp [sideRoot]

theorem sideRoot_zero (z : Circle) : sideRoot 0 z = 1 := by simp [sideRoot]

theorem circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

theorem sideRoot_sq_mul (κ : ℝ) (z : Circle) : sideRoot κ z * sideRoot κ z * z =
    ⟨(κ ^ 2 + (1 - κ) ^ 2) * (z : ℂ).re + 2 * κ * (1 - κ), (1 - 2 * κ) * (z : ℂ).im⟩ := by
  have h := circle_sq z
  refine Complex.ext ?_ ?_
  · simp [sideRoot]
    linear_combination (κ ^ 2 * (z : ℂ).re + 2 * κ * (1 - κ)) * h
  · simp [sideRoot]
    linear_combination (-κ ^ 2 * (z : ℂ).im) * h

theorem trace_sideRoot (P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℂ) (z : ℂ) :
    (complexMatrix (conj z) * P * complexMatrix (conj (c * c))).trace =
      (P * complexMatrix (conj (c * c * z))).trace := by
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm, ← complexMatrix_mul, ← map_mul]

theorem IsTubePlane.planeDeriv_outer {d : ℝ} {γ : ℂ → ℂ} (hγ : IsTubePlane d γ) {w : ℂ}
    (hw : 3 * d / 2 < |w.im|) : planeDeriv γ w = !![Real.cos w.re, 0; 0, 1] := by
  have h1 : γ =ᶠ[𝓝 w] fun w => Real.sin w.re + w.im * Complex.I := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hw] with w hw
    exact hγ.outer hw
  have h2 : HasFDerivAt (fun w : ℂ => (Real.sin w.re : ℂ) + w.im * Complex.I)
      (Complex.ofRealCLM.comp (Real.cos w.re • Complex.reCLM) +
        (Complex.ofRealCLM.comp Complex.imCLM).smulRight Complex.I) w := by
    refine HasFDerivAt.add (Complex.ofRealCLM.hasFDerivAt.comp w
      ((Real.hasDerivAt_sin w.re).comp_hasFDerivAt w Complex.reCLM.hasFDerivAt)) ?_
    exact (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.mul_const' Complex.I
  rw [planeDeriv, h1.fderiv_eq, h2.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.cos_ofReal_re]

/-- **The roots on the sides of a tube.** -/
theorem IsTubePlane.sideRoot_pos {d : ℝ} {γ : ℂ → ℂ} (hγ : IsTubePlane d γ) (hd : d ∈ Ioo 0 1)
    {w : ℂ} (hw : w ∈ tubeDomain d) (hwi : w.im ∈ Ioc (-Real.pi) Real.pi) {κ : ℝ}
    (hκ : κ ∈ Icc 0 1) (h1 : w.im ∈ Ioc 0 (3 * d / 2) → κ = 1)
    (h0 : w.im ∈ Ico (-(3 * d / 2)) 0 → κ = 0)
    (hκ1 : 0 < w.im → 1 / 2 ≤ κ) (hκ0 : w.im < 0 → κ ≤ 1 / 2) {ψ : ℝ}
    (hψ : ψ = (γ w).im + if 0 < w.im then 0 else 2 * Real.pi) :
    0 < ((⟨Real.sin (ψ / 2), -((γ w).re * Real.cos (ψ / 2))⟩ : ℂ) *
      conj (sideRoot κ (Circle.exp w.re) * sideRoot κ (Circle.exp w.re) * Circle.exp w.re)).re ∧
    0 ≤ (planeDeriv γ w * complexMatrix (conj (sideRoot κ (Circle.exp w.re) *
      sideRoot κ (Circle.exp w.re) * Circle.exp w.re))).trace := by
  set z := Circle.exp w.re
  have hz : (z : ℂ).re = Real.cos w.re ∧ (z : ℂ).im = Real.sin w.re := by
    simp only [z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      and_self]
  have hcs := Real.cos_sq_add_sin_sq w.re
  -- next to the middle
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → 0 < ε * w.im → |w.im| ≤ 3 * d / 2 →
      0 < ε * Real.sin ((γ w).im / 2) * Real.cos w.re +
        (γ w).re * Real.cos ((γ w).im / 2) * Real.sin w.re := by
    intro ε hε hεw hwd
    have h2 := abs_lt.1 (hγ.abs_im_lt hw (by linarith [hd.1]))
    have h3 : 0 < Real.cos ((γ w).im / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [h2.1, hd.2, Real.two_le_pi], by linarith [h2.2, hd.2, Real.two_le_pi]⟩
    have h4 : Real.sin w.re ≠ 0 →
        0 < (γ w).re * Real.cos ((γ w).im / 2) * Real.sin w.re := fun h => by
      have := mul_pos (hγ.re_pos hw h) h3
      linarith
    have h5 : Real.cos w.re ≠ 0 → 0 < ε * Real.sin ((γ w).im / 2) * Real.cos w.re := fun h => by
      have h6 : 0 < ε * (γ w).im * Real.cos w.re := by
        have h6 := hγ.im_pos hw h
        rcases hε with rfl | rfl <;> nlinarith
      have h7 : ∀ x ∈ Ioo (-2 : ℝ) 2, 0 < ε * x * Real.cos w.re →
          0 < ε * Real.sin (x / 2) * Real.cos w.re := fun x hx h => by
        rcases lt_trichotomy x 0 with h8 | rfl | h8
        · have h9 := Real.sin_neg_of_neg_of_neg_pi_lt (x := x / 2) (by linarith)
            (by linarith [hx.1, Real.two_le_pi])
          nlinarith
        · simp at h
        · have h9 := Real.sin_pos_of_pos_of_lt_pi (x := x / 2) (by linarith)
            (by linarith [hx.2, Real.two_le_pi])
          nlinarith
      exact h7 _ ⟨by linarith [h2.1, hd.2], by linarith [h2.2, hd.2]⟩ h6
    by_cases h : Real.sin w.re = 0
    · have h6 : Real.cos w.re ≠ 0 := fun h6 => by rw [h, h6] at hcs; norm_num at hcs
      rw [h, mul_zero, add_zero]
      exact h5 h6
    · by_cases h' : Real.cos w.re = 0
      · rw [h', mul_zero, zero_add]
        exact h4 h
      · exact add_pos (h5 h') (h4 h)
  rcases lt_or_ge (3 * d / 2) |w.im| with h2 | h2
  · have hC : 0 < Real.cos w.re := hw.2.resolve_left (not_lt.2 (by linarith [hd.1]))
    have h3 : (γ w).re = Real.sin w.re ∧ (γ w).im = w.im := by
      rw [hγ.outer h2]
      simp [Complex.sin_ofReal_re]
    have hR : 0 < (κ ^ 2 + (1 - κ) ^ 2) * Real.cos w.re + 2 * κ * (1 - κ) := by
      have h4 : 0 < κ ^ 2 + (1 - κ) ^ 2 := by nlinarith [sq_nonneg (2 * κ - 1)]
      have h5 : 0 ≤ 2 * κ * (1 - κ) :=
        mul_nonneg (mul_nonneg zero_le_two hκ.1) (sub_nonneg.2 hκ.2)
      exact add_pos_of_pos_of_nonneg (mul_pos h4 hC) h5
    have hs : 0 < Real.sin (ψ / 2) ∧ (1 - 2 * κ) * Real.cos (ψ / 2) ≤ 0 := by
      rw [h3.2] at hψ
      rcases lt_or_gt_of_ne hw.1 with h4 | h4
      · rw [if_neg h4.not_gt] at hψ
        have h5 := hκ0 h4
        refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hwi.1]) (by linarith), ?_⟩
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hwi.1]) (by linarith [hwi.1]))
      · rw [if_pos h4, add_zero] at hψ
        have h5 := hκ1 h4
        refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hwi.2, Real.pi_pos]), ?_⟩
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hwi.2]⟩)
    rw [sideRoot_sq_mul, hz.1, hz.2, hγ.planeDeriv_outer h2, h3.1]
    refine ⟨?_, ?_⟩
    · have h4 := mul_pos hs.1 hR
      have h5 := mul_nonneg_of_nonpos_of_nonpos hs.2 (neg_nonpos.2 (sq_nonneg (Real.sin w.re)))
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      nlinarith
    · simp [complexMatrix, Matrix.trace_fin_two]
      nlinarith
  · rcases lt_or_gt_of_ne hw.1 with h3 | h3
    · -- the lower side
      have h4 : κ = 0 := h0 ⟨by linarith [(abs_le.1 h2).1], h3⟩
      have h5 := key (-1) (Or.inr rfl) (by linarith) h2
      rw [if_neg h3.not_gt] at hψ
      have h6 : ψ / 2 = (γ w).im / 2 + Real.pi := by rw [hψ]; ring
      rw [h4, sideRoot_zero, mul_one, one_mul, h6, Real.sin_add_pi, Real.cos_add_pi]
      refine ⟨?_, ?_⟩
      · simp [hz]
        linarith
      · have h7 := hγ.lower_trace hw h3
        rwa [← Complex.ofReal_neg, ← Circle.coe_exp, Circle.exp_neg, Circle.coe_inv_eq_conj] at h7
    · have h4 : κ = 1 := h1 ⟨h3, (abs_le.1 h2).2⟩
      have h5 := key 1 (Or.inl rfl) (by linarith) h2
      rw [if_pos h3, add_zero] at hψ
      have h6 : conj (conj (z : ℂ) * conj (z : ℂ) * z) = z := by
        rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one,
          mul_one, Complex.conj_conj]
      rw [h4, sideRoot_one, h6, hψ]
      refine ⟨?_, ?_⟩
      · simp [hz]
        linarith
      · have h7 := hγ.upper_trace hw h3
        rwa [← Circle.coe_exp] at h7

end FurtherProofs.PropertyP
