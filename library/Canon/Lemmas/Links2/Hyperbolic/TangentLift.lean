import Canon.Lemmas.Teichmuller.Moebius
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Teichmuller.HolonomyLift

/-!
# Matrices that follow the velocity of a curve of the half-plane

Every regular curve of the half-plane has a matrix that follows its velocity.  It is determined up
to sign by the end of the curve and by the velocity there.  If it is upper triangular, then the
velocity has at the end the direction that it had at the beginning, and the sign is the parity of
the number of its turns.
-/

open UpperHalfPlane Set
open scoped MatrixGroups

namespace Teichmuller

/-- Two points of the unit circle with proportional multiples are equal, if all the factors are
positive. -/
theorem circle_eq_of_mul_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {z w : Circle}
    (h : (r : ℂ) * z = s * w) : z = w := by
  have h1 : r = s := by
    have h2 := congrArg norm h
    rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le] at h2
  subst h1
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)

/-- The sign of the matrix that follows the velocity of a curve counts the turns of the velocity
modulo two. -/
theorem IsTangentLift.exists_turns {c : ℝ → ℍ} (hd : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0)
    {M : SL(2, ℝ)} (hM : IsTangentLift c M) (h10 : M 1 0 = 0) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      deriv (fun s => (c s : ℂ)) t = r * (Circle.exp (φ t) : ℂ)) :
    ∃ k : ℤ, φ 1 = φ 0 + k * (2 * Real.pi) ∧ (Even k ↔ 0 < M 1 1) := by
  obtain ⟨g, hg, hg0, hg1, H⟩ := hM
  -- the denominators of the matrices at the beginning of the curve
  have hgm : Continuous fun t => (g t : Matrix (Fin 2) (Fin 2) ℝ) := continuous_subtype_val.comp hg
  have hgc (i j : Fin 2) : Continuous fun t => (g t i j : ℝ) :=
    (continuous_apply j).comp ((continuous_apply i).comp hgm)
  let d : C(ℝ, ℂ) := ⟨fun t => (g t 1 0 : ℝ) * (c 0 : ℂ) + (g t 1 1 : ℝ), by
    have h1 := hgc 1 0
    have h2 := hgc 1 1
    fun_prop⟩
  have hne (t : ℝ) : d t ≠ 0 := sl2_denom_ne_zero (g t) (c 0)
  have hd0 : Circle.exp 0 = Circle.unitDirection d hne 0 := by
    apply Circle.ext
    simp [Circle.coe_unitDirection, d, hg0]
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (Circle.unitDirection d hne) (0 : ℝ) (0 : ℝ) hd0
  have hθd (t : ℝ) : d t = (‖d t‖ : ℝ) * (Circle.exp (θ t) : ℂ) := by
    have h1 : Circle.exp (θ t) = Circle.unitDirection d hne t := congrFun hθ t
    rw [h1, Circle.coe_unitDirection]
    have h2 : (‖d t‖ : ℂ) ≠ 0 := by simpa using hne t
    field_simp
  -- twice the angle of the denominator compensates the angle of the velocity
  have key (t : Icc (0 : ℝ) 1) : Circle.exp (φ 0) = Circle.exp (2 * θ t + φ t) := by
    obtain ⟨-, μ, hμ, hv⟩ := H t t.2
    rw [deriv_sl2_smul_eq_iff (g t) c hd] at hv
    obtain ⟨r, hr, hrt⟩ := h t t.2
    obtain ⟨r₀, hr₀, hr0⟩ := h 0 (by simp)
    have h1 : ((g t 1 0 : ℝ) * (c 0 : ℂ) + (g t 1 1 : ℝ)) = d t := rfl
    rw [hrt, hr0, h1, hθd t] at hv
    have h2 : 0 < μ * ‖d t‖ ^ 2 * r := by
      have := norm_pos_iff.2 (hne t)
      positivity
    refine circle_eq_of_mul_eq hr₀ h2 (hv.trans ?_)
    rw [two_mul, Circle.exp_add, Circle.exp_add]
    push_cast
    ring
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (0 : ℝ) 1) (F := fun _ => φ 0)
    (G := fun t => 2 * θ t + φ t) continuous_const (by fun_prop) key
  have hm0 := hm ⟨0, by simp⟩
  have hm1 := hm ⟨1, by simp⟩
  simp only [hθ0] at hm0 hm1
  have hφ1 : φ 1 = φ 0 - 2 * θ 1 := by linarith
  -- at the end the denominator is real
  have hd1 : ((M 1 1 : ℝ) : ℂ) = (‖d 1‖ : ℝ) * (Circle.exp (θ 1) : ℂ) := by
    rw [← hθd]
    simp [d, hg1, h10]
  have hpos := norm_pos_iff.2 (hne 1)
  have h11 : M 1 1 ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero] at hd1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Circle.coe_ne_zero _) hd1.symm
  rcases lt_or_gt_of_ne h11 with h0 | h0
  · have h1 : Circle.exp (θ 1) = Circle.exp Real.pi := by
      refine circle_eq_of_mul_eq hpos (neg_pos.2 h0) (hd1.symm.trans ?_)
      simp [Circle.coe_exp]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨-(2 * n + 1), ?_, ?_⟩
    · rw [hφ1, hn]
      push_cast
      ring
    · simp [h0.le, parity_simps]
  · have h1 : Circle.exp (θ 1) = Circle.exp 0 := by
      refine circle_eq_of_mul_eq hpos h0 (hd1.symm.trans ?_)
      simp
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨-(2 * n), ?_, ?_⟩
    · rw [hφ1, hn]
      push_cast
      ring
    · simp [h0]

/-- The matrix of `SL(2, ℝ)` with given value and denominator at a point of the half-plane. -/
theorem exists_continuous_sl2 {X : Type*} [TopologicalSpace X] (z : ℍ) {w : X → ℍ}
    (hw : Continuous w) {D : X → ℂ} (hD : Continuous D) (h : ∀ x, ‖D x‖ ^ 2 * (w x).im = z.im) :
    ∃ g : X → SL(2, ℝ), Continuous g ∧ ∀ x, g x • z = w x ∧
      ((g x 1 0 : ℝ) : ℂ) * z + ((g x 1 1 : ℝ) : ℂ) = D x := by
  have hz := z.im_pos
  let A (x : X) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(w x * D x : ℂ).im / z.im, (w x * D x : ℂ).re - (w x * D x : ℂ).im / z.im * z.re;
      (D x).im / z.im, (D x).re - (D x).im / z.im * z.re]
  have hdet (x : X) : (A x).det = 1 := by
    have h1 := h x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    simp only [A, Matrix.det_fin_two_of, Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    field_simp
    linear_combination z.im * h1
  have hA : Continuous A := by
    have := UpperHalfPlane.continuous_coe.comp hw
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop
  have hden (x : X) : ((A x 1 0 : ℝ) : ℂ) * z + ((A x 1 1 : ℝ) : ℂ) = D x := by
    apply Complex.ext <;> simp [A]
    field_simp
  let g (x : X) : SL(2, ℝ) := ⟨A x, hdet x⟩
  refine ⟨g, hA.subtype_mk _, fun x => ⟨?_, hden x⟩⟩
  apply UpperHalfPlane.ext
  rw [sl2_smul_coe, div_eq_iff (sl2_denom_ne_zero (g x) z)]
  have e : ((A x 1 0 : ℝ) : ℂ) * z + ((A x 1 1 : ℝ) : ℂ) = D x := hden x
  change ((A x 0 0 : ℝ) : ℂ) * z + ((A x 0 1 : ℝ) : ℂ) = w x * (((A x 1 0 : ℝ) : ℂ) * z +
    ((A x 1 1 : ℝ) : ℂ))
  rw [e]
  apply Complex.ext <;> simp [A]
  field_simp

/-- Every regular curve of the half-plane has a matrix that follows its velocity. -/
theorem exists_isTangentLift {c : ℝ → ℍ} (hc : ContDiff ℝ 1 fun t => (c t : ℂ))
    (hreg : ∀ t, deriv (fun s => (c s : ℂ)) t ≠ 0) : ∃ M, IsTangentLift c M := by
  have hv : Continuous (deriv fun s => (c s : ℂ)) := hc.continuous_deriv le_rfl
  have hcc : Continuous c := continuous_of_coe c hc.continuous
  -- the quotient of the velocities at the beginning and at time `t`
  let r : C(ℝ, ℂ) := ⟨fun t => deriv (fun s => (c s : ℂ)) 0 / deriv (fun s => (c s : ℂ)) t,
    continuous_const.div hv hreg⟩
  have hr (t : ℝ) : r t ≠ 0 := div_ne_zero (hreg 0) (hreg t)
  have hr0 : Circle.exp 0 = Circle.unitDirection r hr 0 := by
    apply Circle.ext
    have : r 0 = 1 := div_self (hreg 0)
    simp [Circle.coe_unitDirection, this]
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (Circle.unitDirection r hr) (0 : ℝ) (0 : ℝ) hr0
  have him (t : ℝ) : 0 < (c 0).im / (c t).im := div_pos (c 0).im_pos (c t).im_pos
  let D (t : ℝ) : ℂ := (√((c 0).im / (c t).im) : ℝ) * (Circle.exp (θ t / 2) : ℂ)
  have hD : Continuous D := by
    have h1 : Continuous fun t => (c 0).im / (c t).im :=
      continuous_const.div (UpperHalfPlane.continuous_im.comp hcc) fun t => (c t).im_pos.ne'
    fun_prop
  obtain ⟨g, hg, H⟩ := exists_continuous_sl2 (c 0) hcc hD fun t => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (him t).le,
      div_mul_cancel₀ _ (c t).im_pos.ne']
  refine ⟨g 1, g, hg, ?_, rfl, fun t _ => ⟨(H t).1, ‖r t‖ * ((c t).im / (c 0).im), ?_, ?_⟩⟩
  · have h1 : D 0 = 1 := by simp [D, hθ0, (c 0).im_pos.ne']
    obtain ⟨h2, h3⟩ := H 0
    rw [h1] at h3
    obtain h | h := sl2_eq_one_or_neg_one_of_fix (g 0) (c 0) h2 1 one_pos (by simp [h3])
    · exact h
    · rw [h] at h3
      norm_num at h3
  · have := norm_pos_iff.2 (hr t)
    have := (c t).im_pos
    have := (c 0).im_pos
    positivity
  · rw [deriv_sl2_smul_eq_iff _ _ (differentiableAt_of_deriv_ne_zero (hreg 0)), (H t).2]
    have h1 : (Circle.exp (θ t) : ℂ) = r t / ‖r t‖ := congrArg Subtype.val (congrFun hθ t)
    have h2 : D t ^ 2 = ((c 0).im / (c t).im : ℝ) * (r t / ‖r t‖) := by
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (him t).le, ← h1, ← Circle.coe_pow,
        ← Circle.exp_nsmul, nsmul_eq_mul]
      congr 3
      push_cast
      ring
    have h3 : r t * deriv (fun s => (c s : ℂ)) t = deriv (fun s => (c s : ℂ)) 0 :=
      div_mul_cancel₀ _ (hreg t)
    have h4 : ((c t).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (c t).im_pos.ne'
    have h5 : ((c 0).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (c 0).im_pos.ne'
    have h6 : (‖r t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hr t))
    rw [h2, ← h3]
    push_cast
    field_simp

end Teichmuller
