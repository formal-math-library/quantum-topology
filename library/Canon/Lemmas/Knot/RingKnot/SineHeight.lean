/-
Unknotted curves over the sine and curves with nearby velocity.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Jacobi.Convergence.Chord
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Unknotted curves over the sine

A closed curve whose first coordinate is an increasing function of `sin t` meets each plane normal
to that axis at two parameters at most, symmetric about `π / 2`.  If its other two coordinates are
`cos t` times a plane vector `W (sin t)` that is never zero, it is unknotted: the path `W` shrinks
to a point and then turns to a fixed vector.

A curve whose velocity is uniformly near to that of a knot is a knot isotopic to it.

## Main results

* `Knot.isUnknot_of_eq_sineCurve`: the curves over the sine are unknots.
* `Knot.exists_pos_isotopic_of_deriv_near`: nearby velocities give isotopic knots.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Knot

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The curve over the sine with bend `k` and plane path `W`. -/
def sineCurve (k : ℝ) (W : ℝ → ℂ) (t : ℝ) : E3 :=
  !₂[sin t + k * sin t ^ 2 / 4, cos t * (W (sin t)).re, cos t * (W (sin t)).im]

theorem contDiff_uncurry_sineCurve {k : ℝ → ℝ} {W : ℝ → ℝ → ℂ} {τ : ℝ → ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2)
    (hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => sineCurve (k p.1) (W p.1) (τ p.1 p.2) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (τ p.1 p.2) := contDiff_sin.comp hτ
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos (τ p.1 p.2) := contDiff_cos.comp hτ
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 (sin (τ p.1 p.2)) :=
    hW.comp (contDiff_fst.prodMk hs)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa [sineCurve] using hs.add (((hk.comp contDiff_fst).mul (hs.pow 2)).div_const 4)
  · simpa [sineCurve] using hc.mul (Complex.reCLM.contDiff.comp hw)
  · simpa [sineCurve] using hc.mul (Complex.imCLM.contDiff.comp hw)

theorem periodic_sineCurve (k : ℝ) (W : ℝ → ℂ) :
    Function.Periodic (sineCurve k W) (2 * π) := fun t => by
  simp [sineCurve, sin_add_two_pi, cos_add_two_pi]

variable {k : ℝ} {W : ℝ → ℂ}

theorem deriv_sineCurve_ne_zero (hk : k ∈ Icc (0 : ℝ) 1) (hW : Differentiable ℝ W)
    (hW0 : ∀ s ∈ Icc (-1 : ℝ) 1, W s ≠ 0) (t : ℝ) : deriv (sineCurve k W) t ≠ 0 := by
  have hd : DifferentiableAt ℝ (sineCurve k W) t := by
    rw [differentiableAt_piLp]
    intro i
    fin_cases i <;> simp [sineCurve] <;> fun_prop
  intro h0
  have hi : ∀ i : Fin 3, HasDerivAt (fun t => sineCurve k W t i) 0 t := fun i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).congr_deriv (by rw [h0]; exact map_zero _)
  have hx : HasDerivAt (fun t => sineCurve k W t 0) (cos t * (1 + k * sin t / 2)) t := by
    have h := (hasDerivAt_sin t).add ((((hasDerivAt_sin t).pow 2).const_mul k).div_const 4)
    exact (h.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [sineCurve])
  have hc : cos t = 0 := by
    refine (mul_eq_zero.1 (hx.unique (hi 0))).resolve_right ?_
    nlinarith [hk.1, hk.2, neg_one_le_sin t]
  have hWs : HasDerivAt (fun t => W (sin t)) (cos t • deriv W (sin t)) t :=
    (hW _).hasDerivAt.scomp t (hasDerivAt_sin t)
  have hy : HasDerivAt (fun t => sineCurve k W t 1) (-sin t * (W (sin t)).re) t := by
    have h := (hasDerivAt_cos t).mul (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hWs)
    exact (h.congr_deriv (by simp [hc])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [sineCurve])
  have hz : HasDerivAt (fun t => sineCurve k W t 2) (-sin t * (W (sin t)).im) t := by
    have h := (hasDerivAt_cos t).mul (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hWs)
    exact (h.congr_deriv (by simp [hc])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [sineCurve])
  have hs : sin t ≠ 0 := fun e => by
    have := sin_sq_add_cos_sq t
    simp [e, hc] at this
  refine hW0 _ ⟨neg_one_le_sin t, sin_le_one t⟩ (Complex.ext ?_ ?_)
  · simpa using (mul_eq_zero.1 (hy.unique (hi 1))).resolve_left (neg_ne_zero.2 hs)
  · simpa using (mul_eq_zero.1 (hz.unique (hi 2))).resolve_left (neg_ne_zero.2 hs)

theorem sineCurve_injective (hk : k ∈ Icc (0 : ℝ) 1)
    (hW0 : ∀ s ∈ Icc (-1 : ℝ) 1, W s ≠ 0) {a b : ℝ} (h : sineCurve k W a = sineCurve k W b) :
    ∃ j : ℤ, a - b = j * (2 * π) := by
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp [sineCurve] at h0 h1 h2
  have hs : sin a = sin b := by
    have h' : (sin a - sin b) * (1 + k * (sin a + sin b) / 4) = 0 := by linear_combination h0
    refine sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right ?_)
    nlinarith [hk.1, hk.2, neg_one_le_sin a, neg_one_le_sin b]
  have hc : cos a = cos b := by
    rw [← hs] at h1 h2
    by_contra hne
    exact hW0 _ ⟨neg_one_le_sin a, sin_le_one a⟩ (Complex.ext
      ((mul_eq_mul_right_iff.1 h1).resolve_left hne) ((mul_eq_mul_right_iff.1 h2).resolve_left hne))
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc hs)
  exact ⟨j, by linear_combination hj⟩

/-- **The curves over the sine are unknots.** -/
theorem isUnknot_of_eq_sineCurve {K : Link 𝓘(ℝ, E3) E3 1} (hk : k ∈ Icc (0 : ℝ) 1)
    (hW : ContDiff ℝ ∞ W) (hW0 : ∀ s ∈ Icc (-1 : ℝ) 1, W s ≠ 0)
    (hK : ∀ t, K 0 t = sineCurve k W t) : K.IsUnknot := by
  set ζ := Complex.log (-1 / W 0) with hζ
  set Wv : ℝ → ℝ → ℂ := fun v s => Complex.exp (v • ζ) * W ((1 - v) * s)
  have hWs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Wv p.1 p.2 :=
    (contDiff_fst.smul contDiff_const).cexp.mul
      (hW.comp ((contDiff_const.sub contDiff_fst).mul contDiff_snd))
  have hmem : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, Wv v s ≠ 0 := fun v hv s hs =>
    mul_ne_zero (Complex.exp_ne_zero _) (hW0 _
      ⟨by nlinarith [hv.1, hv.2, hs.1, hs.2], by nlinarith [hv.1, hv.2, hs.1, hs.2]⟩)
  have hkv : ∀ v ∈ Icc (0 : ℝ) 1, (1 - v) * k ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨mul_nonneg (by linarith [hv.2]) hk.1,
      mul_le_one₀ (by linarith [hv.1]) hk.1 hk.2⟩
  have hd : ∀ v, Differentiable ℝ (Wv v) := fun v =>
    (hWs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  refine Link.isotopic_of_curveFamily _ _
    (fun v _ t => sineCurve ((1 - v) * k) (Wv v) (t + v * (π / 2)))
    (fun _ => contDiff_uncurry_sineCurve (k := fun v => (1 - v) * k) (W := Wv)
      (τ := fun v t => t + v * (π / 2)) ((contDiff_const.sub contDiff_id).mul contDiff_const) hWs
      (contDiff_snd.add (contDiff_fst.mul contDiff_const)))
    (fun v _ _ t => ?_) (fun v hv _ t => ?_) (fun v hv i j a b h => ?_) (fun i t => ?_)
    (fun i t => ?_)
  · show sineCurve _ (Wv v) (t + 2 * π + v * (π / 2)) = _
    rw [add_right_comm]
    exact periodic_sineCurve _ _ _
  · rw [deriv_comp_add_const]
    exact deriv_sineCurve_ne_zero (hkv v hv) (hd v) (hmem v hv) _
  · obtain ⟨j', hj'⟩ := sineCurve_injective (hkv v hv) (hmem v hv) h
    exact ⟨Subsingleton.elim _ _, j', by linear_combination hj'⟩
  · rw [Subsingleton.elim i 0, hK]
    simp [sineCurve, Wv]
  · have h1 : Wv 1 = fun _ => (-1 : ℂ) := by
      funext s
      have h0 : W 0 ≠ 0 := hW0 0 ⟨by norm_num, by norm_num⟩
      simp only [Wv, one_smul, sub_self, zero_mul]
      rw [hζ, Complex.exp_log (div_ne_zero (by simp) h0), div_mul_cancel₀ _ h0]
    show sineCurve ((1 - 1) * k) (Wv 1) (t + 1 * (π / 2)) = unknotCurve t
    rw [h1]
    ext l
    fin_cases l <;> simp [sineCurve, unknotCurve, sin_add_pi_div_two, cos_add_pi_div_two]

/-- **Nearby velocities give isotopic knots.** -/
theorem exists_pos_isotopic_of_deriv_near (K₀ : Link 𝓘(ℝ, E3) E3 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ → E3, ContDiff ℝ ∞ γ → Function.Periodic γ (2 * π) →
      (∀ t, ‖deriv γ t - deriv (K₀ 0) t‖ ≤ ε) →
        ∃ K : Link 𝓘(ℝ, E3) E3 1, (∀ t, K 0 t = γ t) ∧ K₀.IsotopicB K := by
  have hπ := pi_pos
  obtain ⟨b, hb, hbound⟩ := Jacobi.Convergence.exists_chord_bounds (K₀.contDiff 0)
    (K₀.periodic 0) (K₀.deriv_ne_zero 0) fun u v h => (K₀.injective h).2
  refine ⟨b / 2, half_pos hb, fun γ hγ hp hnear => ?_⟩
  set D : ℝ → E3 := fun t => γ t - K₀ 0 t
  have hγd := hγ.differentiable (by simp)
  have hKd := (K₀.contDiff 0).differentiable (by simp)
  have hlip : ∀ u v, ‖D v - D u‖ ≤ b / 2 * ‖v - u‖ := fun u v =>
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => (hγd x).sub (hKd x))
      (fun x _ => by rw [deriv_fun_sub (hγd x) (hKd x)]; exact hnear x) (mem_univ u) (mem_univ v)
  -- immersed and injective along the segment
  have himm : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t,
      (1 - a) • deriv (K₀ 0) t + a • deriv γ t ≠ 0 := by
    intro a ha t h
    have h1 : b ≤ ‖deriv (K₀ 0) t‖ := by
      simpa [Jacobi.Convergence.chord] using (hbound t 0 (by simpa using hπ.le)).1
    have h2 : deriv (K₀ 0) t = -(a • (deriv γ t - deriv (K₀ 0) t)) :=
      eq_neg_of_add_eq_zero_left (by rw [← h]; module)
    rw [h2, norm_neg, norm_smul, norm_of_nonneg ha.1] at h1
    nlinarith [hnear t, norm_nonneg (deriv γ t - deriv (K₀ 0) t), ha.2]
  have hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ u v,
      (1 - a) • K₀ 0 u + a • γ u = (1 - a) • K₀ 0 v + a • γ v →
        ∃ j : ℤ, u - v = j * (2 * π) := by
    intro a ha u v h
    refine ⟨toIocDiv two_pi_pos (-π) (u - v), ?_⟩
    set δ := toIocMod two_pi_pos (-π) (u - v) with hδ
    set j := toIocDiv two_pi_pos (-π) (u - v)
    have hdec : u - v = δ + j * (2 * π) := by
      have := toIocMod_add_toIocDiv_zsmul two_pi_pos (-π) (u - v)
      rw [zsmul_eq_mul] at this
      exact this.symm
    have hmem := toIocMod_mem_Ioc two_pi_pos (-π) (u - v)
    have hδπ : |δ| ≤ π := abs_le.2 ⟨hmem.1.le, hmem.2.trans (by linarith)⟩
    have hu : u = v + δ + j * (2 * π) := by linarith
    have e : ∀ f : ℝ → E3, Function.Periodic f (2 * π) → f u = f (v + δ) := fun f hf => by
      rw [hu]
      exact hf.int_mul j _
    rw [e _ (K₀.periodic 0), e _ hp] at h
    have h3 : δ • Jacobi.Convergence.chord (K₀ 0) (v, δ) = -(a • (D (v + δ) - D v)) := by
      rw [Jacobi.Convergence.smul_chord (K₀.contDiff 0), ← sub_eq_zero]
      rw [← sub_eq_zero] at h
      rw [← h]
      simp only [D]
      module
    have h4 := congrArg norm h3
    rw [norm_smul, norm_neg, norm_smul, norm_of_nonneg ha.1, Real.norm_eq_abs] at h4
    have h5 := hlip v (v + δ)
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h5
    have h6 : |δ| = 0 := by
      nlinarith [mul_le_mul_of_nonneg_left (hbound v δ hδπ).1 (abs_nonneg δ), ha.1, ha.2,
        norm_nonneg (D (v + δ) - D v), abs_nonneg δ]
    linarith [abs_eq_zero.1 h6]
  refine ⟨Link.ofContDiff (fun _ => γ) (fun _ => hγ) (fun _ => hp)
    (fun _ t => by simpa using himm 1 ⟨zero_le_one, le_rfl⟩ t)
    (fun i l u v h => ⟨Subsingleton.elim _ _,
      hinj 1 ⟨zero_le_one, le_rfl⟩ u v (by simpa using h)⟩), fun t => rfl, ?_⟩
  refine Link.isotopic_of_curveFamily _ _ (fun a _ t => (1 - a) • K₀ 0 t + a • γ t)
    (fun _ => ((contDiff_const.sub contDiff_fst).smul ((K₀.contDiff 0).comp contDiff_snd)).add
      (contDiff_fst.smul (hγ.comp contDiff_snd)))
    (fun a _ _ t => by show _ • K₀ 0 (t + 2 * π) + _ • γ (t + 2 * π) = _
                       rw [K₀.periodic 0 t, hp t])
    (fun a ha _ t => ?_) (fun a ha i l u v h => ⟨Subsingleton.elim _ _, hinj a ha u v h⟩)
    (fun i t => by simp [Subsingleton.elim i 0]) (fun i t => by simp [Link.ofContDiff])
  rw [deriv_fun_add ((hKd t).fun_const_smul _) ((hγd t).fun_const_smul _),
    deriv_fun_const_smul _ (hKd t), deriv_fun_const_smul _ (hγd t)]
  exact himm a ha t

end Knot

end
