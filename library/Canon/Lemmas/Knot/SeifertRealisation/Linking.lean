import Canon.Lemmas.Knot.CurlTranslate
import Canon.Lemmas.Knot.SeifertRealisation.Loops
import Canon.Lemmas.Knot.SeifertRealisation.Twists

/-!
# Linking numbers with ellipses around strips

An ellipse around some of the strips of the surface `x z = p y`, in the plane `x = 0`, misses the
surface if it is high enough.  It links a loop through two neighbouring strips once if it separates
them, and not at all otherwise.

## Main results

* `Knot.SeifertRealisation.gapEllipse_notMem_surface`: the ellipses miss the surface.
* `Knot.SeifertRealisation.curveLinkingNumber_gapEllipse_loopCurve`: the linking numbers.
-/

open Set Knot.CrossingTwist
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertRealisation

/-- A convex combination of numbers beyond a bound is beyond it. -/
theorem lt_combination {s y z b : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hy : b < y) (hz : b < z) :
    b < (1 - s) * y + s * z := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using hy
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hy).le, mul_pos h0 (sub_pos.2 hz)]

/-- **A curve through an ellipse.**  A closed curve that crosses the plane of an ellipse once inside
and once beyond the end of its axis links the ellipse once. -/
theorem linkingIntegral_ellipse {m a b : ℝ} (hab : 0 < a * b) {X Z : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hZ : ContDiff ℝ ∞ Z) (hXp : Function.Periodic X (2 * Real.pi))
    (hZp : Function.Periodic Z (2 * Real.pi)) (hX0 : ∀ t, 0 < X t) {c h : ℝ}
    (h0 : |(c - h - m) * a| < a ^ 2) (h1 : a ^ 2 < (c + h - m) * a) :
    linkingIntegral (ellipse 0 m a 0 b)
      (fun t => !₂[X t * Real.sin t, c - h * Real.cos t, Z t * Real.sin t]) = 4 * Real.pi := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => !₂[X t * Real.sin t, c - h * Real.cos t, Z t * Real.sin t] with hγ
  set M : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => !₂[Real.sin t, m + a * (1 - Real.cos t / 9), 0] with hM
  have hγs : ContDiff ℝ ∞ γ := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact hX.mul Real.contDiff_sin
    · exact contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)
    · exact hZ.mul Real.contDiff_sin
  have hMs : ContDiff ℝ ∞ M := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact Real.contDiff_sin
    · exact contDiff_const.add
        (contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.div_const 9)))
    · exact contDiff_const
  have hγp : Function.Periodic γ (2 * Real.pi) := fun t => by simp [hγ, hXp t, hZp t]
  have hMp : Function.Periodic M (2 * Real.pi) := fun t => by simp [hM]
  have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have ha : 0 < a ^ 2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hab.ne')
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => ellipse 0 m a 0 b)
    (g₂ := fun u t => (1 - Real.smoothTransition u) • γ t + Real.smoothTransition u • M t)
    ((contDiff_ellipse.comp contDiff_snd).of_le ENat.LEInfty.out)
    ((((contDiff_const.sub hσ).smul (hγs.comp contDiff_snd)).add
      (hσ.smul (hMs.comp contDiff_snd))).of_le ENat.LEInfty.out)
    (fun _ => periodic_ellipse) (fun u t => by simp only [hγp t, hMp t])
    (fun u s t he => by
      set σ := Real.smoothTransition u
      have hσ0 : 0 ≤ σ := Real.smoothTransition.nonneg u
      have hσ1 : σ ≤ 1 := Real.smoothTransition.le_one u
      have e0 : 0 = (1 - σ) * (X t * Real.sin t) + σ * Real.sin t :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
      have e1 : m + a * Real.cos s =
          (1 - σ) * (c - h * Real.cos t) + σ * (m + a * (1 - Real.cos t / 9)) :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he
      have e2 : 0 + b * Real.sin s = (1 - σ) * (Z t * Real.sin t) + σ * 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
      have ht : Real.sin t = 0 :=
        (mul_eq_zero.1 (by linarith : ((1 - σ) * X t + σ * 1) * Real.sin t = 0)).resolve_left
          (lt_combination hσ0 hσ1 (hX0 t) one_pos).ne'
      rw [ht, mul_zero, mul_zero, mul_zero, add_zero, zero_add] at e2
      have hs : Real.sin s = 0 :=
        (mul_eq_zero.1 e2).resolve_left (right_ne_zero_of_mul hab.ne')
      have e3 : a ^ 2 * Real.cos s = (1 - σ) * ((c - h * Real.cos t - m) * a) +
          σ * (a ^ 2 * (1 - Real.cos t / 9)) := by
        linear_combination a * e1
      rw [abs_lt] at h0
      rcases Real.sin_eq_zero_iff_cos_eq.1 ht with ht | ht <;> rw [ht] at e3
      · have h4 := lt_combination hσ0 hσ1 (b := -a ^ 2) (y := (c - h * 1 - m) * a)
          (z := a ^ 2 * (1 - 1 / 9)) (by linarith) (by linarith)
        have h5 := lt_combination hσ0 hσ1 (b := -a ^ 2) (y := -((c - h * 1 - m) * a))
          (z := -(a ^ 2 * (1 - 1 / 9))) (by linarith) (by linarith)
        rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hs | hs <;> rw [hs] at e3 <;> linarith
      · have h4 := lt_combination hσ0 hσ1 (b := a ^ 2) (y := (c - h * -1 - m) * a)
          (z := a ^ 2 * (1 - -1 / 9)) (by linarith) (by linarith)
        rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hs | hs <;> rw [hs] at e3 <;> linarith) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add] at key
  refine key.trans ?_
  have h2 := linkingIntegral_meridianCurve (contDiff_ellipseChart (δ := 1) (x := 0) (m := m)
    (h := 0)) (ellipseChart_injective one_pos hab).injOn (det_fderiv_ellipseChart_pos one_pos hab)
    one_pos le_rfl
  rw [← linkingIntegral_comp_add (Link.periodic _ 0) (periodic_meridianCurve 1) 0
    (-(Real.pi / 2))] at h2
  convert h2 using 2
  · funext t
    rw [add_zero, coreKnot_apply, ellipseChart_tubeMap]
  · funext t
    have hre : (Complex.exp ((t + -(Real.pi / 2) : ℝ) * Complex.I)).re = Real.sin t := by
      rw [Complex.exp_ofReal_mul_I_re, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
    have him : (Complex.exp ((t + -(Real.pi / 2) : ℝ) * Complex.I)).im = -Real.cos t := by
      rw [Complex.exp_ofReal_mul_I_im, ← sub_eq_add_neg, Real.sin_sub_pi_div_two]
    rw [meridianCurve, Complex.ofReal_one, one_mul, tubeMap, hre, him, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one, ellipseChart_axisPoint, Complex.ofReal_re,
      Complex.ofReal_im]
    ext i
    fin_cases i <;> simp [hM]
    ring

variable {n : ℕ}

/-- An ellipse around strips, with its ends between the strips. -/
theorem gapEllipse_notMem_surface (i j : Fin n) (hij : i < j) (t : ℝ) :
    gapEllipse (fun k => k - 1 / 2) 0 (2 * n) i j t ∉ surface n := by
  rintro ⟨h1, h2⟩
  have h3 : profile n ((i - 1 / 2 + (j - 1 / 2)) / 2 + (j - 1 / 2 - (i - 1 / 2)) / 2 * Real.cos t) =
      0 := h1.symm.trans (zero_mul _)
  have h4 : (0 : ℝ) ^ 2 + (0 + 2 * n * Real.sin t) ^ 2 ≤ 2 := h2
  obtain ⟨k, hk, hk'⟩ := profile_eq_zero_iff.1 h3
  have hs := Real.sin_sq_add_cos_sq t
  have h5 : ((j : ℝ) - i) ^ 2 * Real.sin t ^ 2 =
      ((2 * ((k : ℤ) - i) + 1) * (2 * ((j : ℤ) - k) - 1) : ℤ) := by
    push_cast
    linear_combination ((j : ℝ) - i) ^ 2 * hs -
      2 * ((j - i) * Real.cos t + (2 * k + 1 - i - j)) * hk'
  have h6 : (1 : ℤ) ≤ (2 * ((k : ℤ) - i) + 1) * (2 * ((j : ℤ) - k) - 1) := by
    have h7 : (0 : ℤ) ≤ (2 * ((k : ℤ) - i) + 1) * (2 * ((j : ℤ) - k) - 1) := by
      exact_mod_cast h5 ▸ (by positivity : 0 ≤ ((j : ℝ) - i) ^ 2 * Real.sin t ^ 2)
    have h8 := mul_ne_zero (by omega : 2 * ((k : ℤ) - i) + 1 ≠ 0)
      (by omega : 2 * ((j : ℤ) - k) - 1 ≠ 0)
    omega
  have h7 : (1 : ℝ) ≤ ((j : ℝ) - i) ^ 2 * Real.sin t ^ 2 := h5 ▸ by exact_mod_cast h6
  have h8 : ((j : ℝ) - i) ^ 2 ≤ n ^ 2 := by
    have h9 : (i : ℝ) < j := by exact_mod_cast hij
    have h10 : (j : ℝ) ≤ n := by exact_mod_cast j.2.le
    exact pow_le_pow_left₀ (by linarith) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℕ))]) 2
  nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg (Real.sin t))]

/-- **The linking numbers** of the ellipses around strips with the loops through two neighbouring
strips. -/
theorem curveLinkingNumber_gapEllipse_loopCurve {i j : Fin n} (hij : i < j) {b : ℝ} (hb : 0 < b)
    {l : ℕ} {x z : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hz : ContDiff ℝ ∞ z)
    (hxp : Function.Periodic x (2 * Real.pi)) (hzp : Function.Periodic z (2 * Real.pi))
    (hx0 : ∀ t, 0 < x t) :
    curveLinkingNumber (gapEllipse (fun k => k - 1 / 2) 0 b i j) (loopCurve l x z) =
      (if l + 1 = j then 1 else 0) - if l + 1 = i then 1 else 0 := by
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hlp := periodic_loopCurve l hxp hzp
  have hls := contDiff_loopCurve l hx hz
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq ?_
  rw [gapEllipse]
  set m : ℝ := (i - 1 / 2 + (j - 1 / 2)) / 2 with hm
  set a : ℝ := (j - 1 / 2 - (i - 1 / 2)) / 2 with ha
  have ha0 : 1 / 2 ≤ a := by linarith
  have hab : 0 < a * b := mul_pos (by linarith) hb
  by_cases hj : l + 1 = j
  · have hj' : (l : ℝ) + 1 = m + a + 1 / 2 := by
      rw [hm, ha, ← Nat.cast_add_one, hj]
      ring
    rw [if_pos hj, if_neg (by omega), sub_zero, Int.cast_one, mul_one]
    have h := linkingIntegral_ellipse hab hx hz hxp hzp hx0 (m := m) (c := l + 1 / 2) (h := 1 / 2)
      (abs_lt.2 ⟨by nlinarith, by nlinarith⟩) (by nlinarith)
    convert h using 2
    funext t
    ext k
    fin_cases k <;> simp [loopCurve]
    ring
  by_cases hi : l + 1 = i
  · have hi' : (l : ℝ) + 1 = m - a + 1 / 2 := by
      rw [hm, ha, ← Nat.cast_add_one, hi]
      ring
    rw [if_neg hj, if_pos hi, zero_sub]
    have h := linkingIntegral_ellipse (a := -a) (b := -b) (m := m) (by linarith)
      (X := fun t => x (Real.pi - t)) (Z := fun t => z (Real.pi - t))
      (hx.comp (contDiff_const.sub contDiff_id)) (hz.comp (contDiff_const.sub contDiff_id))
      (fun t => (congrArg x (sub_sub _ _ _).symm).trans (hxp.sub_eq _))
      (fun t => (congrArg z (sub_sub _ _ _).symm).trans (hzp.sub_eq _))
      (fun t => hx0 _) (c := l + 1 / 2) (h := -(1 / 2))
      (abs_lt.2 ⟨by nlinarith, by nlinarith⟩) (by nlinarith)
    have h1 := linkingIntegral_comp_add
      (periodic_ellipse (x := 0) (m := m) (a := a) (h := 0) (b := b))
      (c₂ := fun t => loopCurve l x z (-t))
      (fun t => (congrArg _ (neg_add' _ _)).trans (hlp.sub_eq _)) Real.pi (-Real.pi)
    rw [linkingIntegral_comp_neg_right _ hlp] at h1
    push_cast
    rw [mul_neg_one, ← h, ← neg_eq_iff_eq_neg, ← h1]
    congr 1
    · funext t
      ext k
      fin_cases k <;> simp [ellipse]
    · funext t
      rw [neg_add, neg_neg, neg_add_eq_sub]
      ext k
      fin_cases k <;> simp [loopCurve]
      ring
  · rw [if_neg hj, if_neg hi, sub_zero, Int.cast_zero, mul_zero]
    have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition x.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => ellipse 0 m a 0 b)
      (g₂ := fun u t => (1 - Real.smoothTransition u) • loopCurve l x z t +
        Real.smoothTransition u • !₂[0, (l + 1 / 2 : ℝ), 0])
      ((contDiff_ellipse.comp contDiff_snd).of_le ENat.LEInfty.out)
      ((((contDiff_const.sub hσ).smul (hls.comp contDiff_snd)).add
        (hσ.smul contDiff_const)).of_le ENat.LEInfty.out)
      (fun _ => periodic_ellipse) (fun u t => by simp only [hlp t])
      (fun u s t he => by
        set σ := Real.smoothTransition u
        have hσ0 : 0 ≤ σ := Real.smoothTransition.nonneg u
        have hσ1 : σ ≤ 1 := Real.smoothTransition.le_one u
        have e0 : 0 = (1 - σ) * (x t * Real.sin t) + σ * 0 :=
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
        have e1 : m + a * Real.cos s =
            (1 - σ) * (l + (1 - Real.cos t) / 2) + σ * (l + 1 / 2) :=
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he
        have e2 : 0 + b * Real.sin s = (1 - σ) * (z t * Real.sin t) + σ * 0 :=
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
        have ht : (1 - σ) * Real.sin t = 0 := (mul_eq_zero.1
          (by linarith : x t * ((1 - σ) * Real.sin t) = 0)).resolve_left (hx0 t).ne'
        have hs : Real.sin s = 0 := (mul_eq_zero.1 (by linear_combination e2 + z t * ht :
          b * Real.sin s = 0)).resolve_left hb.ne'
        have h1 : |(1 - σ) * Real.cos t| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hσ1)]
          exact mul_le_one₀ (sub_le_self _ hσ0) (abs_nonneg _) (Real.abs_cos_le_one t)
        rw [abs_le] at h1
        have h2 : ∀ k : ℕ, (k : ℝ) - 1 / 2 =
            (1 - σ) * (l + (1 - Real.cos t) / 2) + σ * (l + 1 / 2) → l + 1 = k := fun k hk => by
          have h3 : (l : ℝ) < k := by linarith [h1.2]
          have h4 : (k : ℝ) < l + 2 := by linarith [h1.1]
          have h5 : l < k := by exact_mod_cast h3
          have h6 : k < l + 2 := by exact_mod_cast h4
          omega
        rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hs | hs <;> rw [hs] at e1
        · exact hj (h2 j (by linarith))
        · exact hi (h2 i (by linarith))) 0 1
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul, zero_smul,
      add_zero, sub_self, zero_add] at key
    exact key.trans (linkingIntegral_const_right _ _)

end Knot.SeifertRealisation
