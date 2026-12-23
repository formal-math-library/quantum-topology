/-
The rotation lemma for curves with one maximum of the height.
-/
import Canon.Lemmas.Knot.OneBridge.Arcs
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Homotopy.Lifting

/-!
# The rotation lemma for one-bridge curves

Let `(x, y, z)` be a closed regular embedded curve in space whose height `z` rises on an arc
`(a, b)` of the period and falls on the complementary arc `(b, a + 2π)`.  Each level between the
bottom and the top meets the curve in two points, one on each arc, and the horizontal vector
from the falling point to the rising point never vanishes; suitably normalised it extends
continuously to the bottom and to the top, where it becomes the velocity and its opposite.  A
continuous choice of its argument is approximated by a polynomial `P` in the height, and rotating
the level of height `h` by the angle `-P h` turns all these vectors into the right half plane.
This is `Knot.OneBridge.exists_rotation`.

The ingredients are a continuous inverse on the whole line of a strictly monotone function on a
compact interval, the mean slope `Knot.OneBridge.meanSlope` of a function between two points as a
jointly continuous function of the points, the lifting of maps from the line through the complex
exponential, and the Weierstrass approximation theorem.
-/

open Set Filter

namespace Knot

namespace OneBridge

/-- A continuous strictly increasing function on a compact interval has a continuous inverse
defined on the whole real line. -/
theorem exists_continuous_inverse_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ∈ Icc a b, g (f t) = t) ∧
      ∀ h ∈ Icc (f a) (f b), g h ∈ Icc a b ∧ f (g h) = h := by
  set κ : ℝ → ℝ := fun t => max a (min t b) with hκ
  have hκc : Continuous κ := continuous_const.max (continuous_id.min continuous_const)
  have hκmem : ∀ t, κ t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hκid : ∀ t ∈ Icc a b, κ t = t := by
    intro t ht
    simp [hκ, ht.1, ht.2]
  have hκmono : Monotone κ := fun s t hst => max_le_max le_rfl (min_le_min hst le_rfl)
  have hsub : ∀ s t, s ≤ t → s - κ s ≤ t - κ t := by
    intro s t hst
    simp only [hκ, max_def, min_def]
    split_ifs <;> linarith
  set F : ℝ → ℝ := fun t => f (κ t) + (t - κ t) with hF
  have hFc : Continuous F :=
    (hf.comp_continuous hκc hκmem).add (continuous_id.sub hκc)
  have hFmono : StrictMono F := by
    intro s t hst
    rcases (hκmono hst.le).eq_or_lt with h | h
    · simp only [hF, h]
      linarith
    · have h1 := hmono (hκmem s) (hκmem t) h
      have h2 := hsub s t hst.le
      simp only [hF]
      linarith
  have hfa : ∀ t, f a ≤ f (κ t) := fun t =>
    hmono.monotoneOn (left_mem_Icc.2 hab) (hκmem t) (hκmem t).1
  have hfb : ∀ t, f (κ t) ≤ f b := fun t =>
    hmono.monotoneOn (hκmem t) (right_mem_Icc.2 hab) (hκmem t).2
  have htop : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono (f := fun t => t + (f a - b)) (fun t => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_id)
    have := hfa t
    have := (hκmem t).2
    simp only [hF]
    linarith
  have hbot : Tendsto F atBot atBot := by
    refine tendsto_atBot_mono (fun t => ?_ : ∀ t, F t ≤ t + (f b - a))
      (tendsto_atBot_add_const_right _ _ tendsto_id)
    have := hfb t
    have := (hκmem t).1
    simp only [hF]
    linarith
  have hsurj : Function.Surjective F := hFc.surjective htop hbot
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F hFmono hsurj with he
  have heF : ∀ t, e t = F t := fun t => rfl
  have hFf : ∀ t ∈ Icc a b, F t = f t := by
    intro t ht
    simp [hF, hκid t ht]
  have hleft : ∀ t ∈ Icc a b, e.symm (f t) = t := by
    intro t ht
    rw [← hFf t ht, ← heF, e.symm_apply_apply]
  refine ⟨e.symm, e.symm.continuous, hleft, fun h hh => ?_⟩
  have hmem : e.symm h ∈ Icc a b := by
    constructor
    · rw [← hleft a (left_mem_Icc.2 hab)]
      exact e.symm.monotone hh.1
    · rw [← hleft b (right_mem_Icc.2 hab)]
      exact e.symm.monotone hh.2
  exact ⟨hmem, by rw [← hFf _ hmem, ← heF, e.apply_symm_apply]⟩

/-- A continuous strictly decreasing function on a compact interval has a continuous inverse
defined on the whole real line. -/
theorem exists_continuous_inverse_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ∈ Icc a b, g (f t) = t) ∧
      ∀ h ∈ Icc (f b) (f a), g h ∈ Icc a b ∧ f (g h) = h := by
  obtain ⟨g, hg, hl, hr⟩ := exists_continuous_inverse_of_strictMonoOn (f := fun t => -f t) hab
    hf.neg hanti.neg
  refine ⟨fun h => g (-h), hg.comp continuous_neg, fun t ht => hl t ht, fun h hh => ?_⟩
  have := hr (-h) ⟨neg_le_neg hh.2, neg_le_neg hh.1⟩
  exact ⟨this.1, by linarith [this.2]⟩

/-- The mean slope of `f` between `p` and `q`, as the average of the derivative over the segment:
it is the difference quotient when `p ≠ q` and the derivative when `p = q`. -/
noncomputable def meanSlope (f : ℝ → ℝ) (p q : ℝ) : ℝ :=
  ∫ l in (0 : ℝ)..1, deriv f (p + l * (q - p))

/-- The mean slope times the increment of the variable is the increment of the function. -/
theorem meanSlope_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (p q : ℝ) :
    (q - p) * meanSlope f p q = f q - f p := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (𝕜 := ℝ) (E := ℝ) (f := f)
    (f' := deriv f) (z₀ := p) (z₁ := q - p)
    (by
      have : Continuous fun t : ℝ => deriv f (p + t • (q - p)) := by fun_prop
      exact this.continuousOn)
    (fun t _ => ((hf.differentiable one_ne_zero) _).hasDerivAt)
  simpa [meanSlope] using h

/-- The mean slope over a segment reduced to a point is the derivative there. -/
theorem meanSlope_self (f : ℝ → ℝ) (p : ℝ) : meanSlope f p p = deriv f p := by
  simp [meanSlope]

/-- The mean slope depends continuously on the two end points. -/
theorem continuous_meanSlope {X : Type*} [TopologicalSpace X] {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {p q : X → ℝ} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun h => meanSlope f (p h) (q h) := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have : Continuous (Function.uncurry fun (h : X) (l : ℝ) => deriv f (p h + l * (q h - p h))) := by
    simp only [Function.uncurry_def]
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1

/-- A continuous nowhere vanishing plane vector field along the line can be turned, over a given
compact interval, into the open right half plane by a rotation whose angle is a polynomial. -/
theorem exists_polynomial_rotation {gx gy : ℝ → ℝ} (hx : Continuous gx) (hy : Continuous gy)
    (h0 : ∀ h, gx h ≠ 0 ∨ gy h ≠ 0) (c d : ℝ) :
    ∃ P : Polynomial ℝ, ∀ h ∈ Icc c d,
      0 < gx h * Real.cos (P.eval h) + gy h * Real.sin (P.eval h) := by
  set g : C(ℝ, ℂ) := ⟨fun h => (gx h : ℂ) + gy h * Complex.I, by fun_prop⟩ with hg
  have hg0 : ∀ h, g h ≠ 0 := by
    intro h hh
    have h1 := congrArg Complex.re hh
    have h2 := congrArg Complex.im hh
    simp [hg] at h1 h2
    rcases h0 h with h3 | h3
    · exact h3 h1
    · exact h3 h2
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
    (a₀ := 0) (e₀ := Complex.log (g 0)) (Complex.exp_log (hg0 0)) (fun a => hg0 a)
  have hFh : ∀ h, Complex.exp (F h) = g h := fun h => congrFun hF h
  have hθ : Continuous fun h => (F h).im := Complex.continuous_im.comp F.continuous
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn c d (fun h => (F h).im)
    hθ.continuousOn (Real.pi / 4) (by positivity)
  refine ⟨P, fun h hh => ?_⟩
  have h1 : gx h = Real.exp (F h).re * Real.cos (F h).im := by
    have := congrArg Complex.re (hFh h)
    simpa [hg, Complex.exp_re] using this.symm
  have h2 : gy h = Real.exp (F h).re * Real.sin (F h).im := by
    have := congrArg Complex.im (hFh h)
    simpa [hg, Complex.exp_im] using this.symm
  have h3 : gx h * Real.cos (P.eval h) + gy h * Real.sin (P.eval h)
      = Real.exp (F h).re * Real.cos ((F h).im - P.eval h) := by
    rw [h1, h2, Real.cos_sub]
    ring
  rw [h3]
  have h4 := abs_lt.1 (hP h hh)
  have hpi := Real.pi_pos
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [h4.2], by linarith [h4.1]⟩)

/-- The differences of mean slopes used for the width vector of a one-bridge curve: over a pair
of partner parameters it is a positive multiple of the difference of the values, and at the two
ends of the rising arc it is the derivative, up to sign. -/
theorem meanSlope_sub_meanSlope {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfp : Function.Periodic f (2 * Real.pi)) (a b : ℝ) :
    (∀ t ∈ Ioo a b, ∀ s ∈ Ioo b (a + 2 * Real.pi),
      meanSlope f (s - 2 * Real.pi) t - meanSlope f t s
        = (f t - f s) * (1 / (t - s + 2 * Real.pi) + 1 / (s - t))) ∧
    meanSlope f (a + 2 * Real.pi - 2 * Real.pi) a - meanSlope f a (a + 2 * Real.pi)
      = deriv f a ∧
    meanSlope f (b - 2 * Real.pi) b - meanSlope f b b = - deriv f b := by
  have hπ := Real.pi_pos
  refine ⟨fun t ht s hs => ?_, ?_, ?_⟩
  · have h1 := meanSlope_mul hf (s - 2 * Real.pi) t
    have h2 := meanSlope_mul hf t s
    have h3 : f (s - 2 * Real.pi) = f s := hfp.sub_eq s
    rw [h3] at h1
    have e1 : t - s + 2 * Real.pi ≠ 0 := by
      have := ht.1
      have := hs.2
      intro h
      linarith
    have e2 : s - t ≠ 0 := by
      have := ht.2
      have := hs.1
      intro h
      linarith
    have m1 : meanSlope f (s - 2 * Real.pi) t = (f t - f s) / (t - s + 2 * Real.pi) := by
      rw [eq_div_iff e1]
      linarith
    have m2 : meanSlope f t s = (f s - f t) / (s - t) := by
      rw [eq_div_iff e2]
      linarith
    rw [m1, m2]
    field_simp
    ring
  · have e : a + 2 * Real.pi - 2 * Real.pi = a := by ring
    rw [e, meanSlope_self]
    have h2 := meanSlope_mul hf a (a + 2 * Real.pi)
    rw [hfp a] at h2
    have h3 : (2 * Real.pi) * meanSlope f a (a + 2 * Real.pi) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
    rw [h4]
    ring
  · rw [meanSlope_self]
    have h2 := meanSlope_mul hf (b - 2 * Real.pi) b
    rw [hfp.sub_eq b] at h2
    have h3 : (2 * Real.pi) * meanSlope f (b - 2 * Real.pi) b = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
    rw [h4]
    ring

/-- The rotation lemma for one-bridge curves.  Let `(x, y, z)` be a closed regular embedded curve
whose height `z` rises on `(a, b)` and falls on `(b, a + 2π)`.  Then there is a polynomial `P`
such that, after rotating each horizontal plane of height `h` by the angle `-P h`, the first
coordinate of every point of the rising arc exceeds that of the point of the falling arc at the
same height, and the first coordinate of the velocity is positive at the bottom and negative at
the top. -/
theorem exists_rotation {x y z : ℝ → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hz : ContDiff ℝ 1 z) (hxp : Function.Periodic x (2 * Real.pi))
    (hyp : Function.Periodic y (2 * Real.pi)) (hzp : Function.Periodic z (2 * Real.pi))
    (hreg : ∀ t, deriv x t = 0 → deriv y t = 0 → deriv z t ≠ 0)
    (hinj : ∀ s t, x s = x t → y s = y t → z s = z t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {a b : ℝ} (hab : a < b) (hba : b < a + 2 * Real.pi)
    (hup : ∀ t ∈ Ioo a b, 0 < deriv z t)
    (hdown : ∀ t ∈ Ioo b (a + 2 * Real.pi), deriv z t < 0) :
    ∃ P : Polynomial ℝ,
      (∀ t ∈ Ioo a b, ∀ s ∈ Ioo b (a + 2 * Real.pi), z s = z t →
        (x s - x t) * Real.cos (P.eval (z t)) + (y s - y t) * Real.sin (P.eval (z t)) < 0) ∧
      0 < deriv x a * Real.cos (P.eval (z a)) + deriv y a * Real.sin (P.eval (z a)) ∧
      deriv x b * Real.cos (P.eval (z b)) + deriv y b * Real.sin (P.eval (z b)) < 0 := by
  have hπ := Real.pi_pos
  have hzc : Continuous z := hz.continuous
  have hmono : StrictMonoOn z (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hzc.continuousOn
      (by simpa [interior_Icc] using hup)
  have hanti : StrictAntiOn z (Icc b (a + 2 * Real.pi)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hzc.continuousOn
      (by simpa [interior_Icc] using hdown)
  have hza : z (a + 2 * Real.pi) = z a := hzp a
  have hzab : z a < z b := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  obtain ⟨α, hαc, hαl, hαr⟩ :=
    exists_continuous_inverse_of_strictMonoOn hab.le hzc.continuousOn hmono
  obtain ⟨β, hβc, hβl, hβr⟩ :=
    exists_continuous_inverse_of_strictAntiOn hba.le hzc.continuousOn hanti
  rw [hza] at hβr
  obtain ⟨hz'a, hz'b⟩ := deriv_eq_zero_of_arcs hz hzp hab hba hup hdown
  set κ : ℝ → ℝ := fun h => max (z a) (min h (z b)) with hκ
  have hκc : Continuous κ := continuous_const.max (continuous_id.min continuous_const)
  have hκmem : ∀ h, κ h ∈ Icc (z a) (z b) := fun h =>
    ⟨le_max_left _ _, max_le hzab.le (min_le_right _ _)⟩
  have hκid : ∀ h ∈ Icc (z a) (z b), κ h = h := by
    intro h hh
    simp [hκ, hh.1, hh.2]
  set Gx : ℝ → ℝ := fun h =>
    meanSlope x (β (κ h) - 2 * Real.pi) (α (κ h)) - meanSlope x (α (κ h)) (β (κ h)) with hGx
  set Gy : ℝ → ℝ := fun h =>
    meanSlope y (β (κ h) - 2 * Real.pi) (α (κ h)) - meanSlope y (α (κ h)) (β (κ h)) with hGy
  have hGxc : Continuous Gx :=
    (continuous_meanSlope hx ((hβc.comp hκc).sub continuous_const) (hαc.comp hκc)).sub
      (continuous_meanSlope hx (hαc.comp hκc) (hβc.comp hκc))
  have hGyc : Continuous Gy :=
    (continuous_meanSlope hy ((hβc.comp hκc).sub continuous_const) (hαc.comp hκc)).sub
      (continuous_meanSlope hy (hαc.comp hκc) (hβc.comp hκc))
  have hαa : α (z a) = a := hαl a (left_mem_Icc.2 hab.le)
  have hαb : α (z b) = b := hαl b (right_mem_Icc.2 hab.le)
  have hβa : β (z a) = a + 2 * Real.pi := by
    rw [← hza]
    exact hβl _ (right_mem_Icc.2 hba.le)
  have hβb : β (z b) = b := hβl b (left_mem_Icc.2 hba.le)
  have hκa : κ (z a) = z a := hκid _ (left_mem_Icc.2 hzab.le)
  have hκb : κ (z b) = z b := hκid _ (right_mem_Icc.2 hzab.le)
  have hGa : Gx (z a) = deriv x a ∧ Gy (z a) = deriv y a := by
    simp only [hGx, hGy, hκa, hαa, hβa]
    exact ⟨(meanSlope_sub_meanSlope hx hxp a b).2.1, (meanSlope_sub_meanSlope hy hyp a b).2.1⟩
  have hGb : Gx (z b) = - deriv x b ∧ Gy (z b) = - deriv y b := by
    simp only [hGx, hGy, hκb, hαb, hβb]
    exact ⟨(meanSlope_sub_meanSlope hx hxp a b).2.2, (meanSlope_sub_meanSlope hy hyp a b).2.2⟩
  have hzmem : ∀ t ∈ Icc a b, z t ∈ Icc (z a) (z b) := fun t ht =>
    ⟨hmono.monotoneOn (left_mem_Icc.2 hab.le) ht ht.1,
      hmono.monotoneOn ht (right_mem_Icc.2 hab.le) ht.2⟩
  have hGp : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo b (a + 2 * Real.pi), z s = z t →
      Gx (z t) = (x t - x s) * (1 / (t - s + 2 * Real.pi) + 1 / (s - t)) ∧
      Gy (z t) = (y t - y s) * (1 / (t - s + 2 * Real.pi) + 1 / (s - t)) := by
    intro t ht s hs hst
    have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hsI : s ∈ Icc b (a + 2 * Real.pi) := Ioo_subset_Icc_self hs
    have h1 : α (z t) = t := hαl t htI
    have h2 : β (z t) = s := by
      rw [← hst]
      exact hβl s hsI
    simp only [hGx, hGy, hκid _ (hzmem t htI), h1, h2]
    exact ⟨(meanSlope_sub_meanSlope hx hxp a b).1 t ht s hs,
      (meanSlope_sub_meanSlope hy hyp a b).1 t ht s hs⟩
  have hρ : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo b (a + 2 * Real.pi),
      0 < 1 / (t - s + 2 * Real.pi) + 1 / (s - t) := by
    intro t ht s hs
    have h1 : 0 < t - s + 2 * Real.pi := by linarith [ht.1, hs.2]
    have h2 : 0 < s - t := by linarith [ht.2, hs.1]
    positivity
  have hG0 : ∀ h, Gx h ≠ 0 ∨ Gy h ≠ 0 := by
    intro h
    by_contra hcon
    obtain ⟨hc1, hc2⟩ := not_or.1 hcon
    rw [not_not] at hc1 hc2
    have hκκ : κ (κ h) = κ h := hκid _ (hκmem h)
    have e1 : Gx (κ h) = 0 := by
      rw [← hc1]
      simp only [hGx, hκκ]
    have e2 : Gy (κ h) = 0 := by
      rw [← hc2]
      simp only [hGy, hκκ]
    have hmem := hκmem h
    rcases hmem.1.eq_or_lt with hl | hl
    · rw [← hl] at e1 e2
      exact hreg a (by rw [← hGa.1, e1]) (by rw [← hGa.2, e2]) hz'a
    rcases hmem.2.eq_or_lt with hr | hr
    · rw [hr] at e1 e2
      exact hreg b (by linarith [hGb.1]) (by linarith [hGb.2]) hz'b
    · obtain ⟨ht1, ht2⟩ := hαr (κ h) hmem
      obtain ⟨hs1, hs2⟩ := hβr (κ h) hmem
      have ht : α (κ h) ∈ Ioo a b := by
        refine ⟨lt_of_le_of_ne ht1.1 (fun e => ?_), lt_of_le_of_ne ht1.2 (fun e => ?_)⟩
        · rw [← e] at ht2
          exact hl.ne ht2
        · rw [e] at ht2
          exact hr.ne ht2.symm
      have hs : β (κ h) ∈ Ioo b (a + 2 * Real.pi) := by
        refine ⟨lt_of_le_of_ne hs1.1 (fun e => ?_), lt_of_le_of_ne hs1.2 (fun e => ?_)⟩
        · rw [← e] at hs2
          exact hr.ne hs2.symm
        · rw [e, hza] at hs2
          exact hl.ne hs2
      have hst : z (β (κ h)) = z (α (κ h)) := hs2.trans ht2.symm
      obtain ⟨g1, g2⟩ := hGp _ ht _ hs hst
      rw [ht2, e1] at g1
      rw [ht2, e2] at g2
      have hρ' := (hρ _ ht _ hs).ne'
      have hxx : x (α (κ h)) - x (β (κ h)) = 0 :=
        (mul_eq_zero.1 g1.symm).resolve_right hρ'
      have hyy : y (α (κ h)) - y (β (κ h)) = 0 :=
        (mul_eq_zero.1 g2.symm).resolve_right hρ'
      obtain ⟨k, hk⟩ := hinj (β (κ h)) (α (κ h)) (by linarith) (by linarith) hst
      exact ne_int_mul_two_pi (by linarith [ht.2, hs.1]) (by linarith [ht.1, hs.2]) k hk
  obtain ⟨P, hP⟩ := exists_polynomial_rotation hGxc hGyc hG0 (z a) (z b)
  refine ⟨P, fun t ht s hs hst => ?_, ?_, ?_⟩
  · have h := hP (z t) (hzmem t (Ioo_subset_Icc_self ht))
    obtain ⟨g1, g2⟩ := hGp t ht s hs hst
    rw [g1, g2] at h
    have hρ' := hρ t ht s hs
    have h' : 0 < ((x t - x s) * Real.cos (P.eval (z t)) + (y t - y s) * Real.sin (P.eval (z t)))
        * (1 / (t - s + 2 * Real.pi) + 1 / (s - t)) := by
      linarith
    have := (mul_pos_iff_of_pos_right hρ').1 h'
    linarith
  · have h := hP (z a) (left_mem_Icc.2 hzab.le)
    rwa [hGa.1, hGa.2] at h
  · have h := hP (z b) (right_mem_Icc.2 hzab.le)
    rw [hGb.1, hGb.2] at h
    linarith

end OneBridge

end Knot
