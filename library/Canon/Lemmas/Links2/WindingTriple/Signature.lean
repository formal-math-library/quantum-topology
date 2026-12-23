/-
The signature of the triple of the circles of a torus that wind along a band.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknot
import Canon.Lemmas.Links2.WindingTriple.Torus
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The signature of the winding curves of the torus

The circles `y = π/2` and `x = 0` of the torus are a diagram of the three-sphere, and `x = 0` is a
meridian of an unknot.  With the curve that winds `n` times along the band around `x = 0` they are
the triple of the surgery on the unknot with the framing `n`: the periodic domains are the multiples
of one, of square `n`.

## Main results

* `Published2.TorusWinding.isTripleSignature_iff`: the signature is the sign of `n`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.TorusCircles FloerAnalysis.FramedUnknot

noncomputable section

namespace Published2.TorusWinding

/-- Moving the angle by `m` periods raises the staircase by `m` steps. -/
private theorem stair_add_int_mul (n t : ℝ) (m : ℤ) :
    stair n (t + m * (2 * π)) = stair n t + m * (2 * π * n) := by
  have h2pi : (2 * π) ≠ 0 := by positivity
  have h : (t + m * (2 * π) + π) / (2 * π) = (t + π) / (2 * π) + m := by
    field_simp
    ring
  unfold stair
  rw [h, Int.floor_add_intCast]
  push_cast
  have h' : t + m * (2 * π) - (⌊(t + π) / (2 * π)⌋ + m) * (2 * π) + 1 / 2 =
      t - ⌊(t + π) / (2 * π)⌋ * (2 * π) + 1 / 2 := by ring
  rw [h']
  ring

/-- Along a growing function the number of turns jumps by one at a whole number of turns, and along
any function it does not jump elsewhere. -/
theorem eventually_turns_comp {g : ℝ → ℝ} {v : ℝ} (hg : HasDerivAt g v 0) :
    (Circle.exp (g 0) = 1 → 0 < v → ∀ᶠ r : ℝ in 𝓝[>] 0, turns (g r) - turns (g (-r)) = 1) ∧
      (Circle.exp (g 0) ≠ 1 → ∀ᶠ r : ℝ in 𝓝[>] 0, turns (g r) - turns (g (-r)) = 0) := by
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  have hpos : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · intro h hv
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
    have hpi := Real.two_pi_pos
    have h1 := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun r => g r - g 0) (x₀ := 0)
      (by simpa [(hg.sub_const (g 0)).deriv] using hv) (sub_self _)
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), g r ∈ Ioo (g 0 - 2 * π) (g 0 + 2 * π) :=
      hg.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    filter_upwards [hpos.eventually h1, hpos.eventually h2, hneg.eventually h1, hneg.eventually h2,
      self_mem_nhdsWithin] with r e1 e2 e3 e4 (hr : 0 < r)
    rw [sub_zero, sign_pos hr, sign_eq_one_iff] at e1
    rw [sub_zero, sign_neg (neg_lt_zero.2 hr), sign_eq_neg_one_iff] at e3
    have e5 : turns (g r) = k := by
      rw [turns, Int.floor_eq_iff, le_div_iff₀ hpi, div_lt_iff₀ hpi]
      constructor <;> linarith [e2.2]
    have e6 : turns (g (-r)) = k - 1 := by
      rw [turns, Int.floor_eq_iff, le_div_iff₀ hpi, div_lt_iff₀ hpi]
      push_cast
      constructor <;> linarith [e4.1]
    rw [e5, e6]
    ring
  · intro h
    have h1 := hg.continuousAt.eventually (eventually_turns_eq h)
    filter_upwards [hpos.eventually h1, hneg.eventually h1] with r e1 e2
    rw [e1, e2, sub_self]

/-- The count of the lines over the three circles at a point of the plane. -/
def level (n : ℤ) (z : ℂ) : ℤ :=
  turns (z.im - stair n z.re) - turns (z.im - π / 2) + n * turns z.re

/-- The count at a point of the torus. -/
def count (n : ℤ) (q : AngleTorus) : ℤ := level n ⟨(q.1 : ℂ).arg, (q.2 : ℂ).arg⟩

/-- The count descends to the torus. -/
theorem count_proj (n : ℤ) (z : ℂ) : count n (AngleTorus.proj z) = level n z := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.re))
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.im))
  show level n ⟨((Circle.exp z.re : Circle) : ℂ).arg, ((Circle.exp z.im : Circle) : ℂ).arg⟩ = _
  rw [hk, hl]
  simp only [level]
  rw [stair_add_int_mul, show z.im + l * (2 * π) - (stair n z.re + k * (2 * π * n)) =
      z.im - stair n z.re + ((l - n * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    show z.im + l * (2 * π) - π / 2 = z.im - π / 2 + l * (2 * π) by ring, turns_add, turns_add,
    turns_add]
  ring

/-- The periodic domain: the count less its value at the basepoint. -/
def domain (n : ℤ) (q : AngleTorus) : ℤ := count n q - count n basepoint

/-- The points over the plane on the first circle. -/
theorem proj_mem_curve_zero {n : ℤ} {z : ℂ} :
    AngleTorus.proj z ∈ range (curve n 0 0) ↔ Circle.exp (z.im - π / 2) = 1 := by
  rw [show curve n 0 0 = meridianCurve (Circle.exp (π / 2)) 0 from rfl, mem_range_meridianCurve,
    Circle.exp_sub, div_eq_one]
  rfl

/-- The points over the plane on the winding curve. -/
theorem proj_mem_curve_one {n : ℤ} {z : ℂ} :
    AngleTorus.proj z ∈ range (curve n 1 0) ↔ Circle.exp (z.im - stair n z.re) = 1 := by
  rw [show curve n 1 0 = graphCurve (height n) 0 from rfl, mem_range_graphCurve, Circle.exp_sub,
    div_eq_one, ← height_exp]
  rfl

/-- The points over the plane on the third circle. -/
theorem proj_mem_curve_two {n : ℤ} {z : ℂ} :
    AngleTorus.proj z ∈ range (curve n 2 0) ↔ Circle.exp z.re = 1 :=
  mem_range_longitudeCurve (i := 0)

/-- The domain is locally constant off the three circles. -/
theorem eventually_domain_eq (n : ℤ) {q : AngleTorus}
    (hq : q ∉ range (curve n 0 0) ∪ range (curve n 2 0) ∪ range (curve n 1 0)) :
    ∀ᶠ p in 𝓝 q, domain n p = domain n q := by
  obtain ⟨a, rfl⟩ := exists_proj_eq q
  simp only [mem_union, proj_mem_curve_zero, proj_mem_curve_one, proj_mem_curve_two, not_or] at hq
  obtain ⟨⟨hA, hB⟩, hC⟩ := hq
  have h1 : ∀ᶠ z : ℂ in 𝓝 a, level n z = level n a := by
    have c1 : ContinuousAt (fun z : ℂ => z.im - stair n z.re) a := by
      have := (contDiff_stair n).continuous
      fun_prop
    have c2 : ContinuousAt (fun z : ℂ => z.im - π / 2) a := by fun_prop
    filter_upwards [c1.eventually (eventually_turns_eq hC), c2.eventually (eventually_turns_eq hA),
      Complex.continuous_re.continuousAt.eventually (eventually_turns_eq hB)] with z e1 e2 e3
    rw [level, level, e1, e2, e3]
  set p₀ := AngleTorus.proj a
  have hlim : Tendsto (fun p => a + (chartAt ℂ p₀ p - chartAt ℂ p₀ p₀)) (𝓝 p₀) (𝓝 a) := by
    have := (chartAt ℂ p₀).continuousAt (mem_chart_source ℂ p₀)
    simpa using (this.sub_const (chartAt ℂ p₀ p₀)).const_add a
  filter_upwards [hlim.eventually h1, (chartAt ℂ p₀).open_source.mem_nhds (mem_chart_source ℂ p₀)]
    with p hp hps
  have e := TorusTriple.chartAt_symm_add a (chartAt ℂ p₀ p - chartAt ℂ p₀ p₀)
  rw [add_sub_cancel, (chartAt ℂ p₀).left_inv hps] at e
  rw [domain, domain, show count n p = level n a by rw [e, count_proj, hp], count_proj]

open Classical in
/-- The jumps of the count along a line of the plane that crosses the winding curve upwards. -/
theorem eventually_level (n : ℤ) (a w : ℂ) (h : Circle.exp (a.im - stair n a.re) = 1 →
    0 < w.im - deriv (stair n) a.re * w.re) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      level n (a + r * w) - level n (a - r * w) =
        (if Circle.exp (a.im - stair n a.re) = 1 then 1 else 0) -
          (if Circle.exp (a.im - π / 2) = 1 then (SignType.sign w.im : ℤ) else 0) +
          n * (if Circle.exp a.re = 1 then (SignType.sign w.re : ℤ) else 0) := by
  have hl : ∀ v : ℝ, HasDerivAt (fun r : ℝ => a.re + r * v) v 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add a.re
  have hl' : ∀ v : ℝ, HasDerivAt (fun r : ℝ => a.im + r * v) v 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add a.im
  have hs : HasDerivAt (fun r : ℝ => a.im + r * w.im - stair n (a.re + r * w.re))
      (w.im - deriv (stair n) a.re * w.re) 0 := by
    have h0 : HasDerivAt (stair n) (deriv (stair n) a.re) (a.re + 0 * w.re) := by
      rw [zero_mul, add_zero]
      exact ((contDiff_stair n).differentiable (by simp) a.re).hasDerivAt
    have h1 : HasDerivAt (fun r : ℝ => stair n (a.re + r * w.re)) _ 0 :=
      HasDerivAt.comp (h₂ := stair n) (h := fun r : ℝ => a.re + r * w.re) 0 h0 (hl w.re)
    exact (hl' w.im).sub h1
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, turns (a.im + r * w.im - stair n (a.re + r * w.re)) -
      turns (a.im + -r * w.im - stair n (a.re + -r * w.re)) =
        if Circle.exp (a.im - stair n a.re) = 1 then 1 else 0 := by
    split_ifs with h'
    · exact (eventually_turns_comp hs).1 (by simpa using h') (h h')
    · exact (eventually_turns_comp hs).2 (by simpa using h')
  filter_upwards [h1, eventually_turns (a.im - π / 2) w.im, eventually_turns a.re w.re]
    with r e1 e2 e3
  rw [← e1, ← e2, ← e3]
  have e4 : ∀ x v : ℝ, x + -r * v = x - r * v := fun x v => by ring
  simp only [level, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, e4, sub_add_eq_add_sub, sub_right_comm _ (π / 2)]
  ring

/-- The jumps of the domain across the first circle, the winding curve and the third circle, off the
others: `-1`, `1` and `-n`. -/
theorem eventually_jump_domain (n : ℤ) (i : Fin 3) (s : Circle)
    (hs : ∀ j ≠ i, curve n i 0 s ∉ range (curve n j 0)) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      domain n ((chartAt ℂ (curve n i 0 s)).symm (chartAt ℂ (curve n i 0 s) (curve n i 0 s) +
          r * (Complex.I * velocity (curve n i 0) s))) -
        domain n ((chartAt ℂ (curve n i 0 s)).symm (chartAt ℂ (curve n i 0 s) (curve n i 0 s) -
          r * (Complex.I * velocity (curve n i 0) s))) = ![-1, 1, -n] i := by
  classical
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  have key : ∀ (a w : ℂ), (Circle.exp (a.im - stair n a.re) = 1 →
      0 < w.im - deriv (stair n) a.re * w.re) → ∀ᶠ r : ℝ in 𝓝[>] 0,
      domain n ((chartAt ℂ (AngleTorus.proj a)).symm
          (chartAt ℂ (AngleTorus.proj a) (AngleTorus.proj a) + r * w)) -
        domain n ((chartAt ℂ (AngleTorus.proj a)).symm
          (chartAt ℂ (AngleTorus.proj a) (AngleTorus.proj a) - r * w)) =
        (if AngleTorus.proj a ∈ range (curve n 1 0) then 1 else 0) -
          (if AngleTorus.proj a ∈ range (curve n 0 0) then (SignType.sign w.im : ℤ) else 0) +
          n * (if AngleTorus.proj a ∈ range (curve n 2 0) then (SignType.sign w.re : ℤ) else 0) :=
    fun a w h => by
      simp only [proj_mem_curve_zero, proj_mem_curve_one, proj_mem_curve_two]
      filter_upwards [eventually_level n a w h] with r hr
      rw [sub_eq_add_neg (chartAt ℂ _ _), TorusTriple.chartAt_symm_add,
        TorusTriple.chartAt_symm_add, domain, domain, count_proj, count_proj, ← sub_eq_add_neg,
        sub_sub_sub_cancel_right, hr]
  fin_cases i
  · have ha : AngleTorus.proj ⟨θ, π / 2⟩ = curve n 0 0 (Circle.exp θ) := rfl
    have hv : velocity (curve n 0 0) (Circle.exp θ) = 1 := velocity_meridianCurve _ 0 _
    have h1 : AngleTorus.proj ⟨θ, π / 2⟩ ∉ range (curve n 1 0) := hs 1 (by decide)
    have h2 : AngleTorus.proj ⟨θ, π / 2⟩ ∉ range (curve n 2 0) := hs 2 (by decide)
    filter_upwards [key _ Complex.I fun h => absurd (proj_mem_curve_one.2 h) h1] with r hr
    rw [if_neg h1, if_neg h2, if_pos (ha ▸ mem_range_self _)] at hr
    simpa [ha, hv] using hr
  · have ha : AngleTorus.proj ⟨θ, stair n θ⟩ = curve n 1 0 (Circle.exp θ) :=
      Prod.ext rfl (height_exp n θ).symm
    have hv : velocity (curve n 1 0) (Circle.exp θ) = 1 + (deriv (stair n) θ : ℝ) * Complex.I :=
      velocity_windingCurve n θ
    have h1 : AngleTorus.proj ⟨θ, stair n θ⟩ ∉ range (curve n 0 0) := ha ▸ hs 0 (by decide)
    have h2 : AngleTorus.proj ⟨θ, stair n θ⟩ ∉ range (curve n 2 0) := ha ▸ hs 2 (by decide)
    filter_upwards [key ⟨θ, stair n θ⟩ (Complex.I * (1 + (deriv (stair n) θ : ℝ) * Complex.I))
      fun _ => by
        simp
        nlinarith [sq_nonneg (deriv (stair n) θ)]] with r hr
    rw [if_neg h1, if_neg h2, if_pos (ha ▸ mem_range_self _)] at hr
    simpa [ha, hv] using hr
  · have ha : AngleTorus.proj ⟨0, θ⟩ = curve n 2 0 (Circle.exp θ) := Prod.ext Circle.exp_zero rfl
    have hv : velocity (curve n 2 0) (Circle.exp θ) = Complex.I := velocity_longitudeCurve _ 0 _
    have h1 : AngleTorus.proj ⟨0, θ⟩ ∉ range (curve n 1 0) := ha ▸ hs 1 (by decide)
    have h2 : AngleTorus.proj ⟨0, θ⟩ ∉ range (curve n 0 0) := ha ▸ hs 0 (by decide)
    filter_upwards [key ⟨0, θ⟩ (Complex.I * Complex.I)
      fun h => absurd (proj_mem_curve_one.2 h) h1] with r hr
    rw [if_neg h1, if_neg h2, if_pos (ha ▸ mem_range_self _)] at hr
    simpa [ha, hv] using hr

/-- The three circles are a pointed triple. -/
theorem isPointedTriple (n : ℤ) :
    IsPointedTriple (curve n 0) (curve n 2) (curve n 1) basepoint := by
  have h : ∀ i, IsAttachingFamily (curve n i) basepoint := fun i =>
    ⟨(diagram n).curve_isSmoothEmbedding i, fun _ _ h => (diagram n).curve_disjoint i h,
      isPreconnected_of_forall basepoint fun q hq => by
        obtain ⟨_, hm, -⟩ := (diagram n).component i q hq
        exact ⟨_, connectedComponentIn_subset _ q, hm, mem_connectedComponentIn hq,
          isPreconnected_connectedComponentIn⟩, (diagram n).w_notMem 0 i⟩
  have ht : ∀ i j, i ≠ j → IsTransversePair (curve n i) (curve n j) := fun i j hij m m' s t e =>
    SmallTranslate.crossingSign_ne_zero ((diagram n).transverse i j hij m m' s t e)
  refine ⟨(diagram n).isOfType, h 0, h 2, h 1, ht 0 2 (by decide), ht 0 1 (by decide),
    ht 2 1 (by decide), ?_⟩
  simp only [circleSet_fin_one]
  exact (diagram n).no_triple_point 0 2 1 (by decide) (by decide) (by decide) 0 0 0

/-- The domain is periodic, with the boundary `-a - n b + c`. -/
theorem hasPeriodicBoundary_domain (n : ℤ) :
    HasPeriodicBoundary (curve n 0) (curve n 2) (curve n 1) basepoint (domain n) (fun _ => -1)
      (fun _ => -n) (fun _ => 1) := by
  have key : ∀ (i j l : Fin 3), i ≠ j → i ≠ l → j ≠ l → ∀ m, HasCircleJump (domain n)
      (otherCircles (curve n i)
        (Manifold3.circleSet (curve n j) ∪ Manifold3.circleSet (curve n l)) m)
      (curve n i m) (![-1, 1, -n] i) := fun i j l hij hil hjl m s hs => by
    obtain rfl := Subsingleton.elim 0 m
    rw [otherCircles_fin_one, circleSet_fin_one, circleSet_fin_one] at hs
    refine eventually_jump_domain n i s fun k hk h => hs ?_
    obtain rfl | rfl : k = j ∨ k = l := by omega
    exacts [Or.inl h, Or.inr h]
  refine ⟨fun x hx y hy => ?_, sub_self _, key 0 2 1 (by decide) (by decide) (by decide),
    key 2 0 1 (by decide) (by decide) (by decide), key 1 0 2 (by decide) (by decide) (by decide)⟩
  have h := connectedComponentIn_subset (offTriple (curve n 0) (curve n 2) (curve n 1)) x
  simp only [offTriple, circleSet_fin_one] at h hx hy
  exact isPreconnected_connectedComponentIn.constant (fun q hq => (ContinuousAt.congr
    continuousAt_const ((eventually_domain_eq n (h hq)).mono fun _ h => h.symm)).continuousWithinAt)
    hy (mem_connectedComponentIn hx)

/-- The first circle crosses the third once, positively. -/
theorem algebraicIntersection_curve_zero_two (n : ℤ) :
    algebraicIntersection (curve n 0 0) (curve n 2 0) = 1 := by
  have hset : {p : Circle × Circle | curve n 0 0 p.1 = curve n 2 0 p.2} =
      {((1 : Circle), Circle.exp (π / 2))} := by
    ext p
    constructor
    · intro h
      have h1 : p.1 = 1 := congrArg (fun q : AngleTorus => q.1) h
      have h2 : Circle.exp (π / 2) = p.2 := congrArg (fun q : AngleTorus => q.2) h
      exact Prod.ext h1 h2.symm
    · rintro rfl
      rfl
  have h0 : ∀ s, velocity (curve n 0 0) s = 1 := velocity_meridianCurve _ 0
  have h2 : ∀ s, velocity (curve n 2 0) s = Complex.I := velocity_longitudeCurve _ 0
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign, h0, h2]
  simp

/-- The third circle crosses the winding curve once, negatively. -/
theorem algebraicIntersection_curve_two_one (n : ℤ) :
    algebraicIntersection (curve n 2 0) (curve n 1 0) = -1 := by
  have hset : {p : Circle × Circle | curve n 2 0 p.1 = curve n 1 0 p.2} =
      {(height n 1, (1 : Circle))} := by
    ext p
    constructor
    · intro h
      have h1 : (1 : Circle) = p.2 := congrArg Prod.fst h
      exact Prod.ext ((congrArg Prod.snd h).trans (congrArg (height n) h1.symm)) h1.symm
    · rintro rfl
      rfl
  have h1 : (velocity (curve n 1 0) 1).re = 1 := velocity_windingCurve_re n 1
  have h2 : ∀ s, velocity (curve n 2 0) s = Complex.I := velocity_longitudeCurve _ 0
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign, h2]
  simp [h1]

/-- The periodic domains are the multiples of one, off the circles. -/
theorem eq_mul_domain {n : ℤ} {R : AngleTorus → ℤ} {ja jb jc : Fin 1 → ℤ}
    (h : HasPeriodicBoundary (curve n 0) (curve n 2) (curve n 1) basepoint R ja jb jc) :
    ∀ p ∈ offTriple (curve n 0) (curve n 2) (curve n 1), R p = jc 0 * domain n p := by
  have hT := isPointedTriple n
  have hd := h.combination 1 (-jc 0) (hasPeriodicBoundary_domain n)
  have h1 := hT.sum_boundary_left hd 0
  have h2 := hT.sum_boundary_middle hd 0
  simp only [Fin.sum_univ_one, algebraicIntersection_swap (curve n 0 0) (curve n 2 0),
    algebraicIntersection_curve_zero_two, algebraicIntersection_curve_two_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h1 h2
  have hz : HasPeriodicBoundary (curve n 0) (curve n 2) (curve n 1) basepoint
      ((1 : ℤ) • R + (-jc 0) • domain n) 0 0 0 := by
    convert hd using 1 <;> funext i <;> obtain rfl := Subsingleton.elim 0 i <;> simp <;> linarith
  intro p hp
  have := hT.eq_zero_of_boundary_zero hz p hp
  simp at this
  linarith

/-- The square of the generator is the number of turns. -/
theorem hasIntersectionPairing_domain (n : ℤ) :
    HasIntersectionPairing (curve n 0) (curve n 2) (curve n 1) basepoint (domain n) (domain n) n :=
  ⟨_, _, _, _, _, _, hasPeriodicBoundary_domain n, hasPeriodicBoundary_domain n, by
    simp [algebraicIntersection_curve_two_one]⟩

/-- **The signature** of the triple is the sign of the number of turns. -/
theorem isTripleSignature_iff (n σ : ℤ) :
    IsTripleSignature (curve n 0) (curve n 2) (curve n 1) basepoint σ ↔ σ = n.sign := by
  rw [(isPointedTriple n).isTripleSignature_iff (N := 1) (P := fun _ => domain n)
    (M := Matrix.of fun _ _ => n) (fun R hR => ?_)
    (fun _ => ⟨_, _, _, hasPeriodicBoundary_domain n⟩)
    (fun _ _ => hasIntersectionPairing_domain n)]
  · rw [Matrix.signature_map_intCast_of_subsingleton _ 0, Matrix.of_apply]
  · obtain ⟨ja, jb, jc, h⟩ := hR
    exact ⟨1, fun _ => jc 0, one_ne_zero, fun p hp => by simp [eq_mul_domain h p hp]⟩

end Published2.TorusWinding
