/-
The three circles of a framed unknot on the torus of two angles and their periodic domain.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.GraphCurve
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleCurves

/-!
# The circles of a framed unknot

On the torus of two angles `x`, `y` the circles `y = 0` and `x = 0` are the genus one diagram of
the three-sphere.  The core of the second handlebody is an unknot with the meridian `x = 0`, and
the line `y = m x + π / 2` is its framing `m`.  A function of the plane that counts the lines over
the three circles descends to the torus: it is constant on the regions and jumps across the circles
by `-1`, `-m` and `1`.

## Main definitions

* `FloerAnalysis.FramedUnknot.curveA`, `FloerAnalysis.FramedUnknot.curveB`,
  `FloerAnalysis.FramedUnknot.curveC`: the circles.
* `FloerAnalysis.FramedUnknot.domain m`: the function.

## Main results

* `FloerAnalysis.FramedUnknot.eventually_eq`: it is locally constant off the circles.
* `FloerAnalysis.FramedUnknot.eventually_jump`: its jumps.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.FramedUnknot

open TorusCircles TorusTriple

/-- The circle `y = 0`. -/
def curveA : Fin 1 → Circle → AngleTorus := meridianCurve 1

/-- The circle `x = 0`. -/
def curveB : Fin 1 → Circle → AngleTorus := longitudeCurve 1

/-- The circle `y = m x + π / 2`. -/
def curveC (m : ℤ) : Fin 1 → Circle → AngleTorus :=
  graphCurve fun u => Circle.exp (π / 2) * u ^ m

/-- The angle `π` is not a whole number of turns. -/
theorem exp_pi_ne_one : Circle.exp π ≠ 1 := fun h => by
  have := congrArg (fun w : Circle => (w : ℂ).re) h
  norm_num [Circle.coe_exp] at this

/-- The angle `π / 2` is not a whole number of turns. -/
theorem exp_half_pi_ne_one : Circle.exp (π / 2) ≠ 1 := fun h => by
  have := congrArg (fun w : Circle => (w : ℂ).im) h
  norm_num [Circle.coe_exp, Complex.exp_im] at this

/-- The power of an angle. -/
theorem exp_zpow (m : ℤ) (θ : ℝ) : Circle.exp θ ^ m = Circle.exp (m * θ) := by
  rw [← zsmul_eq_mul, Circle.exp_zsmul]

/-- The height of the framing. -/
theorem framing_exp (m : ℤ) (θ : ℝ) :
    Circle.exp (π / 2) * Circle.exp θ ^ m = Circle.exp (π / 2 + m * θ) := by
  rw [exp_zpow, Circle.exp_add]

/-- The velocity of the framing. -/
theorem velocity_curveC (m : ℤ) (i : Fin 1) (s : Circle) :
    velocity (curveC m i) s = 1 + m * Complex.I := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective s
  have h : HasDerivAt (fun θ : ℝ => π / 2 + m * θ) m x := by
    simpa using ((hasDerivAt_id x).const_mul (m : ℝ)).const_add (π / 2)
  exact (velocity_graphCurve (framing_exp m) i h).trans (by simp)

/-- The basepoint `(π, π)`. -/
def point : AngleTorus := AngleTorus.proj ⟨π, π⟩

/-- The number of turns of a real angle, rounded down. -/
def turns (x : ℝ) : ℤ := ⌊x / (2 * π)⌋

/-- Turns add. -/
theorem turns_add (x : ℝ) (k : ℤ) : turns (x + k * (2 * π)) = turns x + k := by
  have : (x + k * (2 * π)) / (2 * π) = x / (2 * π) + k := by field_simp
  rw [turns, this, Int.floor_add_intCast, turns]

/-- The count of the lines over the three circles at a point of the plane. -/
def level (m : ℤ) (z : ℂ) : ℤ :=
  turns (z.im - m * z.re - π / 2) - turns z.im + m * turns z.re

/-- The count at a point of the torus. -/
def count (m : ℤ) (q : AngleTorus) : ℤ := level m ⟨(q.1 : ℂ).arg, (q.2 : ℂ).arg⟩

/-- The count descends to the torus. -/
theorem count_proj (m : ℤ) (z : ℂ) : count m (AngleTorus.proj z) = level m z := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.re))
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.im))
  show level m ⟨((Circle.exp z.re : Circle) : ℂ).arg, ((Circle.exp z.im : Circle) : ℂ).arg⟩ = _
  rw [hk, hl]
  simp only [level]
  have h : z.im + l * (2 * π) - m * (z.re + k * (2 * π)) - π / 2 =
      z.im - m * z.re - π / 2 + ((l - m * k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  rw [h, turns_add, turns_add, turns_add]
  ring

/-- The domain of the framed unknot: the count less its value at the basepoint. -/
def domain (m : ℤ) (q : AngleTorus) : ℤ := count m q - count m point

open Classical in
/-- Across a whole number of turns the number of turns jumps by one in the direction of growth,
elsewhere it does not jump. -/
theorem eventually_turns (x v : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, turns (x + r * v) - turns (x - r * v) =
      if Circle.exp x = 1 then (SignType.sign v : ℤ) else 0 := by
  have hpi := Real.two_pi_pos
  have hlim : ∀ w : ℝ, Tendsto (fun r : ℝ => (x + r * w) / (2 * π)) (𝓝[>] 0)
      (𝓝 (x / (2 * π))) := fun w => by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  have hneg : ∀ r : ℝ, x - r * v = x + r * -v := fun r => by ring
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 h
    have hn : ((n : ℝ) * (2 * π)) / (2 * π) = n := by field_simp
    have key : ∀ w : ℝ, 0 < w → ∀ᶠ r : ℝ in 𝓝[>] 0, turns ((n : ℝ) * (2 * π) + r * w) = n ∧
        turns ((n : ℝ) * (2 * π) - r * w) = n - 1 := fun w hw => by
      have h1 := (hlim w).eventually (Iio_mem_nhds (show (n : ℝ) * (2 * π) / (2 * π) < n + 1 by
        rw [hn]; linarith))
      have h2 := (hlim (-w)).eventually (Ioi_mem_nhds (show (n : ℝ) - 1 < n * (2 * π) / (2 * π) by
        rw [hn]; linarith))
      filter_upwards [h1, h2, self_mem_nhdsWithin] with r hr hr' (h0 : 0 < r)
      refine ⟨Int.floor_eq_iff.2 ⟨?_, hr⟩, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
      · rw [le_div_iff₀ hpi]
        linarith [mul_pos h0 hw]
      · rw [show (n : ℝ) * (2 * π) - r * w = n * (2 * π) + r * -w by ring]
        push_cast
        exact hr'.le
      · rw [div_lt_iff₀ hpi]
        push_cast
        linarith [mul_pos h0 hw]
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · filter_upwards [key (-v) (neg_pos.2 hv)] with r hr
      rw [hneg, hr.1, show (n : ℝ) * (2 * π) + r * v = n * (2 * π) - r * -v by ring, hr.2,
        sign_neg hv]
      simp
    · exact Eventually.of_forall fun r => by simp
    · filter_upwards [key v hv] with r hr
      rw [hr.1, hr.2, sign_pos hv]
      simp
  · have hne : ∀ n : ℤ, x / (2 * π) ≠ n := fun n hn => h (Circle.exp_eq_one.2 ⟨n, by
      rw [← hn]; field_simp⟩)
    have hlt : (⌊x / (2 * π)⌋ : ℝ) < x / (2 * π) :=
      lt_of_le_of_ne (Int.floor_le _) (hne _).symm
    have key : ∀ w : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, turns (x + r * w) = turns x := fun w => by
      filter_upwards [(hlim w).eventually (Ioo_mem_nhds hlt (Int.lt_floor_add_one _))] with r hr
      exact Int.floor_eq_iff.2 ⟨hr.1.le, hr.2⟩
    filter_upwards [key v, key (-v)] with r h1 h2
    rw [hneg, h1, h2, sub_self]

open Classical in
/-- The jumps of the count along a line of the plane. -/
theorem eventually_level (m : ℤ) (a v : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, level m (a + r * v) - level m (a - r * v) =
      (if Circle.exp (a.im - m * a.re - π / 2) = 1 then (SignType.sign (v.im - m * v.re) : ℤ)
        else 0) - (if Circle.exp a.im = 1 then (SignType.sign v.im : ℤ) else 0) +
        m * (if Circle.exp a.re = 1 then (SignType.sign v.re : ℤ) else 0) := by
  filter_upwards [eventually_turns (a.im - m * a.re - π / 2) (v.im - m * v.re),
    eventually_turns a.im v.im, eventually_turns a.re v.re] with r h1 h2 h3
  rw [← h1, ← h2, ← h3]
  have e1 : a.im + r * v.im - m * (a.re + r * v.re) - π / 2 =
      a.im - m * a.re - π / 2 + r * (v.im - m * v.re) := by ring
  have e2 : a.im - r * v.im - m * (a.re - r * v.re) - π / 2 =
      a.im - m * a.re - π / 2 - r * (v.im - m * v.re) := by ring
  simp only [level, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, e1, e2]
  ring

/-- A point over the plane is on the circle `y = 0` when its height is a whole number of turns. -/
theorem proj_mem_curveA {z : ℂ} : AngleTorus.proj z ∈ range (curveA 0) ↔ Circle.exp z.im = 1 :=
  mem_range_meridianCurve

/-- A point over the plane is on the circle `x = 0` when its width is a whole number of turns. -/
theorem proj_mem_curveB {z : ℂ} : AngleTorus.proj z ∈ range (curveB 0) ↔ Circle.exp z.re = 1 :=
  mem_range_longitudeCurve

/-- The points over the plane on the framing. -/
theorem proj_mem_curveC {m : ℤ} {z : ℂ} :
    AngleTorus.proj z ∈ range (curveC m 0) ↔ Circle.exp (z.im - m * z.re - π / 2) = 1 := by
  rw [curveC, mem_range_graphCurve]
  show Circle.exp z.im = Circle.exp (π / 2) * Circle.exp z.re ^ m ↔ _
  rw [exp_zpow, ← Circle.exp_add, sub_sub, Circle.exp_sub, div_eq_one, add_comm (π / 2)]

/-- The basepoint is off the framing. -/
theorem point_notMem_curveC (m : ℤ) : point ∉ range (curveC m 0) := by
  rw [point, proj_mem_curveC, Circle.exp_eq_one]
  rintro ⟨n, hn⟩
  have h : (1 - 2 * m : ℝ) = 4 * n := by
    have hpi := Real.pi_pos
    refine mul_left_cancel₀ hpi.ne' ?_
    simp only at hn
    linarith
  have : (1 - 2 * m : ℤ) = 4 * n := by exact_mod_cast h
  omega

/-- The common points of the framing and the meridian. -/
theorem inter_curveB_curveC (m : ℤ) :
    range (curveB 0) ∩ range (curveC m 0) = {AngleTorus.mk 1 (Circle.exp (π / 2))} := by
  ext q
  rw [mem_inter_iff, curveB, curveC, mem_range_longitudeCurve, mem_range_graphCurve,
    mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 (h2.trans (h1 ▸ (by rw [one_zpow, mul_one] :
      Circle.exp (π / 2) * (1 : Circle) ^ m = Circle.exp (π / 2))))
  · rintro rfl
    exact ⟨rfl, (by rw [one_zpow, mul_one] :
      Circle.exp (π / 2) = Circle.exp (π / 2) * (1 : Circle) ^ m)⟩

/-- The common points of the framing and the circle `y = 0`. -/
theorem mem_inter_curveA_curveC {m : ℤ} {u : Circle} :
    AngleTorus.mk u 1 ∈ range (curveA 0) ∩ range (curveC m 0) ↔ Circle.exp (π / 2) * u ^ m = 1 := by
  rw [mem_inter_iff, curveA, curveC, mem_range_meridianCurve, mem_range_graphCurve]
  exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩

/-- The circles of a family of one. -/
theorem circleSet_fin_one {S : Type*} (g : Fin 1 → Circle → S) :
    Manifold3.circleSet g = range (g 0) :=
  ciSup_unique

/-- A circle of the torus with a connected complement, off the point, as an attaching family. -/
theorem attaching {g : Fin 1 → Circle → AngleTorus} {z : AngleTorus}
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g 0))
    (hp : ∀ p ∉ range (g 0), ∀ q ∉ range (g 0), p ∈ connectedComponentIn (range (g 0))ᶜ q)
    (hz : z ∉ range (g 0)) : (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g i)) ∧
      Pairwise (Function.onFun Disjoint (range ∘ g)) ∧
      IsPreconnected (Manifold3.circleSet g)ᶜ ∧ z ∉ Manifold3.circleSet g := by
  rw [circleSet_fin_one]
  exact ⟨fun i => Subsingleton.elim 0 i ▸ hg, Subsingleton.pairwise,
    isPreconnected_of_forall z fun q hq => ⟨_, connectedComponentIn_subset _ q, hp z hz q hq,
      mem_connectedComponentIn hq, isPreconnected_connectedComponentIn⟩, hz⟩

/-- The circle `y = 0` as an attaching family. -/
theorem attaching_curveA : (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (curveA i)) ∧
    Pairwise (Function.onFun Disjoint (range ∘ curveA)) ∧
    IsPreconnected (Manifold3.circleSet curveA)ᶜ ∧ point ∉ Manifold3.circleSet curveA :=
  attaching (isSmoothEmbedding_meridianCurve 1 0) (fun _ hp _ hq => circleSet_fin_one curveA ▸
    mem_compl_meridian (fun h => hp (mem_range_meridianCurve.2 h))
      fun h => hq (mem_range_meridianCurve.2 h)) fun h => exp_pi_ne_one (proj_mem_curveA.1 h)

/-- The circle `x = 0` as an attaching family. -/
theorem attaching_curveB : (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (curveB i)) ∧
    Pairwise (Function.onFun Disjoint (range ∘ curveB)) ∧
    IsPreconnected (Manifold3.circleSet curveB)ᶜ ∧ point ∉ Manifold3.circleSet curveB :=
  attaching (isSmoothEmbedding_longitudeCurve 1 0) (fun _ hp _ hq => circleSet_fin_one curveB ▸
    mem_compl_longitude (fun h => hp (mem_range_longitudeCurve.2 h))
      fun h => hq (mem_range_longitudeCurve.2 h)) fun h => exp_pi_ne_one (proj_mem_curveB.1 h)

/-- The framing as an attaching family. -/
theorem attaching_curveC (m : ℤ) :
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (curveC m i)) ∧
    Pairwise (Function.onFun Disjoint (range ∘ curveC m)) ∧
    IsPreconnected (Manifold3.circleSet (curveC m))ᶜ ∧ point ∉ Manifold3.circleSet (curveC m) :=
  attaching (isSmoothEmbedding_graphCurve (framing_exp m) (by fun_prop) 0)
    (fun _ hp _ hq => (isPreconnected_compl_graphCurve (by fun_prop) 0).subset_connectedComponentIn
      hq Subset.rfl hp) (point_notMem_curveC m)

/-- Every point of the torus is one over the plane. -/
theorem exists_proj_eq (q : AngleTorus) : ∃ z, AngleTorus.proj z = q :=
  ⟨⟨(q.1 : ℂ).arg, (q.2 : ℂ).arg⟩, Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩

/-- Off whole numbers of turns the number of turns is locally constant. -/
theorem eventually_turns_eq {x : ℝ} (h : Circle.exp x ≠ 1) : ∀ᶠ y in 𝓝 x, turns y = turns x := by
  have hne : x / (2 * π) ≠ ⌊x / (2 * π)⌋ := fun e => h (Circle.exp_eq_one.2 ⟨_, by
    rw [← e]; field_simp⟩)
  have hc : ContinuousAt (fun y : ℝ => y / (2 * π)) x := by fun_prop
  filter_upwards [hc.eventually (Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le _) hne.symm)
    (Int.lt_floor_add_one _))] with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- **The domain is locally constant** off the three circles. -/
theorem eventually_eq (m : ℤ) {q : AngleTorus}
    (hq : q ∉ range (curveA 0) ∪ range (curveB 0) ∪ range (curveC m 0)) :
    ∀ᶠ p in 𝓝 q, domain m p = domain m q := by
  obtain ⟨a, rfl⟩ := exists_proj_eq q
  simp only [mem_union, proj_mem_curveA, proj_mem_curveB, proj_mem_curveC, not_or] at hq
  obtain ⟨⟨hA, hB⟩, hC⟩ := hq
  have h1 : ∀ᶠ z : ℂ in 𝓝 a, level m z = level m a := by
    have c1 : ContinuousAt (fun z : ℂ => z.im - m * z.re - π / 2) a := by fun_prop
    filter_upwards [c1.eventually (eventually_turns_eq hC),
      Complex.continuous_im.continuousAt.eventually (eventually_turns_eq hA),
      Complex.continuous_re.continuousAt.eventually (eventually_turns_eq hB)] with z e1 e2 e3
    rw [level, level, e1, e2, e3]
  set p₀ := AngleTorus.proj a
  have hlim : Tendsto (fun p => a + (chartAt ℂ p₀ p - chartAt ℂ p₀ p₀)) (𝓝 p₀) (𝓝 a) := by
    have := (chartAt ℂ p₀).continuousAt (mem_chart_source ℂ p₀)
    simpa using (this.sub_const (chartAt ℂ p₀ p₀)).const_add a
  filter_upwards [hlim.eventually h1, (chartAt ℂ p₀).open_source.mem_nhds (mem_chart_source ℂ p₀)]
    with p hp hps
  have e := chartAt_symm_add a (chartAt ℂ p₀ p - chartAt ℂ p₀ p₀)
  rw [add_sub_cancel, (chartAt ℂ p₀).left_inv hps] at e
  rw [domain, domain, show count m p = level m a by rw [e, count_proj, hp], count_proj]

/-- **The jumps of the domain** across the three circles, off the others: `-1`, `-m` and `1`. -/
theorem eventually_jump (m : ℤ) (s : Circle) :
    (curveA 0 s ∉ range (curveB 0) ∪ range (curveC m 0) → ∀ᶠ r : ℝ in 𝓝[>] 0,
      domain m ((chartAt ℂ (curveA 0 s)).symm (chartAt ℂ (curveA 0 s) (curveA 0 s) +
          r * (Complex.I * velocity (curveA 0) s))) -
        domain m ((chartAt ℂ (curveA 0 s)).symm (chartAt ℂ (curveA 0 s) (curveA 0 s) -
          r * (Complex.I * velocity (curveA 0) s))) = -1) ∧
    (curveB 0 s ∉ range (curveA 0) ∪ range (curveC m 0) → ∀ᶠ r : ℝ in 𝓝[>] 0,
      domain m ((chartAt ℂ (curveB 0 s)).symm (chartAt ℂ (curveB 0 s) (curveB 0 s) +
          r * (Complex.I * velocity (curveB 0) s))) -
        domain m ((chartAt ℂ (curveB 0 s)).symm (chartAt ℂ (curveB 0 s) (curveB 0 s) -
          r * (Complex.I * velocity (curveB 0) s))) = -m) ∧
    (curveC m 0 s ∉ range (curveA 0) ∪ range (curveB 0) → ∀ᶠ r : ℝ in 𝓝[>] 0,
      domain m ((chartAt ℂ (curveC m 0 s)).symm (chartAt ℂ (curveC m 0 s) (curveC m 0 s) +
          r * (Complex.I * velocity (curveC m 0) s))) -
        domain m ((chartAt ℂ (curveC m 0 s)).symm (chartAt ℂ (curveC m 0 s) (curveC m 0 s) -
          r * (Complex.I * velocity (curveC m 0) s))) = 1) := by
  classical
  have key : ∀ (q : AngleTorus) (v : ℂ),
      ∀ᶠ r : ℝ in 𝓝[>] 0, domain m ((chartAt ℂ q).symm (chartAt ℂ q q + r * v)) -
        domain m ((chartAt ℂ q).symm (chartAt ℂ q q - r * v)) =
      (if q ∈ range (curveC m 0) then (SignType.sign (v.im - m * v.re) : ℤ) else 0) -
        (if q ∈ range (curveA 0) then (SignType.sign v.im : ℤ) else 0) +
        m * (if q ∈ range (curveB 0) then (SignType.sign v.re : ℤ) else 0) := fun q v => by
    obtain ⟨a, rfl⟩ := exists_proj_eq q
    simp only [proj_mem_curveA, proj_mem_curveB, proj_mem_curveC]
    filter_upwards [eventually_level m a v] with r hr
    rw [sub_eq_add_neg (chartAt ℂ _ _), chartAt_symm_add, chartAt_symm_add, domain, domain,
      count_proj, count_proj, ← sub_eq_add_neg, sub_sub_sub_cancel_right, hr]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [mem_union, not_or] at h
    filter_upwards [key (curveA 0 s) (Complex.I * velocity (curveA 0) s)] with r hr
    rw [hr, if_neg h.1, if_neg h.2, if_pos (mem_range_self s), curveA, velocity_meridianCurve]
    simp
  · simp only [mem_union, not_or] at h
    filter_upwards [key (curveB 0 s) (Complex.I * velocity (curveB 0) s)] with r hr
    rw [hr, if_neg h.1, if_neg h.2, if_pos (mem_range_self s), curveB, velocity_longitudeCurve]
    simp
  · simp only [mem_union, not_or] at h
    filter_upwards [key (curveC m 0 s) (Complex.I * velocity (curveC m 0) s)] with r hr
    rw [hr, if_neg h.1, if_neg h.2, if_pos (mem_range_self s), velocity_curveC]
    have h1 : (Complex.I * (1 + m * Complex.I)).im = 1 := by simp
    have h2 : (Complex.I * (1 + m * Complex.I)).re = -m := by simp
    rw [h1, h2, sign_pos (by nlinarith [sq_nonneg (m : ℝ)])]
    simp

end FloerAnalysis.FramedUnknot

end
