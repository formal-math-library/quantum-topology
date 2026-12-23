/-
The triples of the torus with two coordinate circles and one of rational slope.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknot
import Canon.Lemmas.FurtherNotions.ChernSquare.SlopeCurve

/-!
# Triples with a circle of rational slope

The circles `y = 0`, `x = 0` and `p x + q y = π / 2` of the torus of two angles, for coprime
positive `p` and `q`, are a triple in general position.  Its periodic domains are the multiples of
one with the boundary `-q a + p b - c`, which is nowhere positive when the basepoint is on the
diagonal just before the origin, and has the square `-p q`.

## Main definitions

* `FurtherNotions.ChernSquare.slopePoint p q`: the basepoint.
* `FurtherNotions.ChernSquare.slopeDomain p q`: the periodic domain.

## Main results

* `FurtherNotions.ChernSquare.isPointedTriple_slope`: the triple.
* `FurtherNotions.ChernSquare.slopeDomain_nonpos`: the domain is nowhere positive.
* `FurtherNotions.ChernSquare.eq_mul_slopeDomain`: it spans the periodic domains.
* `FurtherNotions.ChernSquare.hasIntersectionPairing_slopeDomain`: its square.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer HeegaardFloer.AngleTorus

noncomputable section

namespace FurtherNotions.ChernSquare

open FloerAnalysis FloerAnalysis.FramedUnknot FloerAnalysis.LensDiagram TorusCircles

variable {p q : ℕ}

/-- The basepoint, on the diagonal just before the origin. -/
def slopePoint (p q : ℕ) : AngleTorus :=
  proj ⟨-(π / (p + q)), -(π / (p + q))⟩

/-- The basepoint is off the three circles. -/
theorem slopePoint_notMem (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) :
    slopePoint p q ∉ range (curveA 0) ∧ slopePoint p q ∉ range (curveB 0) ∧
      slopePoint p q ∉ range (slopeCurve p q 0) := by
  have hπ := Real.pi_pos
  have hpq : (2 : ℝ) ≤ p + q := by exact_mod_cast (by omega : 2 ≤ p + q)
  have h1 : Circle.exp (-(π / (p + q))) ≠ 1 := fun e => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 e
    have e1 : -1 = (2 * n * (p + q) : ℝ) := by
      field_simp at hn
      linarith
    have e2 : (-1 : ℤ) = 2 * n * (p + q) := by exact_mod_cast e1
    have : (-1 : ℤ) = 2 * (n * (p + q)) := by rw [e2]; ring
    omega
  refine ⟨fun e => h1 (proj_mem_curveA.1 e), fun e => h1 (proj_mem_curveB.1 e), fun e => ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ((proj_mem_slopeCurve hq h).1 e)
  have e1 : -3 = (4 * n : ℝ) := by
    have : (p : ℝ) * -(π / (p + q)) + q * -(π / (p + q)) = -π := by
      field_simp
      ring
    simp only at hn
    rw [this] at hn
    have : -3 * π = 4 * n * π := by linarith
    exact mul_right_cancel₀ hπ.ne' this
  have e2 : (-3 : ℤ) = 4 * n := by exact_mod_cast e1
  omega

/-- **The three circles are a pointed triple.** -/
theorem isPointedTriple_slope (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) :
    IsPointedTriple curveA curveB (slopeCurve p q) (slopePoint p q) := by
  obtain ⟨zA, zB, zC⟩ := slopePoint_notMem hp hq h
  have hA : ∀ i s, velocity (curveA i) s = 1 := velocity_meridianCurve 1
  have hB : ∀ i s, velocity (curveB i) s = Complex.I := velocity_longitudeCurve 1
  have hC : ∀ i s, velocity (slopeCurve p q i) s = -(q : ℂ) + p * Complex.I := fun _ s =>
    (isStraight_slopeCurve p q).velocity_eq s
  refine ⟨Surface.isOfType_torus,
    attaching (isSmoothEmbedding_meridianCurve 1 0) (fun _ hp _ hq => circleSet_fin_one curveA ▸
      mem_compl_meridian (fun h => hp (mem_range_meridianCurve.2 h))
        fun h => hq (mem_range_meridianCurve.2 h)) zA,
    attaching (isSmoothEmbedding_longitudeCurve 1 0) (fun _ hp _ hq => circleSet_fin_one curveB ▸
      mem_compl_longitude (fun h => hp (mem_range_longitudeCurve.2 h))
        fun h => hq (mem_range_longitudeCurve.2 h)) zB,
    attaching (isSmoothEmbedding_slopeCurve hq h) (fun _ hp _ hq =>
      (isPreconnected_compl_slopeCurve ‹0 < q› h).subset_connectedComponentIn hq Subset.rfl hp) zC,
    fun i j s t _ => ?_, fun i j s t _ => ?_, fun i j s t _ => ?_, ?_⟩
  · rw [crossingSign, hA, hB]
    simp
  · have e : 0 < ((starRingEnd ℂ) 1 * (-(q : ℂ) + p * Complex.I)).im := by simpa using hp
    rw [crossingSign, hA, hC, sign_pos e]
    decide
  · have e : 0 < ((starRingEnd ℂ) Complex.I * (-(q : ℂ) + p * Complex.I)).im := by simpa using hq
    rw [crossingSign, hB, hC, sign_pos e]
    decide
  · simp only [circleSet_fin_one]
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := exists_proj_eq x
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have e := (mem_range_slopeCurve hq h).1 h3
    rw [show (proj z).1 = 1 from proj_mem_curveB.1 h2,
      show (proj z).2 = 1 from proj_mem_curveA.1 h1, one_zpow, one_zpow, mul_one] at e
    exact exp_half_pi_ne_one e.symm

/-- The count of the lines over the three circles at a point of the plane. -/
def slopeLevel (p q : ℕ) (z : ℂ) : ℤ :=
  turns (p * z.re + q * z.im - π / 2) - p * turns z.re - q * turns z.im

/-- The count at a point of the torus. -/
def slopeCount (p q : ℕ) (x : AngleTorus) : ℤ :=
  slopeLevel p q ⟨(x.1 : ℂ).arg, (x.2 : ℂ).arg⟩

/-- The count descends to the torus. -/
theorem slopeCount_proj (p q : ℕ) (z : ℂ) : slopeCount p q (proj z) = slopeLevel p q z := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.re))
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.im))
  show slopeLevel p q
    ⟨((Circle.exp z.re : Circle) : ℂ).arg, ((Circle.exp z.im : Circle) : ℂ).arg⟩ = _
  rw [hk, hl]
  simp only [slopeLevel]
  have h : p * (z.re + k * (2 * π)) + q * (z.im + l * (2 * π)) - π / 2 =
      p * z.re + q * z.im - π / 2 + ((p * k + q * l : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  rw [h, turns_add, turns_add, turns_add]
  ring

/-- The periodic domain of the three circles: the count less its value at the basepoint. -/
def slopeDomain (p q : ℕ) (x : AngleTorus) : ℤ :=
  slopeCount p q x - slopeCount p q (slopePoint p q)

/-- The count at the basepoint. -/
theorem slopeCount_slopePoint (hp : 0 < p) (hq : 0 < q) :
    slopeCount p q (slopePoint p q) = p + q - 1 := by
  have hπ := Real.pi_pos
  have hpq : (2 : ℝ) ≤ p + q := by exact_mod_cast (by omega : 2 ≤ p + q)
  have h1 : turns (-(π / (p + q))) = -1 := by
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      have : π / (p + q) ≤ π := div_le_self hπ.le (by linarith)
      push_cast
      linarith
    · rw [div_lt_iff₀ (by positivity)]
      have : 0 < π / ((p : ℝ) + q) := by positivity
      push_cast
      linarith
  have h2 : turns (p * -(π / (p + q)) + q * -(π / (p + q)) - π / 2) = -1 := by
    have e : (p : ℝ) * -(π / (p + q)) + q * -(π / (p + q)) - π / 2 = -(3 / 4) * (2 * π) := by
      field_simp
      ring
    rw [e, turns, mul_div_assoc, div_self (by positivity)]
    norm_num
  rw [slopePoint, slopeCount_proj, slopeLevel, h1, h2]
  ring

/-- **The domain is nowhere positive.** -/
theorem slopeDomain_nonpos (hp : 0 < p) (hq : 0 < q) (x : AngleTorus) : slopeDomain p q x ≤ 0 := by
  have hπ := Real.pi_pos
  obtain ⟨z, rfl⟩ := exists_proj_eq x
  rw [slopeDomain, slopeCount_slopePoint hp hq, slopeCount_proj, slopeLevel]
  have h1 := Int.lt_floor_add_one (z.re / (2 * π))
  have h2 := Int.lt_floor_add_one (z.im / (2 * π))
  have h3 := Int.floor_le ((p * z.re + q * z.im - π / 2) / (2 * π))
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (p * z.re + q * z.im - π / 2) / (2 * π) =
      p * (z.re / (2 * π)) + q * (z.im / (2 * π)) - 1 / 4 := by
    field_simp
    ring
  have key : (turns (p * z.re + q * z.im - π / 2) : ℝ) <
      p * (turns z.re + 1) + q * (turns z.im + 1) := by
    refine h3.trans_lt ?_
    rw [e]
    have := mul_lt_mul_of_pos_left h1 hp'
    have := mul_lt_mul_of_pos_left h2 hq'
    simp only [turns]
    linarith
  have : turns (p * z.re + q * z.im - π / 2) < p * (turns z.re + 1) + q * (turns z.im + 1) := by
    exact_mod_cast key
  linarith

open Classical in
/-- The jumps of the domain along a line. -/
theorem eventually_slopeDomain (hq : 0 < q) (h : p.Coprime q) (x : AngleTorus) (v : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      slopeDomain p q ((chartAt ℂ x).symm (chartAt ℂ x x + r * v)) -
        slopeDomain p q ((chartAt ℂ x).symm (chartAt ℂ x x - r * v)) =
      (if x ∈ range (slopeCurve p q 0) then (SignType.sign (p * v.re + q * v.im) : ℤ) else 0) -
        p * (if x ∈ range (curveB 0) then (SignType.sign v.re : ℤ) else 0) -
        q * (if x ∈ range (curveA 0) then (SignType.sign v.im : ℤ) else 0) := by
  obtain ⟨a, rfl⟩ := exists_proj_eq x
  simp only [proj_mem_curveA, proj_mem_curveB, proj_mem_slopeCurve hq h]
  filter_upwards [eventually_turns (p * a.re + q * a.im - π / 2) (p * v.re + q * v.im),
    eventually_turns a.re v.re, eventually_turns a.im v.im] with r h1 h2 h3
  have e1 : p * (a.re + r * v.re) + q * (a.im + r * v.im) - π / 2 =
      p * a.re + q * a.im - π / 2 + r * (p * v.re + q * v.im) := by ring
  have e2 : p * (a.re - r * v.re) + q * (a.im - r * v.im) - π / 2 =
      p * a.re + q * a.im - π / 2 - r * (p * v.re + q * v.im) := by ring
  rw [sub_eq_add_neg (chartAt ℂ _ _), TorusTriple.chartAt_symm_add, TorusTriple.chartAt_symm_add,
    slopeDomain, slopeDomain, slopeCount_proj, slopeCount_proj, ← sub_eq_add_neg,
    sub_sub_sub_cancel_right, ← h1, ← h2, ← h3]
  simp only [slopeLevel, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, e1, e2]
  ring

/-- **The domain is locally constant** off the three circles. -/
theorem eventually_slopeDomain_eq (hq : 0 < q) (h : p.Coprime q) {x : AngleTorus}
    (hA : x ∉ range (curveA 0)) (hB : x ∉ range (curveB 0)) (hC : x ∉ range (slopeCurve p q 0)) :
    ∀ᶠ y in 𝓝 x, slopeDomain p q y = slopeDomain p q x := by
  obtain ⟨a, rfl⟩ := exists_proj_eq x
  rw [proj_mem_curveA] at hA
  rw [proj_mem_curveB] at hB
  rw [proj_mem_slopeCurve hq h] at hC
  have h1 : ∀ᶠ z : ℂ in 𝓝 a, slopeLevel p q z = slopeLevel p q a := by
    have c1 : ContinuousAt (fun z : ℂ => p * z.re + q * z.im - π / 2) a := by fun_prop
    filter_upwards [c1.eventually (eventually_turns_eq hC),
      Complex.continuous_im.continuousAt.eventually (eventually_turns_eq hA),
      Complex.continuous_re.continuousAt.eventually (eventually_turns_eq hB)] with z e1 e2 e3
    rw [slopeLevel, slopeLevel, e1, e2, e3]
  set p₀ := proj a
  have hlim : Tendsto (fun y => a + (chartAt ℂ p₀ y - chartAt ℂ p₀ p₀)) (𝓝 p₀) (𝓝 a) := by
    have := (chartAt ℂ p₀).continuousAt (mem_chart_source ℂ p₀)
    simpa using (this.sub_const (chartAt ℂ p₀ p₀)).const_add a
  filter_upwards [hlim.eventually h1, (chartAt ℂ p₀).open_source.mem_nhds (mem_chart_source ℂ p₀)]
    with y hy hys
  have e := TorusTriple.chartAt_symm_add a (chartAt ℂ p₀ y - chartAt ℂ p₀ p₀)
  rw [add_sub_cancel, (chartAt ℂ p₀).left_inv hys] at e
  rw [slopeDomain, slopeDomain, show slopeCount p q y = slopeLevel p q a by
    rw [e, slopeCount_proj, hy], slopeCount_proj]

/-- **The domain is periodic**, with the boundary `-q a + p b - c`. -/
theorem hasPeriodicBoundary_slopeDomain (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) :
    HasPeriodicBoundary curveA curveB (slopeCurve p q) (slopePoint p q) (slopeDomain p q)
      (fun _ => -q) (fun _ => p) (fun _ => -1) := by
  have hC : ∀ s, velocity (slopeCurve p q 0) s = -(q : ℂ) + p * Complex.I :=
    (isStraight_slopeCurve p q).velocity_eq
  refine ⟨fun x hx y hy => ?_, sub_self _, fun i s hs => ?_, fun i s hs => ?_, fun i s hs => ?_⟩
  · simp only [offTriple, circleSet_fin_one] at hx hy
    refine isPreconnected_connectedComponentIn.constant (fun w hw => ?_) hy
      (mem_connectedComponentIn hx)
    have hw' := connectedComponentIn_subset _ _ hw
    exact (ContinuousAt.congr continuousAt_const ((eventually_slopeDomain_eq hq h
      (fun h' => hw' (Or.inl (Or.inl h'))) (fun h' => hw' (Or.inl (Or.inr h')))
      fun h' => hw' (Or.inr h')).mono fun _ h => h.symm)).continuousWithinAt
  all_goals
    obtain rfl := Subsingleton.elim 0 i
    simp only [otherCircles_fin_one, circleSet_fin_one, mem_union, not_or] at hs
  · filter_upwards [eventually_slopeDomain hq h (curveA 0 s) (Complex.I * velocity (curveA 0) s)]
      with r hr
    rw [hr, if_neg hs.2, if_neg hs.1, if_pos (mem_range_self s), curveA, velocity_meridianCurve]
    simp
  · filter_upwards [eventually_slopeDomain hq h (curveB 0 s) (Complex.I * velocity (curveB 0) s)]
      with r hr
    rw [hr, if_neg hs.2, if_neg hs.1, if_pos (mem_range_self s), curveB, velocity_longitudeCurve]
    simp
  · filter_upwards [eventually_slopeDomain hq h (slopeCurve p q 0 s)
      (Complex.I * velocity (slopeCurve p q 0) s)] with r hr
    have e : p * (Complex.I * (-(q : ℂ) + p * Complex.I)).re +
        q * (Complex.I * (-(q : ℂ) + p * Complex.I)).im < 0 := by
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      simp
      nlinarith [sq_nonneg (q : ℝ)]
    rw [hC, if_neg hs.2, if_neg hs.1, if_pos (mem_range_self s), sign_neg e] at hr
    simpa [hC] using hr

/-- **The periodic domains** are the multiples of one, off the circles. -/
theorem eq_mul_slopeDomain (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {R : AngleTorus → ℤ}
    {ja jb jc : Fin 1 → ℤ}
    (hR : HasPeriodicBoundary curveA curveB (slopeCurve p q) (slopePoint p q) R ja jb jc) :
    ∀ x ∈ offTriple curveA curveB (slopeCurve p q), R x = -jc 0 * slopeDomain p q x := by
  have hT := isPointedTriple_slope hp hq h
  have hD := hasPeriodicBoundary_slopeDomain hp hq h
  have hd := hR.combination 1 (jc 0) hD
  have h1 := hT.sum_boundary_left hd 0
  have h2 := hT.sum_boundary_middle hd 0
  have h3 := hT.sum_boundary_left hD 0
  have h4 := hT.sum_boundary_middle hD 0
  simp only [Fin.sum_univ_one, algebraicIntersection_swap (curveA 0) (curveB 0),
    algebraicIntersection_curveA_curveB, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  have hz : HasPeriodicBoundary curveA curveB (slopeCurve p q) (slopePoint p q)
      ((1 : ℤ) • R + jc 0 • slopeDomain p q) 0 0 0 := by
    convert hd using 1 <;> funext i <;> obtain rfl := Subsingleton.elim 0 i <;> simp <;> linarith
  intro x hx
  have := hT.eq_zero_of_boundary_zero hz x hx
  simp at this
  linarith

/-- The second circle and the third cross `q` times. -/
theorem algebraicIntersection_slopeCurve (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) :
    algebraicIntersection (curveB 0) (slopeCurve p q 0) = q := by
  have := (isPointedTriple_slope hp hq h).sum_boundary_middle
    (hasPeriodicBoundary_slopeDomain hp hq h) 0
  simp only [Fin.sum_univ_one, algebraicIntersection_swap (curveA 0) (curveB 0),
    algebraicIntersection_curveA_curveB] at this
  linarith

/-- **The square of the domain** is `-p q`. -/
theorem hasIntersectionPairing_slopeDomain (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) :
    HasIntersectionPairing curveA curveB (slopeCurve p q) (slopePoint p q) (slopeDomain p q)
      (slopeDomain p q) (-(p * q)) :=
  ⟨_, _, _, _, _, _, hasPeriodicBoundary_slopeDomain hp hq h,
    hasPeriodicBoundary_slopeDomain hp hq h, by
      simp [algebraicIntersection_slopeCurve hp hq h]⟩

end FurtherNotions.ChernSquare
