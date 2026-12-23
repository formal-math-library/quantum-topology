/-
The curved triangle in the plane over the finger move, with its conformal map.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Map
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.PlaneTriangleRegion

/-!
# The conformal triangle of the finger move

The explicit map of the disc goes onto the triangle `π / 2 ≤ y ≤ π`, `π + cos y ≤ x ≤ π` and
preserves the orientation at the centre, so this triangle is a triangular region of the plane.

## Main definitions

* `FloerTheory.FingerTriangle.curvedTriangle`, `openCurvedTriangle`: the triangle and its inside.
* `FloerTheory.FingerTriangle.meridianLine`, `leftSides`: the lines and the curve over the circles.

## Main results

* `FloerTheory.FingerTriangle.image_closedBall_planeMap`, `image_ball_planeMap`.
* `FloerTheory.FingerTriangle.exists_planeRegion`: the conformal map.
-/

open scoped Manifold Real Topology
open Set Metric Filter Complex FloerAnalysis FloerAnalysis.NICE HeegaardFloer HeegaardFloer.ModelDisk

noncomputable section

namespace FloerTheory.FingerTriangle

/-- The triangle in the plane. -/
def curvedTriangle : Set ℂ :=
  {w | π / 2 ≤ w.im ∧ w.im ≤ π ∧ π + Real.cos w.im ≤ w.re ∧ w.re ≤ π}

/-- The inside of the triangle. -/
def openCurvedTriangle : Set ℂ :=
  {w | π / 2 < w.im ∧ w.im < π ∧ π + Real.cos w.im < w.re ∧ w.re < π}

/-- The line over the meridian next to the triangle. -/
def meridianLine : Set ℂ := {w | w.im = π}

/-- The line over the longitude and the curve over the finger next to the triangle. -/
def leftSides : Set ℂ := {w | w.re = π ∨ w.re = π + Real.cos w.im}

/-- The values lie in the triangle, those of the open disc inside. -/
theorem planeMap_mem_curvedTriangle {z : ℂ} (hz : ‖z‖ ≤ 1) :
    planeMap z ∈ curvedTriangle ∧ (‖z‖ < 1 → planeMap z ∈ openCurvedTriangle) := by
  obtain ⟨-, b1, b2⟩ := planeMap_mem hz
  obtain ⟨h0, -, h1⟩ := level_mem hz
  obtain ⟨s1, s2⟩ := abs_le.1 (abs_share_le hz)
  have hr : (planeMap z).re = π - (1 + share z) / 2 * Real.cos (π / 2 * level z) := rfl
  have hc : Real.cos (planeMap z).im = -Real.cos (π / 2 * level z) := by
    rw [show (planeMap z).im = π - π / 2 * level z from rfl, Real.cos_pi_sub]
  have hc0 : 0 ≤ Real.cos (π / 2 * level z) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  refine ⟨⟨b1, b2, by rw [hr, hc]; nlinarith, by rw [hr]; nlinarith⟩, fun hlt => ?_⟩
  obtain ⟨l0, -, l1, -⟩ := level_mem_ball hlt
  obtain ⟨t1, t2⟩ := abs_lt.1 (abs_share_lt hlt)
  have hc1 : 0 < Real.cos (π / 2 * level z) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hi : (planeMap z).im = π - π / 2 * level z := rfl
  exact ⟨by rw [hi]; nlinarith [Real.pi_pos], by rw [hi]; nlinarith [Real.pi_pos],
    by rw [hr, hc]; nlinarith, by rw [hr]; nlinarith⟩

/-- The left inverse is also a right inverse away from the vertex at height `π / 2`. -/
theorem planeMap_recover {w : ℂ} (hw : w ∈ curvedTriangle) (h : π / 2 < w.im) :
    planeMap (recover w) = w ∧ ‖recover w‖ ≤ 1 ∧
      (w ∈ openCurvedTriangle → ‖recover w‖ < 1) := by
  obtain ⟨-, h2, h3, h4⟩ := hw
  have hπ := Real.pi_pos
  set l := 2 / π * (π - w.im) with hl
  set s := 2 * (π - w.re) / Real.cos (π / 2 * l) - 1 with hs
  set i := s * √(1 - l ^ 2) with hi
  have hl' : π / 2 * l = π - w.im := by rw [hl]; field_simp
  have hl0 : 0 ≤ l := by nlinarith
  have hl1 : l < 1 := by nlinarith
  have hcw : Real.cos w.im = -Real.cos (π / 2 * l) := by
    rw [hl', Real.cos_pi_sub, neg_neg]
  have hc : 0 < Real.cos (π / 2 * l) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hs1 : s * Real.cos (π / 2 * l) = 2 * (π - w.re) - Real.cos (π / 2 * l) := by
    rw [hs, sub_mul, one_mul, div_mul_cancel₀ _ hc.ne']
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - l ^ 2 by nlinarith)
  have hs2 : s ^ 2 ≤ 1 := by
    have : -1 ≤ s ∧ s ≤ 1 := ⟨le_of_mul_le_mul_right (by linarith) hc,
      le_of_mul_le_mul_right (by linarith) hc⟩
    nlinarith
  have hi2 : i ^ 2 ≤ 1 - l ^ 2 := by
    rw [hi, mul_pow, hsq]
    exact mul_le_of_le_one_left (by nlinarith) hs2
  have hle : l ≤ √(1 - i ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsi := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - i ^ 2 by nlinarith)
  have hz : recover w = ⟨√(1 - i ^ 2) - 2 * l, i⟩ := rfl
  have hlev : level (recover w) = l := by rw [hz, level]; ring
  have hsh : share (recover w) = s := by
    rw [share, hlev, hz]
    exact mul_div_cancel_right₀ s (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hn : ‖recover w‖ ^ 2 = 1 - 4 * l * (√(1 - i ^ 2) - l) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    linear_combination hsi
  have hn1 : ‖recover w‖ ≤ 1 := by
    nlinarith [norm_nonneg (recover w), mul_nonneg hl0 (sub_nonneg.2 hle)]
  clear_value i s l
  refine ⟨Complex.ext ?_ ?_, hn1, fun ho => ?_⟩
  · simp only [planeMap, hlev, hsh]
    linear_combination (-1 / 2 : ℝ) * hs1
  · simp only [planeMap, hlev]
    linarith
  · obtain ⟨-, o2, o3, o4⟩ := ho
    have hlp : 0 < l := by nlinarith
    have hs3 : s ^ 2 < 1 := by
      have : -1 < s ∧ s < 1 := ⟨lt_of_mul_lt_mul_right (by linarith) hc.le,
        lt_of_mul_lt_mul_right (by linarith) hc.le⟩
      nlinarith
    have hi3 : i ^ 2 < 1 - l ^ 2 := by
      rw [hi, mul_pow, hsq]
      exact mul_lt_of_lt_one_left (by nlinarith) hs3
    have hlt : l < √(1 - i ^ 2) := (Real.lt_sqrt hl0).2 (by linarith)
    refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
    rw [hn, mul_assoc]
    linarith [mul_pos hlp (sub_pos.2 hlt)]

/-- The closed disc goes onto the triangle. -/
theorem image_closedBall_planeMap : planeMap '' closedBall 0 1 = curvedTriangle := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (planeMap_mem_curvedTriangle (mem_closedBall_zero_iff.1 hz)).1
  · rcases hw.1.lt_or_eq with h | h
    · exact ⟨recover w, mem_closedBall_zero_iff.2 (planeMap_recover hw h).2.1,
        (planeMap_recover hw h).1⟩
    · refine ⟨-1, by simp, planeMap_vertices.2.1.trans (Complex.ext ?_ h)⟩
      obtain ⟨-, -, h3, h4⟩ := hw
      rw [← h, Real.cos_pi_div_two, add_zero] at h3
      exact le_antisymm h3 h4

/-- The open disc goes onto the inside. -/
theorem image_ball_planeMap : planeMap '' ball 0 1 = openCurvedTriangle := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    exact (planeMap_mem_curvedTriangle hz.le).2 hz
  · obtain ⟨h1, h2, h3, h4⟩ := hw
    obtain ⟨he, -, hlt⟩ := planeMap_recover ⟨h1.le, h2.le, h3.le, h4.le⟩ h1
    exact ⟨recover w, mem_ball_zero_iff.2 (hlt ⟨h1, h2, h3, h4⟩), he⟩

/-- The map is injective on the closed disc. -/
theorem injOn_closedBall_planeMap : InjOn planeMap (closedBall 0 1) := by
  intro z hz w hw h
  rw [mem_closedBall_zero_iff] at hz hw
  obtain ⟨hz0, -, hz1⟩ := level_mem hz
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [planeMap] at hi hr
  have hl : level z = level w := mul_left_cancel₀ (show π / 2 ≠ 0 by positivity) (by linarith)
  rcases hz1.lt_or_eq with hlt | heq
  · have hc : 0 < Real.cos (π / 2 * level z) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [← hl] at hr
    have hs : share z = share w := by
      have := mul_right_cancel₀ hc.ne' (show (1 + share z) / 2 * Real.cos (π / 2 * level z) =
        (1 + share w) / 2 * Real.cos (π / 2 * level z) by linarith)
      linarith
    have him : z.im = w.im := by
      rw [share, share, ← hl] at hs
      exact (div_left_inj' (Real.sqrt_pos.2 (by nlinarith)).ne').1 hs
    refine Complex.ext ?_ him
    rw [level, level, him] at hl
    linarith
  · have key : ∀ u : ℂ, ‖u‖ ≤ 1 → level u = 1 → u = -1 := by
      intro u hu hlu
      have h1 := abs_le.1 (abs_re_le_sqrt hu)
      have h2 : √(1 - u.im ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
      rw [level] at hlu
      have hre : u.re = -1 := by linarith
      have hn := Complex.sq_norm u
      rw [Complex.normSq_apply] at hn
      refine Complex.ext (by simp [hre]) ?_
      simp only [neg_im, one_im, neg_zero]
      nlinarith [norm_nonneg u]
    rw [key z hz heq, key w hw (hl ▸ heq)]

/-- The inside is open and contains every interior point of the triangle. -/
theorem openCurvedTriangle_spec :
    IsOpen openCurvedTriangle ∧ interior curvedTriangle ⊆ openCurvedTriangle := by
  have hr := Complex.continuous_re
  have hi := Complex.continuous_im
  have hcu : Continuous fun w : ℂ => π + Real.cos w.im :=
    continuous_const.add (Real.continuous_cos.comp hi)
  refine ⟨(isOpen_lt continuous_const hi).inter ((isOpen_lt hi continuous_const).inter
    ((isOpen_lt hcu hr).inter (isOpen_lt hr continuous_const))), fun w hw => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
  obtain ⟨h1, h2, h3, h4⟩ := hb (mem_ball_self hε)
  have hd : ∀ d : ℂ, ‖d‖ = ε / 2 → w + d ∈ curvedTriangle := fun d hd => hb <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hd]
    linarith
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by simp [abs_of_pos hε]
  have a1 := hd _ hn
  have a2 := hd _ ((norm_neg _).trans hn)
  have a3 := hd (((ε / 2 : ℝ) : ℂ) * I) (by rw [norm_mul, hn, Complex.norm_I, mul_one])
  have a4 := hd (-(((ε / 2 : ℝ) : ℂ) * I)) (by
    rw [norm_neg, norm_mul, hn, Complex.norm_I, mul_one])
  simp only [curvedTriangle, mem_ofPred_eq, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im,
    mul_re, mul_im, I_re, I_im, mul_zero, mul_one, add_zero, sub_zero, neg_zero]
    at a1 a2 a3 a4
  exact ⟨by linarith [a4.1], by linarith [a3.2.1], by linarith [a2.2.2.1], by linarith [a1.2.2.2]⟩

/-- At the centre the map keeps the orientation. -/
theorem hasFDerivAt_planeMap_zero :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt planeMap L 0 ∧ 0 < L.det := by
  have hd : DifferentiableAt ℝ planeMap 0 :=
    (contDiffAt_planeMap (by simp)).differentiableAt (by simp)
  refine ⟨_, hd.hasFDerivAt, ?_⟩
  set L := fderiv ℝ planeMap 0
  have hline : ∀ v : ℂ, HasDerivAt (fun t : ℝ => planeMap ((t : ℂ) * v)) (L v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v
    have h2 : HasFDerivAt planeMap L (((0 : ℝ) : ℂ) * v) := by simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have h1 : (L 1).im = π / 4 := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hline 1)
    refine h.unique (HasDerivAt.congr_of_eventuallyEq
      (f := fun t : ℝ => π - π / 2 * ((1 - t) / 2)) ?_ (Eventually.of_forall fun t => ?_))
    · exact (((((hasDerivAt_id (0 : ℝ)).const_sub 1).div_const 2).const_mul (π / 2)).const_sub
        π).congr_deriv (by ring)
    · simp [planeMap, level]
  have h2 : (L I).im = 0 := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hline I)
    refine h.unique (HasDerivAt.congr_of_eventuallyEq
      (f := fun t : ℝ => π - π / 2 * (√(1 - t ^ 2) / 2)) ?_ (Eventually.of_forall fun t => ?_))
    · exact ((((((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).sqrt (by simp)).div_const 2).const_mul
        (π / 2)).const_sub π |>.congr_deriv (by simp)
    · simp [planeMap, level]
  have h3 : (L I).re < 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hline I)
    have hs : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).sqrt (by simp)
    have hl := hs.div_const 2
    have hden := ((hl.pow 2).const_sub 1).sqrt (by norm_num)
    have hsh := (hasDerivAt_id (0 : ℝ)).div hden (by norm_num)
    have hre := ((((hsh.const_add 1).div_const 2).mul ((hl.const_mul (π / 2)).cos))).const_sub π
    have heq : (⇑Complex.reCLM ∘ fun t : ℝ => planeMap ((t : ℂ) * I)) =ᶠ[𝓝 0] _ :=
      Eventually.of_forall fun t => by
        simp only [Function.comp_apply, Complex.reCLM_apply, planeMap, level, share]
        simp
        rfl
    have hval := h.unique (hre.congr_of_eventuallyEq heq)
    simp only [Complex.reCLM_apply] at hval
    rw [hval]
    have hc : 0 < Real.cos (π / 2 * 2⁻¹) := by
      rw [show π / 2 * 2⁻¹ = π / 4 by ring, Real.cos_pi_div_four]
      positivity
    have hq : 0 < √(1 - ((2 : ℝ) ^ 2)⁻¹) := Real.sqrt_pos.2 (by norm_num)
    simp
    exact mul_pos (div_pos (div_pos hq (pow_pos hq 2)) two_pos) hc
  rw [clm_det]
  simp [clmHol, clmAnti, Complex.normSq_apply, h1, h2]
  nlinarith [mul_neg_of_pos_of_neg Real.pi_pos h3]

/-- A point of the circle with non-negative or non-positive real part lies on that half. -/
theorem mem_halfArc {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → z ∈ arc (-(π / 2)) (π / 2)) ∧ (z.re ≤ 0 → z ∈ arc (π / 2) (3 * π / 2)) := by
  have hc : ∀ u : ℂ, ‖u‖ = 1 → circlePoint (arg u) = u := fun u hu => by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at h
    exact h
  refine ⟨fun h => ⟨arg z, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h), hc z hz⟩, fun h => ?_⟩
  have h' := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (-z).re by simpa using h))
  refine ⟨arg (-z) + π, ⟨by linarith [h'.1], by linarith [h'.2]⟩, ?_⟩
  rw [circlePoint_add, show circlePoint π = -1 from Complex.exp_pi_mul_I,
    hc (-z) (by rwa [norm_neg])]
  ring

/-- **The conformal triangle**: the triangle with the inverse of a map of the disc onto it,
holomorphic inside, that sends `-i`, `i`, `-1` to the three vertices and the arcs between them to
the three sides. -/
theorem exists_planeRegion :
    ∃ Φ Ψ : ℂ → ℂ, IsTriangleRegion curvedTriangle meridianLine leftSides Φ Ψ ∧
      Ψ (-I) = ⟨π, π⟩ ∧ Ψ I = ⟨π - 1, π⟩ ∧ Ψ (-1) = ⟨π, π / 2⟩ ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (Ψ z).im = π) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (Ψ z).re = π + Real.cos (Ψ z).im) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (Ψ z).re = π := by
  obtain ⟨ho, hint⟩ := openCurvedTriangle_spec
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_planeMap_zero
  have hside : ∀ {z : ℂ}, ‖z‖ ≤ 1 → planeMap z ∈ leftSides → ‖z‖ = 1 ∧ z.re ≤ 0 := by
    intro z hz h
    obtain ⟨h0, h0', h1⟩ := level_mem hz
    have key : level z = 1 ∨ z.im ^ 2 = 1 - level z ^ 2 := by
      rcases h1.lt_or_eq with hlt | heq
      · have hc : 0 < Real.cos (π / 2 * level z) := Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hq : 0 < 1 - level z ^ 2 := by nlinarith
        refine Or.inr ?_
        have hs : share z ^ 2 = 1 := by
          rcases h with h | h <;> simp only [planeMap, Real.cos_pi_sub] at h <;>
            [rw [show share z = -1 by nlinarith]; rw [show share z = 1 by nlinarith]] <;> norm_num
        rw [share, div_pow, Real.sq_sqrt hq.le, div_eq_one_iff_eq hq.ne'] at hs
        exact hs
      · exact Or.inl heq
    have hsq : √(1 - z.im ^ 2) = level z := by
      rcases key with h | h
      · exact le_antisymm (by rw [h]; exact Real.sqrt_le_one.2 (by nlinarith [sq_nonneg z.im])) h0'
      · rw [h, show 1 - (1 - level z ^ 2) = level z ^ 2 by ring, Real.sqrt_sq h0]
    have hre : z.re = -level z := by
      have : level z = (√(1 - z.im ^ 2) - z.re) / 2 := rfl
      linarith
    have hi : 0 ≤ 1 - z.im ^ 2 := by
      nlinarith [Complex.abs_im_le_norm z, abs_nonneg z.im, sq_abs z.im, norm_nonneg z]
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply] at hn
    have := Real.sq_sqrt hi
    rw [hsq] at this
    exact ⟨by nlinarith [norm_nonneg z], by linarith⟩
  have hright : ∀ {z : ℂ}, ‖z‖ ≤ 1 → planeMap z ∈ meridianLine → ‖z‖ = 1 ∧ 0 ≤ z.re := by
    intro z hz h
    have hl : level z = 0 := by
      simp only [meridianLine, planeMap, mem_ofPred_eq] at h
      nlinarith [Real.pi_pos]
    have hre : z.re = √(1 - z.im ^ 2) := by
      have : level z = (√(1 - z.im ^ 2) - z.re) / 2 := rfl
      linarith
    have hi : 0 ≤ 1 - z.im ^ 2 := by
      nlinarith [Complex.abs_im_le_norm z, abs_nonneg z.im, sq_abs z.im, norm_nonneg z]
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply] at hn
    have := Real.sq_sqrt hi
    rw [← hre] at this
    exact ⟨by nlinarith [norm_nonneg z], hre ▸ Real.sqrt_nonneg _⟩
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion_plane
    continuousOn_planeMap injOn_closedBall_planeMap (image_ball_planeMap ▸ ho)
    (by rw [image_closedBall_planeMap, image_ball_planeMap]; exact hint) hL hdet
    (A := meridianLine) (B := leftSides)
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := hright (mem_closedBall_zero_iff.1 hz) h
      exact mem_image_of_mem _ ((mem_halfArc h1).1 h2))
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := hside (mem_closedBall_zero_iff.1 hz) h
      exact mem_image_of_mem _ ((mem_halfArc h1).2 h2))
  rw [image_closedBall_planeMap] at hR
  obtain ⟨pm, pl, pp⟩ := planeMap_vertices
  have hpt : ∀ {a b : ℝ} {u : ℂ}, u ∈ planeMap '' arc a b →
      ∃ t ∈ Icc a b, u = planeMap (circlePoint t) := by
    rintro a b _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  refine ⟨Φ, Ψ, hR, v0.trans pm, v1.trans pp, v2.trans pl, fun z hz hre => ?_,
    fun z hz hre him => ?_, fun z hz hre him => ?_⟩
  · obtain ⟨t, ht, e⟩ := hpt (s0 z hz hre)
    rw [e]
    refine (proj_planeMap_right (norm_circlePoint t) ?_).2
    rw [circlePoint, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ht
  · obtain ⟨t, ht, e⟩ := hpt (s1 z hz hre him)
    rw [e]
    refine (proj_planeMap_upper (norm_circlePoint t) ?_ ?_).2 <;> rw [circlePoint]
    · rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])
    · rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2
  · obtain ⟨t, ht, e⟩ := hpt (s2 z hz hre him)
    rw [e]
    refine (proj_planeMap_lower (norm_circlePoint t) ?_ ?_).2 <;> rw [circlePoint]
    · rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2])
    · rw [Complex.exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])

end FloerTheory.FingerTriangle

end
