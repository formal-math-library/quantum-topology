/-
The windows of rectilinear spine data.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Crossings
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The circles at their common points

The vertex coordinate is real along the circle `k` and imaginary along the circle `k + 1`; hence
the quadratic term at the vertex does not contribute to the derivative across these circles, and
on the windows the normals of rectilinear data point along the line of the other circle
(`Knot.SpineModel.IsRectilinear.normal_fst_window`).  Times at which the circles are near a
common point are near the multiples of `π` (`Knot.SpineModel.exists_window_radius`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {k : ℕ}

theorem im_sqrtC_ofReal {x : ℝ} (hx : 0 < x) : (sqrtC x).im = 0 := by
  rw [sqrtC, ← ofReal_log hx.le, show ((Real.log x : ℝ) : ℂ) / 2 = ((Real.log x / 2 : ℝ) : ℂ) by
    push_cast; ring, exp_ofReal_im]

/-- The sheet of a circle is a real multiple of `I ^ k`. -/
theorem exists_sheet_eq (hr : IsRoots g a) (hk : k < 2 * g) (θ : ℝ) :
    ∃ P : ℝ, sheet g a k (loopX a k θ) = I ^ k * P := by
  have hdom := ofReal_mem_loopDomain hr hk θ
  have him : (∏ j ∈ others g k, sqrtC (if j < k then loopX a k θ - a j else
      (a j : ℂ) - loopX a k θ)).im = 0 := by
    refine Finset.prod_induction _ (fun z : ℂ => z.im = 0)
      (fun z w hz hw => by simp [mul_im, hz, hw]) (by simp) fun j hj => ?_
    have hpos := re_pos_of_mem_domain hdom hj
    have e : (if j < k then loopX a k θ - a j else (a j : ℂ) - loopX a k θ) =
        (((if j < k then loopX a k θ - a j else (a j : ℂ) - loopX a k θ).re : ℝ) : ℂ) := by
      refine Complex.ext rfl ?_
      rw [ofReal_im, loopX_ofReal]
      split_ifs <;> simp
    rw [e]
    exact im_sqrtC_ofReal hpos
  exact ⟨_, congrArg (I ^ k * ·) (Complex.ext (ofReal_re _).symm (by rw [him, ofReal_im]))⟩

/-- Along the circle `k` the coordinate of its vertex with the next one is real. -/
theorem im_vertexCoord_loop (hr : IsRoots g a) (hk : k < 2 * g) (θ : ℝ) :
    (vertexCoord k (loop g a k θ)).im = 0 := by
  obtain ⟨P, hP⟩ := exists_sheet_eq hr hk θ
  have e : vertexCoord k (loop g a k θ) = ((rad a k * Real.sin θ * P : ℝ) : ℂ) := by
    simp only [vertexCoord, loop, hP, ← ofReal_sin]
    rw [show (rad a k : ℂ) * (Real.sin θ : ℝ) * (I ^ k * P) * (-I) ^ k =
      (rad a k : ℂ) * (Real.sin θ : ℝ) * P * (I * -I) ^ k by rw [mul_pow]; ring,
      mul_neg, I_mul_I, neg_neg, one_pow]
    push_cast
    ring
  rw [e, ofReal_im]

/-- Along the circle `k + 1` it is imaginary. -/
theorem re_vertexCoord_loop_succ (hr : IsRoots g a) (hk : k + 1 < 2 * g) (θ : ℝ) :
    (vertexCoord k (loop g a (k + 1) θ)).re = 0 := by
  obtain ⟨P, hP⟩ := exists_sheet_eq hr hk θ
  have e : vertexCoord k (loop g a (k + 1) θ) =
      ((rad a (k + 1) * Real.sin θ * P : ℝ) : ℂ) * I := by
    simp only [vertexCoord, loop, hP, ← ofReal_sin, pow_succ]
    rw [show (rad a (k + 1) : ℂ) * (Real.sin θ : ℝ) * (I ^ k * I * P) * (-I) ^ k =
      (rad a (k + 1) : ℂ) * (Real.sin θ : ℝ) * P * I * (I * -I) ^ k by rw [mul_pow]; ring,
      mul_neg, I_mul_I, neg_neg, one_pow]
    push_cast
    ring
  rw [e, mul_re, ofReal_im, I_re]
  simp

theorem vertexCoord_eq_zero (hr : IsRoots g a) (hk : k < 2 * g) {j : ℕ} {θ : ℝ}
    (h : vertexCoord j (loop g a k θ) = 0) : Real.sin θ = 0 := by
  simp only [vertexCoord, loop, mul_eq_zero, ofReal_rad_ne_zero hr hk, sheet_ne_zero, or_false,
    false_or, pow_eq_zero_iff', neg_eq_zero, I_ne_zero, false_and, ← ofReal_sin,
    ofReal_eq_zero] at h
  exact h

theorem loop_pi_and_zero (g : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    loop g a k π = (((a (k + 1) : ℝ) : ℂ), 0) ∧
      loop g a (k + 1) (0 : ℝ) = (((a (k + 1) : ℝ) : ℂ), 0) := by
  constructor
  · refine Prod.ext ?_ (by simp [loop])
    show loopX a k π = _
    rw [loopX_ofReal, Real.cos_pi]
    congr 1
    simp only [mid, rad]
    ring
  · refine Prod.ext ?_ (by simp [loop])
    show loopX a (k + 1) ((0 : ℝ) : ℂ) = _
    rw [loopX_ofReal, Real.cos_zero]
    congr 1
    simp only [mid, rad]
    ring

theorem loop_eq_of_sin_eq_zero (g : ℕ) (a : ℕ → ℝ) (k : ℕ) {θ : ℝ}
    (h : Real.sin θ = 0) : loop g a k θ = (((a k : ℝ) : ℂ), 0) ∨
      loop g a k θ = (((a (k + 1) : ℝ) : ℂ), 0) := by
  have h2 : (loop g a k θ).2 = 0 := by simp [loop, ← ofReal_sin, h]
  rcases Real.sin_eq_zero_iff_cos_eq.1 h with hc | hc
  · refine Or.inl (Prod.ext ?_ h2)
    show loopX a k θ = _
    rw [loopX_ofReal, hc]
    congr 1
    simp only [mid, rad]
    ring
  · refine Or.inr (Prod.ext ?_ h2)
    show loopX a k θ = _
    rw [loopX_ofReal, hc]
    congr 1
    simp only [mid, rad]
    ring

theorem differentiableAt_vertexCoord_loop (hr : IsRoots g a) {l : ℕ} (hl : l < 2 * g) (θ : ℝ) :
    DifferentiableAt ℂ (fun ζ => vertexCoord k (loop g a l ζ)) θ :=
  (((contDiffAt_loop (ofReal_mem_loopDomain hr hl θ)).differentiableAt (by simp)).snd).mul_const _

/-- A real linear functional killing a holomorphic function on the real axis kills its
derivative. -/
theorem apply_deriv_eq_zero {Q : ℂ → ℂ} {θ : ℝ} (hQ : DifferentiableAt ℂ Q θ) (L : ℂ →L[ℝ] ℝ)
    (h : ∀ s : ℝ, L (Q s) = 0) : L (deriv Q θ) = 0 :=
  (L.hasFDerivAt.comp_hasDerivAt θ hQ.hasDerivAt.comp_ofReal).unique
    ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall h))

theorem hasFDerivAt_restrict {Q : ℂ → ℂ} {θ : ℝ} (hQ : DifferentiableAt ℂ Q θ) (L : ℂ →L[ℝ] ℝ) :
    ∃ M : ℂ →L[ℝ] ℝ, HasFDerivAt (fun ζ => L (Q ζ)) M θ ∧
      M I = L (I * deriv Q θ) := by
  exact ⟨_, L.hasFDerivAt.comp (θ : ℂ) (hQ.hasDerivAt.hasFDerivAt.restrictScalars ℝ), by simp⟩

/-- The derivatives of the terms of the vertex map across the circles. -/
theorem hasFDerivAt_vertex_terms (hr : IsRoots g a) (hk : k + 1 < 2 * g) {l : ℕ}
    (hl : l = k ∨ l = k + 1) (θ : ℝ) :
    ∃ Mr Mi Mq : ℂ →L[ℝ] ℝ,
      HasFDerivAt (fun ζ => (vertexCoord k (loop g a l ζ)).re) Mr θ ∧
      HasFDerivAt (fun ζ => (vertexCoord k (loop g a l ζ)).im) Mi θ ∧
      HasFDerivAt (fun ζ => (vertexCoord k (loop g a l ζ)).re ^ 2 -
        (vertexCoord k (loop g a l ζ)).im ^ 2) Mq θ ∧
      Mq I = 0 ∧ (l = k → Mr I = 0) ∧ (l = k + 1 → Mi I = 0) := by
  have hl' : l < 2 * g := by omega
  have hQ := differentiableAt_vertexCoord_loop (k := k) hr hl' θ
  obtain ⟨Mr, hMr, er⟩ := hasFDerivAt_restrict hQ reCLM
  obtain ⟨Mi, hMi, ei⟩ := hasFDerivAt_restrict hQ imCLM
  obtain ⟨Mq, hMq, eq'⟩ := hasFDerivAt_restrict (hQ.pow 2) reCLM
  have hsq : ∀ s : ℝ, ((vertexCoord k (loop g a l s)) ^ 2).im = 0 := fun s => by
    rcases hl with rfl | rfl
    · have e := im_vertexCoord_loop hr hl' s
      simp [sq, mul_im, e]
    · have e := re_vertexCoord_loop_succ hr hk s
      simp [sq, mul_im, e]
  refine ⟨Mr, Mi, Mq, hMr, hMi, ?_, ?_, ?_, ?_⟩
  · refine hMq.congr_of_eventuallyEq (Eventually.of_forall fun ζ => ?_)
    simp [sq, mul_re]
  · rw [eq']
    have h0 := apply_deriv_eq_zero (hQ.pow 2) imCLM hsq
    simp only [imCLM_apply] at h0
    simp [mul_re, h0]
  · rintro rfl
    have h0 := apply_deriv_eq_zero hQ imCLM fun s => im_vertexCoord_loop hr (by omega) s
    simp only [imCLM_apply] at h0
    rw [er]
    simp [mul_re, h0]
  · rintro rfl
    have h0 := apply_deriv_eq_zero hQ reCLM fun s => re_vertexCoord_loop_succ hr hk s
    simp only [reCLM_apply] at h0
    rw [ei]
    simp [mul_im, h0]

/-- Near a common root the parameter is near a multiple of `π`. -/
theorem exists_window_radius (hr : IsRoots g a) {ν : ℝ} (hν : 0 < ν) :
    ∃ ε > 0, ∀ k < 2 * g, ∀ θ : ℝ,
      (|(loopX a k θ).re - a (k + 1)| ≤ ε → ∃ n : ℤ, |θ - (π + n * (2 * π))| < ν) ∧
      (|(loopX a k θ).re - a k| ≤ ε → ∃ n : ℤ, |θ - n * (2 * π)| < ν) := by
  obtain ⟨c₀, hc₀, hc⟩ : ∃ c₀ > 0, ∀ x : ℝ, 1 - c₀ ≤ Real.cos x →
      ∃ n : ℤ, |x - n * (2 * π)| < ν := by
    have hm : (0 : ℝ) < min ν π := lt_min hν Real.pi_pos
    refine ⟨(1 - Real.cos (min ν π)) / 2, ?_, fun x hx => ?_⟩
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_right ν π) hm
      rw [Real.cos_zero] at this
      linarith
    · refine ⟨round (x / (2 * π)), ?_⟩
      have e : x - (round (x / (2 * π)) : ℤ) * (2 * π) =
          2 * π * (x / (2 * π) - round (x / (2 * π))) := by
        field_simp
      have hy : |x - (round (x / (2 * π)) : ℤ) * (2 * π)| ≤ π := by
        rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [abs_sub_round (x / (2 * π)), Real.pi_pos]
      have hcy : Real.cos |x - (round (x / (2 * π)) : ℤ) * (2 * π)| = Real.cos x := by
        rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi]
      by_contra hge
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hm.le hy
        ((min_le_left ν π).trans (not_lt.1 hge))
      have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_right ν π) hm
      rw [Real.cos_zero] at h2
      linarith
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (2 * g), ε < rad a k * c₀ :=
    (Finset.eventually_all _).2 fun k hk => nhdsWithin_le_nhds
      (Iio_mem_nhds (mul_pos (rad_pos hr (Finset.mem_range.1 hk)) hc₀))
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε0, fun k hk θ => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    rw [loopX_ofReal, ofReal_re, abs_le] at h <;>
    have hrad := rad_pos hr hk <;>
    have he := hε k (Finset.mem_range.2 hk)
  · obtain ⟨n, hn⟩ := hc (θ - π) (by
      rw [Real.cos_sub_pi]
      have e : mid a k - rad a k * Real.cos θ - a (k + 1) = rad a k * (-Real.cos θ - 1) := by
        simp only [mid, rad]; ring
      rw [e] at h
      nlinarith [h.1])
    exact ⟨n, by rwa [← sub_sub]⟩
  · obtain ⟨n, hn⟩ := hc θ (by
      have e : mid a k - rad a k * Real.cos θ - a k = rad a k * (1 - Real.cos θ) := by
        simp only [mid, rad]; ring
      rw [e] at h
      nlinarith [h.2])
    exact ⟨n, hn⟩

/-- The vertex map of axes along the coordinate lines, in coordinates. -/
theorem vertexMap_apply {p A B D : EuclideanSpace ℝ (Fin 3)} (hA : A 1 = 0 ∧ A 2 = 0)
    (hB : B 0 = 0 ∧ B 2 = 0) (hD : D 0 = 0 ∧ D 1 = 0) (k : ℕ) (q : ℂ × ℂ) :
    vertexMap p A B D k q 0 = p 0 + (vertexCoord k q).re * A 0 ∧
    vertexMap p A B D k q 1 = p 1 + (vertexCoord k q).im * B 1 ∧
    vertexMap p A B D k q 2 =
      p 2 + ((vertexCoord k q).re ^ 2 - (vertexCoord k q).im ^ 2) * D 2 := by
  simp [vertexMap, hA.1, hA.2, hB.1, hB.2, hD.1, hD.2]

/-- The derivative of the vertex map across a circle, in coordinates. -/
theorem fderiv_vertexMap_I (d : SpineData) (hr : IsRoots g a) (hk : k + 1 < 2 * g)
    {l : ℕ} (hl : l = k ∨ l = k + 1) (θ : ℝ) :
    ∃ x y : ℝ, (l = k → x = 0) ∧ (l = k + 1 → y = 0) ∧
      fderiv ℝ (vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k ∘ loop g a l) θ I =
        x • d.A k + y • d.B k := by
  obtain ⟨Mr, Mi, Mq, h1, h2, h3, hq, hx, hy⟩ := hasFDerivAt_vertex_terms hr hk hl θ
  refine ⟨Mr I, Mi I, hx, hy, ?_⟩
  have e : HasFDerivAt (vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k ∘ loop g a l)
      (Mr.smulRight (d.A k) + Mi.smulRight (d.B k) + Mq.smulRight (d.D k)) (θ : ℂ) :=
    (((h1.smul_const (d.A k)).const_add (d.p k)).add (h2.smul_const (d.B k))).add
      (h3.smul_const (d.D k))
  rw [e.fderiv]
  simp [hq]

namespace IsRectilinear

variable {d : SpineData} {r : ℕ → Rail}

/-- On a window the normal of the circle `k` is vertical in the plane. -/
theorem normal_fst_window (h : IsRectilinear g a δ d r) (hr : IsRoots g a)
    (hk : k + 1 < 2 * g) {θ : ℝ} (hθ : |(loopX a k θ).re - a (k + 1)| ≤ δ) :
    d.ν k θ 0 = 0 ∧ d.ν k θ 2 = 0 := by
  obtain ⟨x, y, hx, -, e⟩ := fderiv_vertexMap_I d hr hk (Or.inl rfl) θ
  have e' := congrArg (fun M : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => M I)
    (h.data.compat_fst k hk θ hθ).2
  simp only [tangentMap_apply, I_re, I_im, zero_smul, one_smul, zero_add] at e'
  rw [← e', e, hx rfl]
  simp [(h.axis_B k hk).1, (h.axis_B k hk).2]

/-- On a window the normal of the circle `k + 1` is horizontal in the plane. -/
theorem normal_snd_window (h : IsRectilinear g a δ d r) (hr : IsRoots g a)
    (hk : k + 1 < 2 * g) {θ : ℝ} (hθ : |(loopX a (k + 1) θ).re - a (k + 1)| ≤ δ) :
    d.ν (k + 1) θ 1 = 0 ∧ d.ν (k + 1) θ 2 = 0 := by
  obtain ⟨x, y, -, hy, e⟩ := fderiv_vertexMap_I d hr hk (Or.inr rfl) θ
  have e' := congrArg (fun M : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => M I)
    (h.data.compat_snd k hk θ hθ).2
  simp only [tangentMap_apply, I_re, I_im, zero_smul, one_smul, zero_add] at e'
  rw [← e', e, hy rfl]
  simp [(h.axis_A k hk).1, (h.axis_A k hk).2]

/-- At a common point both circles are in the interiors of their intervals. -/
theorem marks (h : IsRectilinear g a δ d r) (hδ : IsWindow g a δ)
    (hk : k + 1 < 2 * g) (n : ℤ) :
    (r k).InHor (π + n * (2 * π)) ∧
      ∃ q, n * (2 * π) ∈ Ioo ((r (k + 1)).τ (2 * q)) ((r (k + 1)).τ (2 * q + 1)) := by
  obtain ⟨e1, e2⟩ := loop_pi_and_zero g a k
  refine ⟨h.window_fst k hk _ ?_, h.window_snd k hk _ ?_⟩
  · have e : loopX a k ((π + n * (2 * π) : ℝ) : ℂ) = (a (k + 1) : ℝ) := by
      have e0 := congrArg Prod.fst (loop_add_int g a k π n)
      rw [e1] at e0
      exact e0
    rw [e, ofReal_re, sub_self, abs_zero]
    exact hδ.1.le
  · have e : loopX a (k + 1) ((n * (2 * π) : ℝ) : ℂ) = (a (k + 1) : ℝ) := by
      have e0 := congrArg Prod.fst (loop_add_int g a (k + 1) 0 n)
      rw [e2, zero_add] at e0
      exact e0
    rw [e, ofReal_re, sub_self, abs_zero]
    exact hδ.1.le

/-- The times of crossings are not times of common points. -/
theorem crossing_ne_mark (h : IsRectilinear g a δ d r) (hδ : IsWindow g a δ)
    {k j : ℕ} {θ φ : ℝ} (hc : IsCrossing g a d r k θ j φ) :
    (∀ n : ℤ, (k + 1 < 2 * g → θ ≠ π + n * (2 * π)) ∧ (0 < k → θ ≠ n * (2 * π))) ∧
      ∀ n : ℤ, (j + 1 < 2 * g → φ ≠ π + n * (2 * π)) ∧ (0 < j → φ ≠ n * (2 * π)) := by
  have hshared : ∀ i, i + 1 < 2 * g → ∀ n n' : ℤ,
      loop g a i ((π + n * (2 * π) : ℝ) : ℂ) = loop g a (i + 1) ((n' * (2 * π) : ℝ) : ℂ) ∧
      d.c i (π + n * (2 * π)) = d.c (i + 1) (n' * (2 * π)) := fun i hi n n' => by
    obtain ⟨e1, e2⟩ := loop_pi_and_zero g a i
    have e3 : loop g a i ((π + n * (2 * π) : ℝ) : ℂ) =
        loop g a (i + 1) ((n' * (2 * π) : ℝ) : ℂ) := by
      rw [loop_add_int, e1, ← e2, show (n' : ℝ) * (2 * π) = 0 + n' * (2 * π) by ring,
        loop_add_int]
    refine ⟨e3, ?_⟩
    have hx1 : |(loopX a i ((π + n * (2 * π) : ℝ) : ℂ)).re - a (i + 1)| ≤ δ := by
      have e0 := congrArg Prod.fst (loop_add_int g a i π n)
      rw [e1] at e0
      rw [show loopX a i _ = _ from e0, ofReal_re, sub_self, abs_zero]
      exact hδ.1.le
    have hx2 : |(loopX a (i + 1) ((n' * (2 * π) : ℝ) : ℂ)).re - a (i + 1)| ≤ δ := by
      rw [← show loopX a i ((π + n * (2 * π) : ℝ) : ℂ) = loopX a (i + 1) _ from
        congrArg Prod.fst e3]
      exact hx1
    rw [← (h.data.compat_fst i hi _ hx1).1, ← (h.data.compat_snd i hi _ hx2).1, e3]
  refine ⟨fun n => ⟨fun hk e => ?_, fun hk e => ?_⟩, fun n => ⟨fun hj e => ?_, fun hj e => ?_⟩⟩
  · obtain ⟨hl, hcc⟩ := hshared k hk n 0
    obtain ⟨q, hq⟩ := (h.marks hδ hk 0).2
    have hc' : IsCrossing g a d r k θ (k + 1) ((0 : ℤ) * (2 * π)) → False := fun h' =>
      h'.ne (e ▸ hl)
    by_cases hj' : k + 1 = j ∧ ∃ m : ℤ, φ = ((0 : ℤ) * (2 * π) : ℝ) + m * (2 * π)
    · obtain ⟨rfl, m, hm⟩ := hj'
      refine hc.ne ?_
      rw [hm, loop_add_int, e, hl]
    · obtain ⟨rfl, hn⟩ := h.same_vertI hk hc.lt_snd (Ioo_subset_Icc_self hq) hc.vert.choose_spec
        (by rw [← hcc, ← e]; exact hc.eq_fst)
      obtain ⟨m, hm⟩ := hn (by rw [← hcc, ← e]; exact hc.eq_snd)
      exact hj' ⟨rfl, -m, by push_cast at hm ⊢; linarith⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨q, hq⟩ := (h.marks hδ hc.lt_fst n).2
    exact (h.rail (i + 1) hc.lt_fst).not_inVert_of_inHor hc.hor
      ⟨q, e ▸ Ioo_subset_Icc_self hq⟩
  · exact (h.rail j hc.lt_snd).not_inVert_of_inHor (e ▸ (h.marks hδ hj n).1) hc.vert
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨hl, hcc⟩ := hshared i hc.lt_snd 0 n
    obtain ⟨q, hq⟩ := (h.marks hδ hc.lt_snd 0).1
    obtain ⟨q', hq'⟩ := hc.hor
    have hi := hc.lt_snd
    obtain ⟨rfl, hn⟩ := h.same_horI hc.lt_fst (by omega) (Ioo_subset_Icc_self hq')
      (Ioo_subset_Icc_self hq) (by rw [hcc, ← e]; exact hc.eq_snd)
    obtain ⟨m, hm⟩ := hn (by rw [hcc, ← e]; exact hc.eq_fst)
    refine hc.ne ?_
    rw [hm, loop_add_int, hl, e]

end IsRectilinear

end Knot.SpineModel

end
