/-
The order of the arcs of a graph on a sphere around its points.
-/
import Canon.Lemmas.Checks.PlaneGraph.Turn
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Graphs on a sphere

A graph on a sphere about the origin of space whose edges are arcs of great circles is given by the
rays through its points.  The arcs at a point are met in an order when one turns about its ray.  For
this order flows have face potentials, so that it satisfies Euler's formula.  To show this we map
the rays off a line to the plane.

## Main results

* `GlFoam.exists_turn_of_directions`: the order of the arcs around the points.
* `GlFoam.rightHandOrder_or_swap`: three half planes about an axis are met in one of two orders.
-/

open Set Filter Topology Jordan CombinatorialMapB

namespace GlFoam

noncomputable section

/-- The direction in which an arc leaves its first point. -/
private theorem tendsto_direction {f : ℝ → ℂ} {f' : ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hinj : InjOn f (Icc 0 1)) (hf' : HasDerivAt f f' 0) (h0 : f' ≠ 0) :
    Tendsto (fun q => (q - f 0) / ‖q - f 0‖) (𝓝[f '' Icc 0 1 \ {f 0}] (f 0)) (𝓝 (f' / ‖f'‖)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set g := Function.invFunOn f (Icc 0 1) with hg
  have hgf : ∀ q ∈ f '' Icc 0 1, g q ∈ Icc (0 : ℝ) 1 ∧ f (g q) = q := fun q hq =>
    ⟨Function.invFunOn_mem hq, Function.invFunOn_eq hq⟩
  have hg0 : g (f 0) = 0 := hinj.leftInvOn_invFunOn h01
  have h1 : Tendsto g (𝓝[f '' Icc 0 1 \ {f 0}] (f 0)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := continuousOn_invFunOn isCompact_Icc hf hinj (f 0) (mem_image_of_mem f h01)
      have h3 : Tendsto g (𝓝[f '' Icc 0 1] (f 0)) (𝓝 (g (f 0))) := h2
      rw [hg0] at h3
      exact h3.mono_left (nhdsWithin_mono _ sdiff_subset)
    · filter_upwards [self_mem_nhdsWithin] with q hq h2
      exact hq.2 (by rw [mem_singleton_iff, ← (hgf q hq.1).2, h2])
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hf').comp h1
  have h3 : Tendsto (fun q => slope f 0 (g q) / ‖slope f 0 (g q)‖)
      (𝓝[f '' Icc 0 1 \ {f 0}] (f 0)) (𝓝 (f' / ‖f'‖)) := by
    refine h2.div ((Complex.continuous_ofReal.tendsto _).comp h2.norm) ?_
    exact_mod_cast norm_ne_zero_iff.2 h0
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  obtain ⟨h4, h5⟩ := hgf q hq.1
  have h6 : 0 < g q := h4.1.lt_of_ne fun h6 => hq.2 (by rw [mem_singleton_iff, ← h5, ← h6])
  have h7 : slope f 0 (g q) = ((g q)⁻¹ : ℝ) * (q - f 0) := by
    rw [slope_def_module, h5, sub_zero, Complex.real_smul]
  have h8 : ((g q)⁻¹ : ℝ) ≠ 0 := inv_ne_zero h6.ne'
  rw [h7, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h6),
    Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 h8)]

/-- The distance from the vertical line. -/
private def axisDist (x : (ℝ × ℝ) × ℝ) : ℝ := √(x.1.1 ^ 2 + x.1.2 ^ 2)

/-- The horizontal part of a vector. -/
private def horizontal (x : (ℝ × ℝ) × ℝ) : ℂ := x.1.1 + x.1.2 * Complex.I

/-- A map to the plane that is constant on rays and takes different rays off the vertical line to
different points. -/
private def rayMap (x : (ℝ × ℝ) × ℝ) : ℂ :=
  (Real.exp (-(x.2 / axisDist x)) / axisDist x : ℝ) * horizontal x

private theorem norm_horizontal (x : (ℝ × ℝ) × ℝ) : ‖horizontal x‖ = axisDist x := by
  rw [horizontal, Complex.norm_add_mul_I, axisDist]

private theorem axisDist_pos {x : (ℝ × ℝ) × ℝ} (hx : horizontal x ≠ 0) : 0 < axisDist x := by
  rw [← norm_horizontal]
  exact norm_pos_iff.2 hx

/-- Points off the vertical line with the same image lie on one ray. -/
private theorem exists_smul_eq_of_rayMap_eq {x y : (ℝ × ℝ) × ℝ} (hx : horizontal x ≠ 0)
    (hy : horizontal y ≠ 0) (h : rayMap x = rayMap y) : ∃ c : ℝ, 0 < c ∧ y = c • x := by
  have h1 := axisDist_pos hx
  have h2 := axisDist_pos hy
  have h3 : ∀ z, horizontal z ≠ 0 → ‖rayMap z‖ = Real.exp (-(z.2 / axisDist z)) := fun z hz => by
    have h4 := axisDist_pos hz
    rw [rayMap, norm_mul, norm_horizontal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (Real.exp_pos _) h4), div_mul_cancel₀ _ h4.ne']
  have h4 : Real.exp (-(x.2 / axisDist x)) = Real.exp (-(y.2 / axisDist y)) := by
    rw [← h3 x hx, ← h3 y hy, h]
  have h5 : x.2 / axisDist x = y.2 / axisDist y := neg_injective (Real.exp_injective h4)
  have h6 : horizontal y = (axisDist y / axisDist x : ℝ) * horizontal x := by
    have h7 := h
    rw [rayMap, rayMap, ← h4] at h7
    have h8 : (Real.exp (-(x.2 / axisDist x)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h9 : (axisDist x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
    have h10 : (axisDist y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
    push_cast at h7 ⊢
    field_simp at h7 ⊢
    linear_combination -h7
  refine ⟨axisDist y / axisDist x, div_pos h2 h1, Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · simpa [horizontal] using congrArg Complex.re h6
  · simpa [horizontal] using congrArg Complex.im h6
  · rw [div_eq_div_iff h1.ne' h2.ne'] at h5
    rw [Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

private theorem continuousAt_rayMap {x : (ℝ × ℝ) × ℝ} (hx : horizontal x ≠ 0) :
    ContinuousAt rayMap x := by
  have h1 := (axisDist_pos hx).ne'
  have h2 : Continuous axisDist := by unfold axisDist; fun_prop
  have h3 : Continuous horizontal := by unfold horizontal; fun_prop
  have h4 : ContinuousAt (fun x => Real.exp (-(x.2 / axisDist x)) / axisDist x) x := by
    fun_prop (disch := exact h1)
  exact (Complex.continuous_ofReal.continuousAt.comp h4).mul h3.continuousAt

/-- The derivative of the map along a line. -/
private def rayDeriv (x b : (ℝ × ℝ) × ℝ) : ℂ :=
  (Real.exp (-(x.2 / axisDist x)) / axisDist x : ℝ) *
    ((-(b.2 / axisDist x) + (x.2 / axisDist x - 1) *
      ((x.1.1 * b.1.1 + x.1.2 * b.1.2) / axisDist x ^ 2) : ℝ) * horizontal x + horizontal b)

private theorem hasDerivAt_rayMap {x : (ℝ × ℝ) × ℝ} (hx : horizontal x ≠ 0) (b : (ℝ × ℝ) × ℝ) :
    HasDerivAt (fun t : ℝ => rayMap (x + t • b)) (rayDeriv x b) 0 := by
  have h1 := (axisDist_pos hx).ne'
  have e1 : HasDerivAt (fun t : ℝ => (x + t • b).1.1) b.1.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b.1.1).const_add x.1.1
  have e2 : HasDerivAt (fun t : ℝ => (x + t • b).1.2) b.1.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b.1.2).const_add x.1.2
  have e3 : HasDerivAt (fun t : ℝ => (x + t • b).2) b.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b.2).const_add x.2
  have hr : axisDist x ^ 2 = x.1.1 ^ 2 + x.1.2 ^ 2 := Real.sq_sqrt (by positivity)
  have e4 : HasDerivAt (fun t : ℝ => axisDist (x + t • b))
      ((x.1.1 * b.1.1 + x.1.2 * b.1.2) / axisDist x) 0 := by
    have h2 := ((e1.pow 2).add (e2.pow 2)).sqrt (by simpa [← hr] using h1)
    refine h2.congr_deriv ?_
    simp only [zero_smul, add_zero, Pi.add_apply, Pi.pow_apply]
    change _ / (2 * axisDist x) = _
    field_simp
    simp
    ring
  have h0 : axisDist (x + (0 : ℝ) • b) ≠ 0 := by simpa using h1
  have e5 := ((e3.div e4 h0).neg.exp.div e4 h0).ofReal_comp
  have e6 : HasDerivAt (fun t : ℝ => horizontal (x + t • b)) (horizontal b) 0 := by
    unfold horizontal
    exact e1.ofReal_comp.add (e2.ofReal_comp.mul_const _)
  refine (e5.mul e6).congr_deriv ?_
  simp only [zero_smul, add_zero, rayDeriv, Pi.neg_apply, Pi.div_apply]
  have h9 : (axisDist x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
  push_cast
  field_simp
  ring

private theorem rayDeriv_add (x b c : (ℝ × ℝ) × ℝ) :
    rayDeriv x (b + c) = rayDeriv x b + rayDeriv x c := by
  simp only [rayDeriv, horizontal, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem rayDeriv_smul (r : ℝ) (x b : (ℝ × ℝ) × ℝ) :
    rayDeriv x (r • b) = r * rayDeriv x b := by
  simp only [rayDeriv, horizontal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

/-- The map is injective in all directions but that of the ray. -/
private theorem exists_eq_smul_of_rayDeriv_eq_zero {x b : (ℝ × ℝ) × ℝ} (hx : horizontal x ≠ 0)
    (h : rayDeriv x b = 0) : ∃ μ : ℝ, b = μ • x := by
  have h1 := axisDist_pos hx
  have hr : axisDist x ^ 2 = x.1.1 ^ 2 + x.1.2 ^ 2 := Real.sq_sqrt (by positivity)
  set k := -(b.2 / axisDist x) + (x.2 / axisDist x - 1) *
    ((x.1.1 * b.1.1 + x.1.2 * b.1.2) / axisDist x ^ 2) with hk
  have h2 : (k : ℂ) * horizontal x + horizontal b = 0 :=
    (mul_eq_zero.1 h).resolve_left
      (Complex.ofReal_ne_zero.2 (div_pos (Real.exp_pos _) h1).ne')
  have h3 : b.1.1 = -k * x.1.1 := by
    have := congrArg Complex.re h2
    simp [horizontal] at this
    linarith
  have h4 : b.1.2 = -k * x.1.2 := by
    have := congrArg Complex.im h2
    simp [horizontal] at this
    linarith
  refine ⟨-k, Prod.ext (Prod.ext h3 h4) ?_⟩
  have h5 : (x.1.1 * b.1.1 + x.1.2 * b.1.2) / axisDist x ^ 2 = -k := by
    rw [div_eq_iff (pow_ne_zero 2 h1.ne'), hr, h3, h4]
    ring
  rw [h5] at hk
  rw [Prod.smul_snd, smul_eq_mul]
  field_simp at hk
  linarith

/-- The map preserves the orientation. -/
private theorem im_conj_rayDeriv_mul {x : (ℝ × ℝ) × ℝ} (hx : horizontal x ≠ 0) (b c : (ℝ × ℝ) × ℝ) :
    (starRingEnd ℂ (rayDeriv x b) * rayDeriv x c).im =
      (Real.exp (-(x.2 / axisDist x)) / axisDist x) ^ 2 / axisDist x * det3 x b c := by
  have h1 := (axisDist_pos hx).ne'
  have hr : axisDist x ^ 2 = x.1.1 ^ 2 + x.1.2 ^ 2 := Real.sq_sqrt (by positivity)
  have key (r k l : ℝ) : (starRingEnd ℂ ((r : ℂ) * ((k : ℂ) * horizontal x + horizontal b)) *
      ((r : ℂ) * ((l : ℂ) * horizontal x + horizontal c))).im =
        r ^ 2 * (k * (x.1.1 * c.1.2 - x.1.2 * c.1.1) - l * (x.1.1 * b.1.2 - x.1.2 * b.1.1) +
          (b.1.1 * c.1.2 - b.1.2 * c.1.1)) := by
    simp [horizontal]
    ring
  rw [rayDeriv, rayDeriv, key, div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  have h2 : (x.1.1 * b.1.1 + x.1.2 * b.1.2) * (x.1.1 * c.1.2 - x.1.2 * c.1.1) -
      (x.1.1 * c.1.1 + x.1.2 * c.1.2) * (x.1.1 * b.1.2 - x.1.2 * b.1.1) =
        axisDist x ^ 2 * (b.1.1 * c.1.2 - b.1.2 * c.1.1) := by
    rw [hr]
    ring
  rw [det3]
  field_simp
  linear_combination (x.2 - axisDist x) * h2

/-- Vectors whose directions have the same argument lie in one half plane about the ray. -/
private theorem exists_eq_add_smul_of_arg_eq {x b c : (ℝ × ℝ) × ℝ} (hx : horizontal x ≠ 0)
    (hb : rayDeriv x b ≠ 0) (hc : rayDeriv x c ≠ 0) (h : (rayDeriv x b).arg = (rayDeriv x c).arg) :
    ∃ l μ : ℝ, 0 < l ∧ c = μ • x + l • b := by
  set l := ‖rayDeriv x c‖ / ‖rayDeriv x b‖ with hl
  have h1 : rayDeriv x (c + (-l) • b) = 0 := by
    rw [rayDeriv_add, rayDeriv_smul, ← (Complex.arg_eq_arg_iff hb hc).1 h, hl]
    push_cast
    ring
  obtain ⟨μ, h2⟩ := exists_eq_smul_of_rayDeriv_eq_zero hx h1
  refine ⟨l, μ, div_pos (norm_pos_iff.2 hc) (norm_pos_iff.2 hb), ?_⟩
  rw [← h2]
  module

/-- The orientation of two complex numbers by their arguments. -/
private theorem im_conj_mul_pos_iff {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    0 < (starRingEnd ℂ z * w).im ↔ 0 < Real.sin (w.arg - z.arg) := by
  have h1 : (starRingEnd ℂ z * w).im = ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) := by
    rw [Real.sin_sub]
    have h2 := Complex.norm_mul_cos_arg z
    have h3 := Complex.norm_mul_sin_arg z
    have h4 := Complex.norm_mul_cos_arg w
    have h5 := Complex.norm_mul_sin_arg w
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, ← h2, ← h3, ← h4, ← h5]
    ring
  rw [h1, mul_pos_iff_of_pos_left (mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw))]

/-- Directions with growing arguments are met in the order of the right-hand rule. -/
private theorem rightHandOrder_of_arg_lt {x b c d : (ℝ × ℝ) × ℝ} (hx : horizontal x ≠ 0)
    (hb : rayDeriv x b ≠ 0) (hc : rayDeriv x c ≠ 0) (hd : rayDeriv x d ≠ 0)
    (h1 : (rayDeriv x b).arg < (rayDeriv x c).arg) (h2 : (rayDeriv x c).arg < (rayDeriv x d).arg) :
    RightHandOrder x b c d := by
  have h3 := axisDist_pos hx
  have key {b c : (ℝ × ℝ) × ℝ} (hb : rayDeriv x b ≠ 0) (hc : rayDeriv x c ≠ 0) :
      0 < det3 x b c ↔ 0 < Real.sin ((rayDeriv x c).arg - (rayDeriv x b).arg) := by
    rw [← im_conj_mul_pos_iff hb hc, im_conj_rayDeriv_mul hx, mul_pos_iff_of_pos_left]
    exact div_pos (pow_pos (div_pos (Real.exp_pos _) h3) 2) h3
  have hb1 := Complex.neg_pi_lt_arg (rayDeriv x b)
  have hd1 := Complex.arg_le_pi (rayDeriv x d)
  unfold RightHandOrder
  rw [key hb hc, key hc hd, key hd hb]
  have hpi := Real.pi_pos
  by_cases h4 : (rayDeriv x c).arg - (rayDeriv x b).arg < Real.pi
  · have h5 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h1) h4
    by_cases h6 : (rayDeriv x d).arg - (rayDeriv x c).arg < Real.pi
    · exact .inl ⟨h5, Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h2) h6⟩
    · refine .inr (.inr ⟨?_, h5⟩)
      rw [← Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · refine .inr (.inl ⟨Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h2) (by linarith), ?_⟩)
    rw [← Real.sin_add_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The determinant of two vectors with the vertical one. -/
private theorem det3_vertical (x y : (ℝ × ℝ) × ℝ) :
    det3 x y ((0, 0), 1) = x.1.1 * y.1.2 - x.1.2 * y.1.1 := by
  simp [det3]

/-- Sums of two vectors that lie in different vertical planes are not vertical. -/
private theorem horizontal_add_smul_ne_zero {x y : (ℝ × ℝ) × ℝ} (h : det3 x y ((0, 0), 1) ≠ 0)
    (t : ℝ) : horizontal (x + t • y) ≠ 0 := by
  rw [det3_vertical] at h
  intro h1
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  simp [horizontal] at h2 h3
  refine h ?_
  linear_combination y.1.2 * h2 - y.1.1 * h3

/-- The order of the arcs around the points if no plane through an arc is vertical. -/
private theorem exists_turn_of_rays {D : Type*} [Fintype D] {α : Equiv.Perm D}
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) {a : D → (ℝ × ℝ) × ℝ}
    (hv : ∀ d, det3 (a d) (a (α d)) ((0, 0), 1) ≠ 0)
    (hmeet : ∀ d d' (s t s' t' : ℝ), 0 < s → 0 ≤ t → 0 < s' → 0 ≤ t' →
      s • a d + t • a (α d) = s' • a d' + t' • a (α d') →
        t = 0 ∧ t' = 0 ∧ a d = a d' ∨ d' = d ∨ d' = α d) :
    ∃ σ : Equiv.Perm D, (∀ d, a (σ d) = a d) ∧ (∀ d d', a d = a d' → σ.SameCycle d d') ∧
      HasFacePotentials σ α ∧ ∀ d, (∀ e, a e = a d ↔ e = d ∨ e = σ d ∨ e = σ (σ d)) → σ d ≠ d →
        σ (σ d) ≠ d →
          RightHandOrder (a d) (a (α d)) (a (α (σ d))) (a (α (σ (σ d)))) := by
  have h0 (d) (t : ℝ) := horizontal_add_smul_ne_zero (hv d) t
  have h00 (d) : horizontal (a d) ≠ 0 := by simpa using h0 d 0
  -- points on one ray
  have hray {d d' : D} {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
      (h : rayMap (a d + t • a (α d)) = rayMap (a d' + t' • a (α d'))) :
      ∃ c : ℝ, 0 < c ∧ a d' + t' • a (α d') = c • (a d + t • a (α d)) ∧
        (t = 0 ∧ t' = 0 ∧ a d = a d' ∨ d' = d ∨ d' = α d) := by
    obtain ⟨c, hc, h1⟩ := exists_smul_eq_of_rayMap_eq (h0 d t) (h0 d' t') h
    refine ⟨c, hc, h1, ?_⟩
    have h2 := hmeet d d' c (c * t) 1 t' hc (mul_nonneg hc.le ht) one_pos ht' (by
      rw [one_smul, h1, smul_add, smul_smul])
    rwa [mul_eq_zero, or_iff_right hc.ne'] at h2
  -- two arc ends of one arc
  have hind {d : D} {r s : ℝ} (h : r • a d + s • a (α d) = 0) : r = 0 ∧ s = 0 := by
    have h1 := hv d
    rw [det3_vertical] at h1
    have h2 := congrArg (fun x => x.1.1) h
    have h3 := congrArg (fun x => x.1.2) h
    simp at h2 h3
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right h1
      linear_combination (a (α d)).1.2 * h2 - (a (α d)).1.1 * h3
    · refine (mul_eq_zero.1 ?_).resolve_right h1
      linear_combination (a d).1.1 * h3 - (a d).1.2 * h2
  have hP {d d' : D} (h : rayMap (a d) = rayMap (a d')) : a d = a d' := by
    obtain ⟨c, hc, h1, h2⟩ := hray (d := d) (d' := d') le_rfl le_rfl (by simpa using h)
    obtain ⟨-, -, h2⟩ | rfl | rfl := h2
    · exact h2
    · rfl
    · have h3 := hind (d := d) (r := -c) (s := 1) (by
        simp [show a (α d) = c • a d by simpa using h1])
      exact absurd h3.2 one_ne_zero
  let f (d : D) (t : ℝ) : ℂ := rayMap (a d + t • a (α d))
  have hf0 (d) : f d 0 = rayMap (a d) := by simp [f]
  have hfc (d) : ContinuousOn (f d) (Icc 0 1) := fun t _ =>
    ((continuousAt_rayMap (h0 d t)).comp (f := fun t : ℝ => a d + t • a (α d))
      (by fun_prop)).continuousWithinAt
  have hcoef {d : D} {c r s : ℝ} (h : a d + r • a (α d) = c • (a d + s • a (α d))) : r = s := by
    obtain ⟨h1, h2⟩ := hind (d := d) (r := 1 - c) (s := r - c * s) (by
      rw [← sub_eq_zero.2 h]
      module)
    obtain rfl : c = 1 := by linarith
    linarith
  have hfi (d) : InjOn (f d) (Icc 0 1) := fun t ht t' ht' h => by
    obtain ⟨c, hc, h1, -⟩ := hray ht.1 ht'.1 h
    exact (hcoef h1).symm
  have hderiv (d) : rayDeriv (a d) (a (α d)) ≠ 0 := fun h => by
    obtain ⟨μ, h1⟩ := exists_eq_smul_of_rayDeriv_eq_zero (h00 d) h
    have h3 := hind (d := d) (r := -μ) (s := 1) (by simp [h1])
    exact one_ne_zero h3.2
  -- two arcs at a point have different directions
  have harg {d d' : D} (h : a d' = a d)
      (h1 : (rayDeriv (a d) (a (α d))).arg = (rayDeriv (a d) (a (α d'))).arg) : d' = d := by
    obtain ⟨l, μ, hl0, h8⟩ :=
      exists_eq_add_smul_of_arg_eq (h00 d) (hderiv d) (h ▸ hderiv d') h1
    have h7 := hmeet d' d (|μ| + 1) 1 (|μ| + 1 + μ) l (by positivity) zero_le_one
      (by linarith [neg_abs_le μ]) hl0.le (by
        rw [h, h8]
        module)
    obtain ⟨h7, -⟩ | h7 | h7 := h7
    · exact absurd h7 one_ne_zero
    · exact h7.symm
    · refine absurd (hv d') (not_not.2 ?_)
      rw [← h7, h, det3_vertical]
      ring
  have hm1 (d) : f (α d) 1 = f d 1 := by
    simp only [f, hα, one_smul, add_comm]
  obtain ⟨σ, h1, h2, h3, h4⟩ := Checks.PlaneGraph.exists_turn hα hα' (P := fun d => rayMap (a d))
    (m := fun d => f d 1) (H := fun d => f d '' Icc 0 1)
    (θ := fun d => (rayDeriv (a d) (a (α d))).arg) (S := univ)
    (fun d => ⟨f d, hfc d, hfi d, rfl, hf0 d, rfl⟩) hm1 (by
      rintro d d' hne _ ⟨t, ht, rfl⟩ ⟨t', ht', h1⟩
      obtain ⟨c, hc, h2, ⟨rfl, rfl, h3⟩ | rfl | rfl⟩ := hray ht.1 ht'.1 h1.symm
      · exact .inl ⟨hf0 d, (hf0 d).trans (congrArg rayMap h3)⟩
      · exact absurd rfl hne
      · refine .inr ⟨rfl, ?_⟩
        rw [hα] at h2
        obtain ⟨h4, h5⟩ := hind (d := d) (r := t' - c) (s := 1 - c * t) (by
          rw [← sub_eq_zero.2 h2]
          module)
        obtain rfl : t' = c := by linarith
        have h6 : t = 1 := by
          refine le_antisymm ht.2 ?_
          nlinarith [mul_le_mul_of_nonneg_right ht'.2 ht.1]
        rw [h6])
    (by
      intro d _
      have h1 := tendsto_direction (hfc d) (hfi d) (hasDerivAt_rayMap (h00 d) _) (hderiv d)
      rw [hf0] at h1
      convert h1 using 2
      have h2 : (‖rayDeriv (a d) (a (α d))‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hderiv d))
      rw [eq_div_iff h2, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I _)
  refine ⟨σ, fun d => hP (h1 d), fun d d' h => h2 d d' (congrArg rayMap h), h3, ?_⟩
  intro d hall hd hd'
  have key {x y z : D} (h : ∀ e, a e = a d ↔ e = x ∨ e = y ∨ e = z)
      (hxy : (rayDeriv (a d) (a (α x))).arg < (rayDeriv (a d) (a (α y))).arg)
      (hyz : (rayDeriv (a d) (a (α y))).arg < (rayDeriv (a d) (a (α z))).arg) :
      (σ x = y ∧ σ y = z ∧ σ z = x) ∧
        RightHandOrder (a d) (a (α x)) (a (α y)) (a (α z)) := by
    have hx := (h x).2 (by simp)
    have hy := (h y).2 (by simp)
    have hz := (h z).2 (by simp)
    have hx' := hderiv x
    have hy' := hderiv y
    have hz' := hderiv z
    rw [hx] at hx'
    rw [hy] at hy'
    rw [hz] at hz'
    refine ⟨?_, rightHandOrder_of_arg_lt (h00 d) hx' hy' hz' hxy hyz⟩
    have h5 := h4 [x, y, z] (fun _ _ => mem_univ _) (fun u hu e => by
      have hu' : a u = a d := (h u).2 (by simpa using hu)
      rw [show e ∈ [x, y, z] ↔ a e = a d by simp [h], ← hu']
      exact ⟨fun h => hP h, fun h => congrArg rayMap h⟩) (by
      have hpi := Real.pi_pos
      have k1 := Complex.neg_pi_lt_arg (rayDeriv (a d) (a (α x)))
      have k2 := Complex.arg_le_pi (rayDeriv (a d) (a (α z)))
      simp only [Checks.PlaneGraph.IsTurning, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hx, hy, hz, List.Pairwise.nil, and_true,
        IsEmpty.forall_iff, implies_true]
      refine ⟨⟨⟨hxy, ?_⟩, hxy.trans hyz, ?_⟩, hyz, ?_⟩ <;> linarith)
    simpa using h5
  have hσ : σ (σ d) ≠ σ d := fun h => hd (σ.injective h)
  have ha1 := (hall (σ d)).2 (by simp)
  have ha2 := (hall (σ (σ d))).2 (by simp)
  have hne {x y : D} (hx : a x = a d) (hy : a y = a d) (hxy : x ≠ y) :
      (rayDeriv (a d) (a (α x))).arg ≠ (rayDeriv (a d) (a (α y))).arg := fun h => by
    rw [← hx] at h
    exact hxy (harg (hy.trans hx.symm) h).symm
  have n1 := hne ha1 rfl hd
  have n2 := hne ha2 rfl hd'
  have n3 := hne ha2 ha1 hσ
  rcases n1.lt_or_gt with g1 | g1 <;> rcases n2.lt_or_gt with g2 | g2 <;>
    rcases n3.lt_or_gt with g3 | g3
  · exact absurd (key (x := σ (σ d)) (y := σ d) (z := d) (by intro e; rw [hall]; tauto) g3 g1).1.2.1
      hd'
  · exact (key (x := σ d) (y := σ (σ d)) (z := d) (by intro e; rw [hall]; tauto) g3
      g2).2.rotate.rotate
  · linarith
  · exact absurd (key (x := σ d) (y := d) (z := σ (σ d)) (by intro e; rw [hall]; tauto) g1 g2).1.1
      hd'
  · exact (key (x := σ (σ d)) (y := d) (z := σ d) (by intro e; rw [hall]; tauto) g2 g1).2.rotate
  · linarith
  · exact absurd (key (x := d) (y := σ (σ d)) (z := σ d) (by intro e; rw [hall]; tauto) g2 g3).1.1
      hσ.symm
  · exact (key (x := d) (y := σ d) (z := σ (σ d)) (by intro e; rw [hall]) g1 g3).2

/-- A shear of space that moves a given direction to the vertical one. -/
private def tilt (u : ℝ) (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((x.1.1 - u * x.2, x.1.2 - u ^ 2 * x.2), x.2)

private theorem tilt_injective (u : ℝ) : Function.Injective (tilt u) := fun x y h => by
  have h1 : x.2 = y.2 := congrArg (fun z => z.2) h
  have h2 := congrArg (fun z => z.1.1) h
  have h3 := congrArg (fun z => z.1.2) h
  simp only [tilt, h1, sub_left_inj] at h2 h3
  exact Prod.ext (Prod.ext h2 h3) h1

private theorem tilt_comb (u s t : ℝ) (x y : (ℝ × ℝ) × ℝ) :
    s • tilt u x + t • tilt u y = tilt u (s • x + t • y) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp only [tilt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private theorem det3_tilt (u : ℝ) (x y z : (ℝ × ℝ) × ℝ) :
    det3 (tilt u x) (tilt u y) (tilt u z) = det3 x y z := by
  simp only [det3, tilt]
  ring

/-- Finitely many planes in space do not contain all directions. -/
private theorem exists_tilt {D : Type*} [Finite D] {x y : D → (ℝ × ℝ) × ℝ}
    (hind : ∀ d (r s : ℝ), r • x d + s • y d = 0 → r = 0 ∧ s = 0) :
    ∃ u : ℝ, ∀ d, det3 (tilt u (x d)) (tilt u (y d)) ((0, 0), 1) ≠ 0 := by
  have h (d) : {u : ℝ | det3 (tilt u (x d)) (tilt u (y d)) ((0, 0), 1) = 0}.Finite := by
    let c₀ := (x d).1.1 * (y d).1.2 - (x d).1.2 * (y d).1.1
    let c₁ := (x d).1.2 * (y d).2 - (x d).2 * (y d).1.2
    let c₂ := (x d).2 * (y d).1.1 - (x d).1.1 * (y d).2
    let p : Polynomial ℝ := .C c₀ + .C c₁ * .X + .C c₂ * .X ^ 2
    have hp : p ≠ 0 := fun hp => by
      have e (i) := congrArg (Polynomial.coeff · i) hp
      have e0 : c₀ = 0 := by simpa [p] using e 0
      have e1 : c₁ = 0 := by simpa [p, Polynomial.coeff_X, Polynomial.coeff_C] using e 1
      have e2 : c₂ = 0 := by simpa [p, Polynomial.coeff_X, Polynomial.coeff_C] using e 2
      simp only [c₀, c₁, c₂] at e0 e1 e2
      have hz {r s : ℝ} (h1 : r * (x d).1.1 + s * (y d).1.1 = 0)
          (h2 : r * (x d).1.2 + s * (y d).1.2 = 0) (h3 : r * (x d).2 + s * (y d).2 = 0) : s = 0 :=
        (hind d r s (Prod.ext (Prod.ext h1 h2) h3)).2
      have k1 := hz (r := (y d).1.1) (s := -(x d).1.1) (by ring) (by linarith) (by linarith)
      have k2 := hz (r := (y d).1.2) (s := -(x d).1.2) (by linarith) (by ring) (by linarith)
      have k3 := hz (r := (y d).2) (s := -(x d).2) (by linarith) (by linarith) (by ring)
      have k4 : x d = 0 :=
        Prod.ext (Prod.ext (neg_eq_zero.1 k1) (neg_eq_zero.1 k2)) (neg_eq_zero.1 k3)
      exact one_ne_zero (hind d 1 0 (by simp [k4])).1
    refine (p.roots.toFinset.finite_toSet).subset fun u hu => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    rw [mem_ofPred_eq, det3_vertical] at hu
    simp only [tilt] at hu
    simp only [p, c₀, c₁, c₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    linear_combination hu
  obtain ⟨u, hu⟩ := (Set.finite_iUnion h).infinite_compl.nonempty
  exact ⟨u, fun d hd => hu (mem_iUnion.2 ⟨d, hd⟩)⟩

/-- **The order of the arcs of a graph on a sphere around its points.**  The half arcs `d` and `α d`
make up an arc, and `a d` is a vector on the ray through the end of `d`.  Different arcs meet at
most in their ends.  The order makes flows have face potentials, and where there are three arcs it
is that of the right-hand rule. -/
theorem exists_turn_of_directions {D : Type*} [Fintype D] {α : Equiv.Perm D}
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) {a : D → (ℝ × ℝ) × ℝ}
    (hind : ∀ d (r s : ℝ), r • a d + s • a (α d) = 0 → r = 0 ∧ s = 0)
    (hmeet : ∀ d d' (s t s' t' : ℝ), 0 < s → 0 ≤ t → 0 < s' → 0 ≤ t' →
      s • a d + t • a (α d) = s' • a d' + t' • a (α d') →
        t = 0 ∧ t' = 0 ∧ a d = a d' ∨ d' = d ∨ d' = α d) :
    ∃ σ : Equiv.Perm D, (∀ d, a (σ d) = a d) ∧ (∀ d d', a d = a d' → σ.SameCycle d d') ∧
      HasFacePotentials σ α ∧ ∀ d, (∀ e, a e = a d ↔ e = d ∨ e = σ d ∨ e = σ (σ d)) → σ d ≠ d →
        σ (σ d) ≠ d →
          RightHandOrder (a d) (a (α d)) (a (α (σ d))) (a (α (σ (σ d)))) := by
  obtain ⟨u, hu⟩ := exists_tilt hind
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_turn_of_rays hα hα' (a := fun d => tilt u (a d)) hu
    fun d d' s t s' t' hs ht hs' ht' h => by
      rw [tilt_comb, tilt_comb] at h
      have := hmeet d d' s t s' t' hs ht hs' ht' (tilt_injective u h)
      rwa [← (tilt_injective u).eq_iff (a := a d)] at this
  simp only [(tilt_injective u).eq_iff, RightHandOrder, det3_tilt] at h1 h2 h4
  exact ⟨σ, h1, h2, h3, h4⟩

/-- Vectors in three different half planes about an axis are met in one of two orders. -/
theorem rightHandOrder_or_swap {x : (ℝ × ℝ) × ℝ} {b : Fin 3 → (ℝ × ℝ) × ℝ}
    (hind : ∀ i (r s : ℝ), r • x + s • b i = 0 → r = 0 ∧ s = 0)
    (hne : ∀ i j (l μ : ℝ), 0 < l → b j = μ • x + l • b i → j = i) :
    RightHandOrder x (b 0) (b 1) (b 2) ∨ RightHandOrder x (b 0) (b 2) (b 1) := by
  obtain ⟨u, hu⟩ := exists_tilt (x := fun _ => x) hind
  suffices h : RightHandOrder (tilt u x) (tilt u (b 0)) (tilt u (b 1)) (tilt u (b 2)) ∨
      RightHandOrder (tilt u x) (tilt u (b 0)) (tilt u (b 2)) (tilt u (b 1)) by
    simpa only [RightHandOrder, det3_tilt] using h
  have hx : horizontal (tilt u x) ≠ 0 := by simpa using horizontal_add_smul_ne_zero (hu 0) 0
  have hb (i) : rayDeriv (tilt u x) (tilt u (b i)) ≠ 0 := fun h => by
    obtain ⟨μ, h1⟩ := exists_eq_smul_of_rayDeriv_eq_zero hx h
    refine hu i ?_
    rw [h1, det3_vertical]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have harg {i j} (hij : i ≠ j) : (rayDeriv (tilt u x) (tilt u (b i))).arg ≠
      (rayDeriv (tilt u x) (tilt u (b j))).arg := fun h => by
    obtain ⟨l, μ, hl, h1⟩ := exists_eq_add_smul_of_arg_eq hx (hb i) (hb j) h
    rw [tilt_comb, (tilt_injective u).eq_iff] at h1
    exact hij (hne i j l μ hl h1).symm
  have key {i j k} := rightHandOrder_of_arg_lt hx (hb i) (hb j) (hb k)
  rcases (harg (i := 0) (j := 1) (by decide)).lt_or_gt with g1 | g1 <;>
    rcases (harg (i := 1) (j := 2) (by decide)).lt_or_gt with g2 | g2 <;>
    rcases (harg (i := 0) (j := 2) (by decide)).lt_or_gt with g3 | g3
  · exact .inl (key g1 g2)
  · linarith
  · exact .inr (key g3 g2)
  · exact .inl (key g3 g1).rotate
  · exact .inr (key g1 g3).rotate
  · exact .inl (key g2 g3).rotate.rotate
  · linarith
  · exact .inr (key g2 g1).rotate.rotate

end

end GlFoam
