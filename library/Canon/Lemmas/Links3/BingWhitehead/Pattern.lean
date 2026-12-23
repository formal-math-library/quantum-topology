import Canon.Published3.BingWhitehead.Pattern
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The patterns of a Bing–Whitehead decomposition are embedded solid tori

The neighbourhood of the boundary of a rectangle is parametrised by the solid torus: the circle is
projected to the boundary of the rectangle from its centre.  Carried into the solid torus this gives
embeddings onto the components of the Bing double and onto the Whitehead doubles.
-/

noncomputable section

namespace Published3.BingWhitehead

open Metric Real

/-- The function whose level sets are the boundaries of rectangles. -/
def level (c h p t : ℝ) : ℝ := max |p| (4 * (|t - c| - h))

theorem mem_ring {c h : ℝ} {x : ℂ × ℝ} :
    x ∈ ring c h ↔ (level c h x.1.re x.2 - 1 / 4) ^ 2 + x.1.im ^ 2 ≤ (1 / 16) ^ 2 :=
  Iff.rfl

theorem level_mem_of_mem_ring {c h : ℝ} {x : ℂ × ℝ} (hx : x ∈ ring c h) :
    level c h x.1.re x.2 ∈ Set.Icc (3 / 16 : ℝ) (5 / 16) ∧ |x.1.im| ≤ 1 / 16 := by
  rw [mem_ring] at hx
  have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := level c h x.1.re x.2 - 1 / 4) (b := 1 / 16)
    (by nlinarith [sq_nonneg x.1.im]) (by norm_num))
  refine ⟨⟨by linarith, by linarith⟩, abs_le_of_sq_le_sq ?_ (by norm_num)⟩
  nlinarith [sq_nonneg (level c h x.1.re x.2 - 1 / 4)]

theorem norm_lt_of_mem_ring {c h : ℝ} {x : ℂ × ℝ} (hx : x ∈ ring c h) : ‖x.1‖ < 1 := by
  obtain ⟨h1, h2⟩ := level_mem_of_mem_ring hx
  have h3 : |x.1.re| ≤ 5 / 16 := (le_max_left _ _).trans h1.2
  linarith [Complex.norm_le_abs_re_add_abs_im x.1]

/-! ### The parametrisation of a ring -/

/-- The size of the rectangle that corresponds to the coordinate `z` of the disc. -/
def size (z : ℂ) : ℝ := 1 / 4 + z.re / 16

/-- The inverse of the factor by which a point of the unit circle is stretched to the boundary of
the rectangle of size `r`. -/
def shrink (h r : ℝ) (s : Circle) : ℝ := max (|(s : ℂ).re| / r) (|(s : ℂ).im| / (h + r / 4))

/-- The parametrisation of a ring by the solid torus. -/
def ringMap (c h : ℝ) (x : Circle × closedBall (0 : ℂ) 1) : ℂ × ℝ :=
  (⟨(x.1 : ℂ).re / shrink h (size x.2) x.1, (x.2 : ℂ).im / 16⟩,
    c + (x.1 : ℂ).im / shrink h (size x.2) x.1)

theorem size_mem (z : closedBall (0 : ℂ) 1) : size z ∈ Set.Icc (3 / 16 : ℝ) (5 / 16) := by
  have h := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.1 z.2))
  exact ⟨by unfold size; linarith, by unfold size; linarith⟩

theorem shrink_pos {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (s : Circle) : 0 < shrink h r s := by
  rcases eq_or_ne (s : ℂ).re 0 with h0 | h0
  · refine lt_max_of_lt_right (div_pos (abs_pos.2 fun h1 => ?_) (by positivity))
    exact s.coe_ne_zero (Complex.ext h0 h1)
  · exact lt_max_of_lt_left (div_pos (abs_pos.2 h0) hr)

theorem level_ringMap {c h : ℝ} (hh : 0 ≤ h) (x : Circle × closedBall (0 : ℂ) 1) :
    level c h (ringMap c h x).1.re (ringMap c h x).2 = size x.2 := by
  have hr : 0 < size x.2 := by linarith [(size_mem x.2).1]
  have hk : 0 < h + size x.2 / 4 := by positivity
  have hm := shrink_pos hh hr x.1
  have h1 : |(x.1 : ℂ).re| ≤ size x.2 * shrink h (size x.2) x.1 := by
    rw [mul_comm, ← div_le_iff₀ hr]
    exact le_max_left _ _
  have h2 : |(x.1 : ℂ).im| ≤ (h + size x.2 / 4) * shrink h (size x.2) x.1 := by
    rw [mul_comm, ← div_le_iff₀ hk]
    exact le_max_right _ _
  have e1 : |(x.1 : ℂ).re / shrink h (size x.2) x.1| ≤ size x.2 := by
    rwa [abs_div, abs_of_pos hm, div_le_iff₀ hm]
  have e2 : |(x.1 : ℂ).im / shrink h (size x.2) x.1| ≤ h + size x.2 / 4 := by
    rwa [abs_div, abs_of_pos hm, div_le_iff₀ hm]
  simp only [level, ringMap, add_sub_cancel_left]
  refine le_antisymm (max_le e1 (by linarith)) ?_
  rcases max_choice (|(x.1 : ℂ).re| / size x.2) (|(x.1 : ℂ).im| / (h + size x.2 / 4)) with h3 | h3
  · refine le_max_of_le_left ?_
    have h4 : |(x.1 : ℂ).re| = size x.2 * shrink h (size x.2) x.1 := by
      rw [shrink, h3, mul_div_cancel₀ _ hr.ne']
    rw [abs_div, abs_of_pos hm, h4, mul_div_cancel_right₀ _ hm.ne']
  · refine le_max_of_le_right ?_
    have h4 : |(x.1 : ℂ).im| = (h + size x.2 / 4) * shrink h (size x.2) x.1 := by
      rw [shrink, h3, mul_div_cancel₀ _ hk.ne']
    rw [abs_div, abs_of_pos hm, h4, mul_div_cancel_right₀ _ hm.ne']
    linarith

theorem ringMap_mem {c h : ℝ} (hh : 0 ≤ h) (x : Circle × closedBall (0 : ℂ) 1) :
    ringMap c h x ∈ ring c h := by
  rw [mem_ring, level_ringMap hh]
  have hx := mem_closedBall_zero_iff.1 x.2.2
  have h1 : (x.2 : ℂ).re ^ 2 + (x.2 : ℂ).im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm_sub_sq_re (x.2 : ℂ)
    nlinarith [norm_nonneg (x.2 : ℂ)]
  simp only [size, ringMap]
  nlinarith

theorem ringMap_injective {c h : ℝ} (hh : 0 ≤ h) : Function.Injective (ringMap c h) := by
  intro x y hxy
  have h1 : size x.2 = size y.2 := by rw [← level_ringMap hh x, ← level_ringMap hh y, hxy]
  have hz : x.2 = y.2 := by
    refine Subtype.ext (Complex.ext ?_ ?_)
    · unfold size at h1
      linarith
    · have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) hxy
      simp only [ringMap] at h2
      linarith
  have hm := shrink_pos hh (by linarith [(size_mem x.2).1] : 0 < size x.2) x.1
  have hm' := shrink_pos hh (by linarith [(size_mem y.2).1] : 0 < size y.2) y.1
  have hs : (x.1 : ℂ) / (shrink h (size x.2) x.1 : ℝ) = y.1 / (shrink h (size y.2) y.1 : ℝ) := by
    refine Complex.ext ?_ ?_
    · have h2 := congrArg (fun p : ℂ × ℝ => p.1.re) hxy
      simpa [ringMap, Complex.div_ofReal_re] using h2
    · have h2 := congrArg (fun p : ℂ × ℝ => p.2) hxy
      simpa [ringMap, Complex.div_ofReal_im] using h2
  have hn := congrArg norm hs
  rw [norm_div, norm_div, Circle.norm_coe, Circle.norm_coe, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hm'.le, one_div, one_div, inv_inj] at hn
  rw [hn, div_left_inj' (Complex.ofReal_ne_zero.2 hm'.ne')] at hs
  exact Prod.ext (Circle.ext hs) hz

theorem exists_ringMap_eq {c h : ℝ} (hh : 0 ≤ h) {p : ℂ × ℝ} (hp : p ∈ ring c h) :
    ∃ x, ringMap c h x = p := by
  set r := level c h p.1.re p.2 with hr
  obtain ⟨⟨hr1, hr2⟩, him⟩ := level_mem_of_mem_ring hp
  have hr0 : 0 < r := by linarith
  have hk : 0 < h + r / 4 := by positivity
  have hz : ‖(⟨16 * (r - 1 / 4), 16 * p.1.im⟩ : ℂ)‖ ≤ 1 := by
    rw [mem_ring] at hp
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  have hsize : size (⟨16 * (r - 1 / 4), 16 * p.1.im⟩ : ℂ) = r := by
    unfold size
    ring
  have hmax : max (|p.1.re| / r) (|p.2 - c| / (h + r / 4)) = 1 := by
    have h1 : |p.1.re| ≤ r := le_max_left _ _
    have h2 : 4 * (|p.2 - c| - h) ≤ r := le_max_right _ _
    refine le_antisymm (max_le ((div_le_one hr0).2 h1) ((div_le_one hk).2 (by linarith))) ?_
    rcases max_choice |p.1.re| (4 * (|p.2 - c| - h)) with h3 | h3
    · exact le_max_of_le_left ((one_le_div hr0).2 (hr.trans h3).le)
    · exact le_max_of_le_right ((one_le_div hk).2 (by linarith [hr.trans h3]))
  set v : ℂ := ⟨p.1.re, p.2 - c⟩ with hv
  have hv0 : v ≠ 0 := by
    rintro h0
    have h1 : p.1.re = 0 := congrArg Complex.re h0
    have h2 : p.2 - c = 0 := congrArg Complex.im h0
    rw [h1, h2] at hmax
    simp at hmax
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set s : Circle := Circle.exp v.arg with hs
  have hsv : (s : ℂ) = v / (‖v‖ : ℝ) := by
    rw [hs, Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2 hn.ne'), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I v
  have hre : (s : ℂ).re = p.1.re / ‖v‖ := by rw [hsv, Complex.div_ofReal_re]
  have him' : (s : ℂ).im = (p.2 - c) / ‖v‖ := by rw [hsv, Complex.div_ofReal_im]
  have hshrink : shrink h r s = ‖v‖⁻¹ := by
    rw [shrink, hre, him', abs_div, abs_div, abs_norm, div_right_comm, div_right_comm (|p.2 - c|),
      max_div_div_right hn.le, hmax, one_div]
  refine ⟨(s, ⟨_, mem_closedBall_zero_iff.2 hz⟩), ?_⟩
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [ringMap, hsize, hshrink, hre, div_inv_eq_mul]
    exact div_mul_cancel₀ _ hn.ne'
  · simp only [ringMap]
    ring
  · simp only [ringMap, hsize, hshrink, him', div_inv_eq_mul]
    rw [div_mul_cancel₀ _ hn.ne', add_sub_cancel]

theorem continuous_ringMap {c h : ℝ} (hh : 0 ≤ h) : Continuous (ringMap c h) := by
  have hr : ∀ x : Circle × closedBall (0 : ℂ) 1, 0 < size x.2 := fun x => by
    linarith [(size_mem x.2).1]
  have hsize : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => size x.2 := by
    unfold size
    fun_prop
  have hre : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => (x.1 : ℂ).re := by fun_prop
  have him : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => (x.1 : ℂ).im := by fun_prop
  have hshrink : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => shrink h (size x.2) x.1 :=
    (hre.abs.div hsize fun x => (hr x).ne').max
      (him.abs.div (continuous_const.add (hsize.div_const 4)) fun x => by
        have := hr x
        positivity)
  have hm : ∀ x : Circle × closedBall (0 : ℂ) 1, shrink h (size x.2) x.1 ≠ 0 :=
    fun x => (shrink_pos hh (hr x) x.1).ne'
  have h1 : Continuous fun x : Circle × closedBall (0 : ℂ) 1 =>
      Complex.equivRealProdCLM.symm ((x.1 : ℂ).re / shrink h (size x.2) x.1, (x.2 : ℂ).im / 16) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((hre.div hshrink hm).prodMk (by fun_prop))
  exact h1.prodMk (continuous_const.add (him.div hshrink hm))

/-! ### Rings in the solid torus -/

variable {u : ℝ → Circle} {c h : ℝ}

/-- The parametrisation of a ring in the solid torus whose plane is turned by `(u t)⁻¹` at the
coordinate `t` of the circle. -/
def torusMap (u : ℝ → Circle) (c : ℝ) (hh : 0 ≤ h) (x : Circle × closedBall (0 : ℂ) 1) :
    Circle × closedBall (0 : ℂ) 1 :=
  (Circle.exp (2 * π * (ringMap c h x).2),
    ⟨((u (ringMap c h x).2)⁻¹ : Circle) * (ringMap c h x).1, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact (norm_lt_of_mem_ring (ringMap_mem hh x)).le⟩)

theorem torusMap_fst (hh : 0 ≤ h) (x : Circle × closedBall (0 : ℂ) 1) :
    (torusMap u c hh x).1 = Circle.exp (2 * π * (ringMap c h x).2) :=
  rfl

theorem torusMap_snd (hh : 0 ≤ h) (x : Circle × closedBall (0 : ℂ) 1) :
    ((torusMap u c hh x).2 : ℂ) = (u (ringMap c h x).2 : ℂ)⁻¹ * (ringMap c h x).1 := by
  simp [torusMap]

theorem range_torusMap (hh : 0 ≤ h) : Set.range (torusMap u c hh) =
    {x | ∃ t : ℝ, x.1 = Circle.exp (2 * π * t) ∧ ((u t : ℂ) * x.2, t) ∈ ring c h} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(ringMap c h y).2, rfl, ?_⟩
    rw [torusMap_snd, mul_inv_cancel_left₀ (u _).coe_ne_zero]
    exact ringMap_mem hh y
  · rintro ⟨t, h1, h2⟩
    obtain ⟨y, hy⟩ := exists_ringMap_eq hh h2
    refine ⟨y, Prod.ext ?_ (Subtype.ext ?_)⟩
    · rw [h1, torusMap_fst, hy]
    · rw [torusMap_snd, hy, inv_mul_cancel_left₀ (u t).coe_ne_zero]

theorem continuous_torusMap (hu : Continuous u) (hh : 0 ≤ h) : Continuous (torusMap u c hh) := by
  have h1 := continuous_ringMap (c := c) hh
  refine (Circle.exp.continuous.comp (continuous_const.mul h1.snd)).prodMk ?_
  exact ((continuous_subtype_val.comp (hu.comp h1.snd).inv).mul h1.fst).subtype_mk _

theorem isClosedEmbedding_torusMap (hu : Continuous u) (hh : 0 ≤ h)
    (H : ∀ p ∈ ring c h, ∀ q ∈ ring c h, Circle.exp (2 * π * p.2) = Circle.exp (2 * π * q.2) →
      (u p.2 : ℂ)⁻¹ * p.1 = (u q.2 : ℂ)⁻¹ * q.1 → p.2 = q.2) :
    Topology.IsClosedEmbedding (torusMap u c hh) := by
  refine (continuous_torusMap hu hh).isClosedEmbedding
    fun x y hxy => ringMap_injective (c := c) hh ?_
  have h1 : (torusMap u c hh x).1 = (torusMap u c hh y).1 := by rw [hxy]
  have h2 : ((torusMap u c hh x).2 : ℂ) = (torusMap u c hh y).2 := by rw [hxy]
  rw [torusMap_fst, torusMap_fst] at h1
  rw [torusMap_snd, torusMap_snd] at h2
  have h3 := H _ (ringMap_mem hh x) _ (ringMap_mem hh y) h1 h2
  refine Prod.ext ?_ h3
  rw [h3] at h2
  exact mul_left_cancel₀ (inv_ne_zero (u _).coe_ne_zero) h2

/-! ### The Bing double -/

theorem exp_eq_exp_iff {s t : ℝ} :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ n : ℤ, s = t + n := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun n => ⟨fun h1 => ?_, fun h1 => by rw [h1]; ring⟩
  have h2 : 2 * π * (s - (t + n)) = 0 := by linear_combination h1
  linarith [(mul_eq_zero.1 h2).resolve_left (by positivity)]

theorem exp_add_half (t : ℝ) :
    (Circle.exp (2 * π * (t + 1 / 2)) : ℂ) = -Circle.exp (2 * π * t) := by
  rw [mul_add, Circle.exp_add, Circle.coe_mul, mul_one_div, mul_div_cancel_left₀ _ two_ne_zero,
    Circle.coe_exp π, Complex.exp_pi_mul_I, mul_neg_one]

theorem exp_quarter_turn : (Circle.exp (2 * π * (1 / 4)) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, show 2 * π * (1 / 4) = π / 2 by ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem abs_sub_le_of_mem_ring {p : ℂ × ℝ} (hp : p ∈ ring c h) : |p.2 - c| ≤ h + 5 / 64 := by
  have h1 : 4 * (|p.2 - c| - h) ≤ 5 / 16 := (le_max_right _ _).trans (level_mem_of_mem_ring hp).1.2
  linarith

theorem le_abs_sub_of_mem_ring {p : ℂ × ℝ} (hp : p ∈ ring c h) (hre : |p.1.re| ≤ 1 / 16) :
    h + 3 / 64 ≤ |p.2 - c| := by
  have h1 := (level_mem_of_mem_ring hp).1.1
  rcases le_max_iff.1 h1 with h2 | h2 <;> linarith

theorem exp_neg_pi_div_two_pow (j : ℕ) :
    ((Circle.exp (-(π / 2)) ^ j : Circle) : ℂ) = (-Complex.I) ^ j := by
  rw [Circle.coe_pow, Circle.coe_exp]
  congr 1
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- The parametrisation of a component of the Bing double by the solid torus. -/
def bingMap (j : Fin 2) : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 :=
  torusMap (fun _ => Circle.exp (-(π / 2)) ^ (j : ℕ)) (1 / 4 + j / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)

theorem isClosedEmbedding_bingMap (j : Fin 2) : Topology.IsClosedEmbedding (bingMap j) := by
  refine isClosedEmbedding_torusMap continuous_const _ fun p hp q hq h1 _ => ?_
  obtain ⟨n, hn⟩ := exp_eq_exp_iff.1 h1
  have h2 := abs_le.1 (abs_sub_le_of_mem_ring hp)
  have h3 := abs_le.1 (abs_sub_le_of_mem_ring hq)
  have h4 : (n : ℝ) < 1 := by linarith
  have h5 : (-1 : ℝ) < n := by linarith
  have h6 : n = 0 := by
    norm_cast at h4 h5
    omega
  rw [hn, h6, Int.cast_zero, add_zero]

theorem range_bingMap (j : Fin 2) : Set.range (bingMap j) = bingTorus j := by
  rw [bingMap, range_torusMap]
  simp only [exp_neg_pi_div_two_pow]
  rfl

/-- The components of the Bing double are embedded solid tori, and the coordinate of the circle
lifts to the real line on them. -/
theorem exists_isClosedEmbedding_bingTorus (j : Fin 2) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (f : Circle × closedBall (0 : ℂ) 1 → ℝ), Topology.IsClosedEmbedding e ∧
      Set.range e = bingTorus j ∧ Continuous f ∧ ∀ x, (e x).1 = Circle.exp (f x) :=
  ⟨bingMap j, fun x => 2 * π * (ringMap (1 / 4 + j / 2) (1 / 4) x).2, isClosedEmbedding_bingMap j,
    range_bingMap j, continuous_const.mul (continuous_ringMap (by norm_num)).snd, fun _ => rfl⟩

theorem disjoint_bingTorus : Disjoint (bingTorus 0) (bingTorus 1) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, h1, h2⟩ ⟨t, h3, h4⟩
  obtain ⟨n, rfl⟩ := exp_eq_exp_iff.1 (h1.symm.trans h3)
  have h5 := abs_sub_le_of_mem_ring h2
  have h6 := abs_sub_le_of_mem_ring h4
  have h7 : |(x.2 : ℂ).im| ≤ 1 / 16 := by simpa using (level_mem_of_mem_ring h2).2
  have h8 : |(x.2 : ℂ).re| ≤ 1 / 16 := by simpa using (level_mem_of_mem_ring h4).2
  have h9 := le_abs_sub_of_mem_ring h2 (by simpa using h8)
  have h10 := le_abs_sub_of_mem_ring h4 (by simpa using h7)
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h5 h6 h9 h10
  rw [abs_le] at h5 h6
  have h11 : (-1 : ℝ) ≤ n := by
    by_contra! h
    have h' : n ≤ -2 := by norm_cast at h; omega
    have h'' : (n : ℝ) ≤ -2 := by exact_mod_cast h'
    linarith
  have h12 : (n : ℝ) ≤ 0 := by
    by_contra! h
    have h' : 1 ≤ n := by norm_cast at h
    have h'' : (1 : ℝ) ≤ n := by exact_mod_cast h'
    linarith
  have h13 : n = -1 ∨ n = 0 := by
    norm_cast at h11 h12
    omega
  rcases h13 with rfl | rfl <;> push_cast at * <;> rcases le_abs.1 h9 with h | h <;>
    rcases le_abs.1 h10 with h' | h' <;> linarith

/-! ### The Whitehead doubles -/

theorem exp_quarter (b : Bool) (n : ℤ) (hn : n = 1 ∨ n = -1) :
    (Circle.exp ((if b then -1 else 1) * (π / 2 * n)) : ℂ) = Complex.I ∨
      (Circle.exp ((if b then -1 else 1) * (π / 2 * n)) : ℂ) = -Complex.I := by
  have h1 : (Circle.exp (π / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rcases hn with rfl | rfl <;> cases b <;> simp [h1]

theorem whitehead_coordinate_eq {b : Bool} {p q : ℂ × ℝ} (hp : p ∈ ring (1 / 2) (1 / 2))
    (hq : q ∈ ring (1 / 2) (1 / 2)) (h1 : Circle.exp (2 * π * p.2) = Circle.exp (2 * π * q.2))
    (h2 : (Circle.exp ((if b then -1 else 1) * (π / 2 * p.2)) : ℂ)⁻¹ * p.1 =
      (Circle.exp ((if b then -1 else 1) * (π / 2 * q.2)) : ℂ)⁻¹ * q.1) : p.2 = q.2 := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff.1 h1
  have h3 := abs_le.1 (abs_sub_le_of_mem_ring hp)
  have h4 := abs_le.1 (abs_sub_le_of_mem_ring hq)
  have h5 : (n : ℝ) < 2 := by linarith
  have h6 : (-2 : ℝ) < n := by linarith
  have h7 : n = 0 ∨ n = 1 ∨ n = -1 := by
    norm_cast at h5 h6
    omega
  rcases h7 with rfl | h7
  · simpa using hn
  exfalso
  have h8 : p.1 = Circle.exp ((if b then -1 else 1) * (π / 2 * n)) * q.1 := by
    rw [hn, mul_add, mul_add, Circle.exp_add, Circle.coe_mul, mul_inv, mul_assoc] at h2
    have h9 := mul_left_cancel₀ (inv_ne_zero (Circle.exp _).coe_ne_zero) h2
    rwa [inv_mul_eq_iff_eq_mul₀ (Circle.exp _).coe_ne_zero] at h9
  have h9 : |p.1.re| = |q.1.im| ∧ |p.1.im| = |q.1.re| := by
    rcases exp_quarter b n h7 with h | h <;> rw [h8, h] <;> simp
  have h10 := le_abs_sub_of_mem_ring hp (h9.1 ▸ (level_mem_of_mem_ring hq).2)
  have h11 := le_abs_sub_of_mem_ring hq (h9.2 ▸ (level_mem_of_mem_ring hp).2)
  rcases h7 with rfl | rfl <;> push_cast at hn <;> rcases le_abs.1 h10 with h | h <;>
    rcases le_abs.1 h11 with h' | h' <;> linarith

/-- The parametrisation of a Whitehead double by the solid torus. -/
def whiteheadMap (b : Bool) : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 :=
  torusMap (fun t => Circle.exp ((if b then -1 else 1) * (π / 2 * t))) (1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem isClosedEmbedding_whiteheadMap (b : Bool) : Topology.IsClosedEmbedding (whiteheadMap b) :=
  isClosedEmbedding_torusMap (by fun_prop) _ fun _ hp _ hq => whitehead_coordinate_eq hp hq

theorem range_whiteheadMap (b : Bool) : Set.range (whiteheadMap b) = whiteheadTorus b := by
  rw [whiteheadMap, range_torusMap]
  rfl

/-- The Whitehead doubles are embedded solid tori, and the coordinate of the circle lifts to the
real line on them. -/
theorem exists_isClosedEmbedding_whiteheadTorus (b : Bool) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (f : Circle × closedBall (0 : ℂ) 1 → ℝ), Topology.IsClosedEmbedding e ∧
      Set.range e = whiteheadTorus b ∧ Continuous f ∧ ∀ x, (e x).1 = Circle.exp (f x) :=
  ⟨whiteheadMap b, fun x => 2 * π * (ringMap (1 / 2) (1 / 2) x).2, isClosedEmbedding_whiteheadMap b,
    range_whiteheadMap b, continuous_const.mul (continuous_ringMap (by norm_num)).snd, fun _ => rfl⟩

/-- The section of a ring in the middle consists of two discs. -/
theorem section_iff (v : ℂ) : (|v.re| - 1 / 4) ^ 2 + v.im ^ 2 ≤ (1 / 16) ^ 2 ↔
    ‖v - 1 / 4‖ ≤ 1 / 16 ∨ ‖v + 1 / 4‖ ≤ 1 / 16 := by
  have h1 : ∀ z : ℂ, ‖z‖ ≤ 1 / 16 ↔ z.re ^ 2 + z.im ^ 2 ≤ (1 / 16) ^ 2 := fun z => by
    rw [← sq_le_sq₀ (norm_nonneg z) (by norm_num), Complex.sq_norm, Complex.normSq_apply, ← sq,
      ← sq]
  have h2 : ((1 / 4 : ℂ)).re = 1 / 4 ∧ ((1 / 4 : ℂ)).im = 0 := by norm_num
  rw [h1, h1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, h2.1, h2.2, sub_zero,
    add_zero]
  rcases abs_cases v.re with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · refine ⟨Or.inl, fun h3 => h3.elim id fun h3 => ?_⟩
    nlinarith
  · refine ⟨fun h3 => Or.inr (by linarith), fun h3 => h3.elim (fun h3 => ?_) fun h3 => by linarith⟩
    nlinarith

theorem norm_sub_inv_div {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) : ‖w - u⁻¹ / 4‖ = ‖u * w - 1 / 4‖ := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  rw [← one_mul ‖w - u⁻¹ / 4‖, ← hu, ← norm_mul, mul_sub, mul_div_assoc', mul_inv_cancel₀ h0]

theorem norm_add_inv_div {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) : ‖w + u⁻¹ / 4‖ = ‖u * w + 1 / 4‖ := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  rw [← one_mul ‖w + u⁻¹ / 4‖, ← hu, ← norm_mul, mul_add, mul_div_assoc', mul_inv_cancel₀ h0]

/-! ### Parallel copies -/

theorem norm_copy_lt {n : ℕ} (j : Fin n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(2 * j + 1) / n - 1 + z / (2 * n)‖ < 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos j
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have h1 : ‖((2 * j + 1) / n - 1 : ℂ)‖ ≤ 1 - 1 / n := by
    have h2 : ((2 * j + 1) / n - 1 : ℂ) = ((2 * j + 1) / n - 1 : ℝ) := by push_cast; rfl
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · have h3 : (1 : ℝ) / n ≤ (2 * j + 1) / n := by gcongr; linarith [j.1.cast_nonneg (α := ℝ)]
      linarith
    · have h3 : (2 * j + 1) / n + 1 / n ≤ (2 : ℝ) := by
        rw [← add_div, div_le_iff₀ (by linarith)]
        linarith
      linarith
  have h4 : ‖(z / (2 * n) : ℂ)‖ < 1 / n := by
    rw [norm_div, norm_mul, Complex.norm_two, Complex.norm_natCast,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith [norm_add_le ((2 * j + 1) / n - 1 : ℂ) (z / (2 * n))]

/-- The embedding of the solid torus onto the `j`-th of `n` parallel solid tori. -/
def copyMap (n : ℕ) (j : Fin n) (x : Circle × closedBall (0 : ℂ) 1) :
    Circle × closedBall (0 : ℂ) 1 :=
  (x.1, ⟨(2 * j + 1) / n - 1 + x.2 / (2 * n),
    mem_closedBall_zero_iff.2 (norm_copy_lt j (mem_closedBall_zero_iff.1 x.2.2)).le⟩)

theorem copyMap_fst {n : ℕ} (j : Fin n) (x : Circle × closedBall (0 : ℂ) 1) :
    (copyMap n j x).1 = x.1 :=
  rfl

theorem copyMap_snd {n : ℕ} (j : Fin n) (x : Circle × closedBall (0 : ℂ) 1) :
    ((copyMap n j x).2 : ℂ) = (2 * j + 1) / n - 1 + x.2 / (2 * n) :=
  rfl

theorem parallelCopy_eq {n : ℕ} (j : Fin n) (S : Set (Circle × closedBall (0 : ℂ) 1)) :
    parallelCopy n j S = copyMap n j '' S := by
  ext x
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    exact ⟨y, hy, Prod.ext h1.symm (Subtype.ext h2.symm)⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl, rfl⟩

theorem isClosedEmbedding_copyMap {n : ℕ} (j : Fin n) :
    Topology.IsClosedEmbedding (copyMap n j) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  refine Continuous.isClosedEmbedding ?_ fun x y hxy => ?_
  · exact continuous_fst.prodMk ((by fun_prop : Continuous fun x : Circle × closedBall (0 : ℂ) 1 =>
      ((2 * j + 1) / n - 1 + x.2 / (2 * n) : ℂ)).subtype_mk _)
  · have h1 : (copyMap n j x).1 = (copyMap n j y).1 := by rw [hxy]
    have h2 : ((copyMap n j x).2 : ℂ) = (copyMap n j y).2 := by rw [hxy]
    rw [copyMap_snd, copyMap_snd, add_right_inj, div_left_inj' (by simpa using hn)] at h2
    exact Prod.ext h1 (Subtype.ext h2)

theorem disjoint_parallelCopy {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (S T : Set (Circle × closedBall (0 : ℂ) 1)) :
    Disjoint (parallelCopy n i S) (parallelCopy n j T) := by
  rw [Set.disjoint_left]
  rintro x ⟨y, -, -, h1⟩ ⟨z, -, -, h2⟩
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  rw [h1] at h2
  field_simp at h2
  have h3 : (4 * ((i : ℤ) - j : ℤ) : ℂ) = z.2 - y.2 := by
    push_cast
    linear_combination h2
  have h4 : (4 * |((i : ℤ) - j : ℤ)| : ℝ) ≤ 2 := by
    have h5 := norm_sub_le (z.2 : ℂ) y.2
    rw [← h3, norm_mul, Complex.norm_intCast] at h5
    norm_num at h5
    have h6 := mem_closedBall_zero_iff.1 y.2.2
    have h7 := mem_closedBall_zero_iff.1 z.2.2
    push_cast
    linarith
  have h5 : (1 : ℤ) ≤ |((i : ℤ) - j : ℤ)| := Int.one_le_abs fun h => hij (Fin.ext (by omega))
  have h6 : (1 : ℝ) ≤ |((i : ℤ) - j : ℤ)| := by exact_mod_cast h5
  linarith

theorem disjoint_parallelCopy_same {n : ℕ} (j : Fin n)
    {S T : Set (Circle × closedBall (0 : ℂ) 1)} (h : Disjoint S T) :
    Disjoint (parallelCopy n j S) (parallelCopy n j T) := by
  rw [parallelCopy_eq, parallelCopy_eq]
  exact (Set.disjoint_image_iff (isClosedEmbedding_copyMap j).injective).2 h

theorem pairwise_disjoint_ramifiedBing (n : ℕ) :
    Pairwise fun i j => Disjoint (ramifiedBing n i) (ramifiedBing n j) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ hij
  rcases eq_or_ne i j with rfl | h
  · refine disjoint_parallelCopy_same i ?_
    fin_cases k <;> fin_cases l
    · exact (hij rfl).elim
    · exact disjoint_bingTorus
    · exact disjoint_bingTorus.symm
    · exact (hij rfl).elim
  · exact disjoint_parallelCopy h _ _

theorem pairwise_disjoint_ramifiedWhitehead {n : ℕ} (σ : Fin n → Bool) :
    Pairwise fun i j => Disjoint (ramifiedWhitehead σ i) (ramifiedWhitehead σ j) :=
  fun _ _ h => disjoint_parallelCopy h _ _

/-- A parallel copy of an embedded solid torus is an embedded solid torus. -/
theorem exists_isClosedEmbedding_parallelCopy {n : ℕ} (j : Fin n)
    {S : Set (Circle × closedBall (0 : ℂ) 1)}
    (hS : ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (f : Circle × closedBall (0 : ℂ) 1 → ℝ), Topology.IsClosedEmbedding e ∧
      Set.range e = S ∧ Continuous f ∧ ∀ x, (e x).1 = Circle.exp (f x)) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (f : Circle × closedBall (0 : ℂ) 1 → ℝ), Topology.IsClosedEmbedding e ∧
      Set.range e = parallelCopy n j S ∧ Continuous f ∧ ∀ x, (e x).1 = Circle.exp (f x) := by
  obtain ⟨e, f, h1, h2, h3, h4⟩ := hS
  refine ⟨copyMap n j ∘ e, f, (isClosedEmbedding_copyMap j).comp h1, ?_, h3, h4⟩
  rw [Set.range_comp, h2, parallelCopy_eq]

end Published3.BingWhitehead

end
