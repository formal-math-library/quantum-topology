/-
Holomorphic maps of the disc with sides on the real axis, a graph and an upright line.
-/
import Canon.Lemmas.HeegaardFloer.Winding
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Polygons between the real axis and a graph

Let `F` be continuous on the closed unit disc and holomorphic inside, real on the right half of the
circle, on the graph of `s` over the lower left quarter and on this graph or on one upright line
over the upper left one.  Seen from a point `p` off these curves the loop `F` has an argument on
each half of the circle, cut along an upright ray from `p`.  So it winds zero times, except that
for `p` between the axis and the graph it may wind once, according to the two real corners.  As a
holomorphic function winds a non-negative number of times, the graph is above the axis between
the corners if the second one is on the right, and below it otherwise, and all values lie there
between the two.

## Main definitions

* `FurtherProofs.NeckTriangles.IsGraphPolygon`: the boundary conditions.
* `FurtherProofs.NeckTriangles.graphRegion`: the part between the axis and the graph.

## Main results

* `FurtherProofs.NeckTriangles.IsGraphPolygon.nonneg`: the side on which the graph lies.
* `FurtherProofs.NeckTriangles.IsGraphPolygon.mem_graphRegion`: the values.
* `FurtherProofs.NeckTriangles.eq_of_graph_of_re_eq`: a map with only two sides, on a graph and on
  an upright line, is constant.
-/

open Set Metric Complex HeegaardFloer.ModelDisk

open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

/-! ### Arguments cut along an upright ray -/

/-- An argument of `w - p`, cut for `σ = 1` along the ray from `p` downwards and for `σ = -1` along
the ray upwards. -/
def rayArg (σ : ℝ) (p w : ℂ) : ℝ := Complex.arg (-((σ : ℂ) * I) * (w - p)) + σ * (π / 2)

/-- Off the ray it is a continuous argument. -/
theorem rayArg_facts {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p w : ℂ}
    (h : w.re ≠ p.re ∨ 0 < σ * (w.im - p.im)) :
    ContinuousAt (rayArg σ p) w ∧ Complex.exp (rayArg σ p w * I) = (w - p) / ‖w - p‖ := by
  have hs : -((σ : ℂ) * I) * (w - p) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases h with h | h
    · right
      rcases hσ with rfl | rfl <;> simpa [sub_eq_zero, eq_comm] using h
    · left
      simpa [mul_sub] using h
  have hc : Continuous fun u : ℂ => -((σ : ℂ) * I) * (u - p) := by fun_prop
  refine ⟨(ContinuousAt.comp (f := fun u : ℂ => -((σ : ℂ) * I) * (u - p))
    (Complex.continuousAt_arg hs) hc.continuousAt).add continuousAt_const, ?_⟩
  rw [rayArg]
  push_cast
  rw [add_mul, Complex.exp_add, exp_arg_mul_I (slitPlane_ne_zero hs)]
  rcases hσ with rfl | rfl
  · rw [ofReal_one, one_mul, one_mul, Complex.exp_pi_div_two_mul_I, norm_mul, norm_neg, norm_I,
      one_mul, div_mul_eq_mul_div]
    congr 1
    linear_combination (-(w - p)) * I_mul_I
  · simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, neg_neg, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I, norm_mul, norm_I, mul_neg]
    rw [div_mul_eq_mul_div, ← neg_div]
    congr 1
    linear_combination (-(w - p)) * I_mul_I

/-- The two arguments differ by a turn on the left of the rays. -/
theorem rayArg_one_sub {p w : ℂ} (h : w.re ≠ p.re) :
    rayArg 1 p w - rayArg (-1) p w = if w.re < p.re then 2 * π else 0 := by
  have e1 : -(((1 : ℝ) : ℂ) * I) * (w - p) = -(I * (w - p)) := by push_cast; ring
  have e2 : -(((-1 : ℝ) : ℂ) * I) * (w - p) = I * (w - p) := by push_cast; ring
  rw [rayArg, rayArg, e1, e2]
  split_ifs with hlt
  · rw [arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hlt)]
    ring
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos
      (by simpa using lt_of_le_of_ne (not_lt.1 hlt) h.symm)]
    ring

/-- The winding of a loop about a point, by arguments cut along one ray on each half. -/
theorem hasWinding_of_rays {F : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 1)) {p : ℂ} {σ τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hright : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).re ≠ p.re ∨ 0 < σ * ((F z).im - p.im))
    (hleft : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (F z).re ≠ p.re ∨ 0 < τ * ((F z).im - p.im)) {n : ℤ}
    (hn : (rayArg σ p (F I) - rayArg σ p (F (-I))) + (rayArg τ p (F (-I)) - rayArg τ p (F I)) =
      2 * π * n) : HasWinding (fun z => F z - p) n := by
  have hFc : Continuous fun t : ℝ => F (Complex.exp (t * I)) :=
    hF.comp_continuous (by fun_prop) fun t =>
      mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t)
  have hr : ∀ t ∈ Icc (-(π / 2)) (π / 2), (F (Complex.exp (t * I))).re ≠ p.re ∨
      0 < σ * ((F (Complex.exp (t * I))).im - p.im) := fun t ht =>
    hright _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht)
  have hl : ∀ t ∈ Icc (π / 2) (3 * π / 2), (F (Complex.exp (t * I))).re ≠ p.re ∨
      0 < τ * ((F (Complex.exp (t * I))).im - p.im) := fun t ht =>
    hleft _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  have hcont : ∀ {ρ : ℝ}, (ρ = 1 ∨ ρ = -1) → ∀ {t : ℝ}, ((F (Complex.exp (t * I))).re ≠ p.re ∨
      0 < ρ * ((F (Complex.exp (t * I))).im - p.im)) →
      ContinuousAt (fun t : ℝ => rayArg ρ p (F (Complex.exp (t * I)))) t := fun hρ t ht =>
    (rayArg_facts hρ ht).1.comp (f := fun t : ℝ => F (Complex.exp (t * I))) hFc.continuousAt
  refine ⟨fun t => rayArg σ p (F (Complex.exp (t * I))),
    fun t => rayArg τ p (F (Complex.exp (t * I))),
    fun t ht => (hcont hσ (hr t ht)).continuousWithinAt,
    fun t ht => (hcont hτ (hl t ht)).continuousWithinAt,
    fun t ht => (rayArg_facts hσ (hr t ht)).2, fun t ht => (rayArg_facts hτ (hl t ht)).2, ?_⟩
  simp only [exp_pi_div_two_mul_I', exp_three_pi_div_two_mul_I,
    HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I]
  exact hn

/-! ### The boundary conditions -/

/-- A holomorphic map of the disc, real on the right half of the circle, on the graph of `s` over
the lower left quarter and on this graph or on one upright line over the upper left quarter. -/
structure IsGraphPolygon (s : ℝ → ℝ) (F : ℂ → ℂ) : Prop where
  /-- It is continuous on the closed disc. -/
  continuousOn : ContinuousOn F (closedBall 0 1)
  /-- It is holomorphic inside. -/
  differentiableOn : DifferentiableOn ℂ F (ball 0 1)
  /-- The right half is real. -/
  im_eq_zero : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).im = 0
  /-- The lower left quarter is on the graph. -/
  im_eq : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (F z).im = s (F z).re
  /-- So is the upper left one, or it is on an upright line. -/
  upper : (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (F z).im = s (F z).re) ∨
    ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (F z).re = (F I).re

/-- The part between the axis and the graph over two points of the axis. -/
def graphRegion (s : ℝ → ℝ) (a b : ℝ) : Set ℂ :=
  {w | w.re ∈ uIcc a b ∧ w.im ∈ uIcc 0 (s w.re)}

/-- This part is closed. -/
theorem isClosed_graphRegion {s : ℝ → ℝ} (hs : Continuous s) (a b : ℝ) :
    IsClosed (graphRegion s a b) := by
  have h1 : Continuous fun w : ℂ => s w.re := hs.comp continuous_re
  simp only [graphRegion, uIcc, mem_Icc]
  exact ((isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_re continuous_const)).inter
      ((isClosed_le (continuous_const.min h1) continuous_im).inter
        (isClosed_le continuous_im (continuous_const.max h1)))

/-- One if `p` is below the height `y` and minus one otherwise. -/
def heightSide (y : ℝ) (p : ℂ) : ℝ := if p.im < y then 1 else -1

/-- This is a sign. -/
theorem heightSide_eq (y : ℝ) (p : ℂ) : heightSide y p = 1 ∨ heightSide y p = -1 := by
  unfold heightSide
  split_ifs <;> simp

/-- A point of the graph is off the ray from `p` away from it. -/
theorem ne_re_or_of_im_eq {s : ℝ → ℝ} {p w : ℂ} (hp : s p.re ≠ p.im) (hw : w.im = s w.re) :
    w.re ≠ p.re ∨ 0 < heightSide (s p.re) p * (w.im - p.im) := by
  by_cases hx : w.re = p.re
  · right
    rw [hw, hx, heightSide]
    split_ifs with hlt
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.1 hlt) hp]
  · exact Or.inl hx

/-- An open set that is not empty has a point off the axis, off a graph and off two upright
lines. -/
theorem exists_mem_off_graphs {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) (s : ℝ → ℝ)
    (a b : ℝ) : ∃ p ∈ V, p.im ≠ 0 ∧ s p.re ≠ p.im ∧ a ≠ p.re ∧ b ≠ p.re := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV w hw
  have hinf : ∀ c : ℝ, (Ioo c (c + r / 2)).Infinite := fun c => Ioo_infinite (by linarith)
  obtain ⟨x, hx, hxab⟩ := (hinf w.re).exists_notMem_finset {a, b}
  obtain ⟨y, hy, hy0⟩ := (hinf w.im).exists_notMem_finset {0, s x}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxab hy0
  refine ⟨(x : ℂ) + (y : ℂ) * I, hball ?_, by simpa using hy0.1, by simpa using Ne.symm hy0.2,
    by simpa using Ne.symm hxab.1, by simpa using Ne.symm hxab.2⟩
  rw [mem_ball_iff_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, sub_im, add_im, mul_im, zero_add]
  rw [abs_of_pos (by linarith [hx.1]), abs_of_pos (by linarith [hy.1])]
  linarith [hx.2, hy.2]

/-- **A map of the disc with one side on a graph and the other on an upright line is constant.** -/
theorem eq_of_graph_of_re_eq {s : ℝ → ℝ} {F : ℂ → ℂ} {c : ℝ}
    (hFc : ContinuousOn F (closedBall 0 1)) (hFd : DifferentiableOn ℂ F (ball 0 1))
    (hright : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).im = s (F z).re)
    (hleft : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (F z).re = c) {z w : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1) : F z = F w := by
  rcases (hFd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w₀, hw₀⟩ | ho
  · have hconst : EqOn F (fun _ => w₀) (closedBall 0 1) := EqOn.of_subset_closure hw₀
      hFc continuousOn_const ball_subset_closedBall (closure_ball 0 one_ne_zero).ge
    exact (hconst hz).trans (hconst hw).symm
  · obtain ⟨p, ⟨u, hu, rfl⟩, -, h1, hc, -⟩ := exists_mem_off_graphs (ho _ Subset.rfl isOpen_ball)
      ⟨F 0, mem_image_of_mem F (mem_ball_self one_pos)⟩ s c c
    have hσ := heightSide_eq (s (F u).re) (F u)
    have hw0 : HasWinding (fun z => F z - F u) 0 := hasWinding_of_rays
      (hFc.mono sphere_subset_closedBall) hσ hσ
      (fun z hz hre => ne_re_or_of_im_eq h1 (hright z hz hre))
      (fun z hz hre => Or.inl (by rwa [hleft z hz hre])) (by push_cast; ring)
    exact absurd (sub_self (F u)) (hw0.forall_ne_zero_of_zero (hFc.sub continuousOn_const)
      (hFd.sub_const _) u (ball_subset_closedBall hu))

namespace IsGraphPolygon

variable {s : ℝ → ℝ} {F : ℂ → ℂ} (h : IsGraphPolygon s F)

include h

/-- The winding about a point off the curves, by the arguments at the corners. -/
theorem hasWinding {p : ℂ} (h0 : p.im ≠ 0) (h1 : s p.re ≠ p.im) (hb : (F I).re ≠ p.re) {n : ℤ}
    (hn : (rayArg (heightSide 0 p) p (F I) - rayArg (heightSide 0 p) p (F (-I))) +
      (rayArg (heightSide (s p.re) p) p (F (-I)) - rayArg (heightSide (s p.re) p) p (F I)) =
        2 * π * n) : HasWinding (fun z => F z - p) n := by
  refine hasWinding_of_rays (h.continuousOn.mono sphere_subset_closedBall) (heightSide_eq 0 p)
    (heightSide_eq _ p) (fun z hz hre => ne_re_or_of_im_eq (s := fun _ => 0) h0.symm
      (h.im_eq_zero z hz hre)) (fun z hz hre => ?_) hn
  rcases le_total z.im 0 with him | him
  · exact ne_re_or_of_im_eq h1 (h.im_eq z hz hre him)
  · rcases h.upper with hu | hu
    · exact ne_re_or_of_im_eq h1 (hu z hz hre him)
    · exact Or.inl (by rwa [hu z hz hre him])

/-- The winding is not negative. -/
theorem winding_nonneg {p : ℂ} {n : ℤ} (hw : HasWinding (fun z => F z - p) n) : 0 ≤ n :=
  hw.nonneg (h.continuousOn.sub continuousOn_const) (h.differentiableOn.sub_const p)

/-- **The side on which the graph lies**: between the corners it is above the axis if the second
corner is on the right of the first one, and below the axis otherwise. -/
theorem nonneg {x : ℝ} : ((F (-I)).re < x → x < (F I).re → 0 ≤ s x) ∧
    ((F I).re < x → x < (F (-I)).re → s x ≤ 0) := by
  set p : ℂ := (x : ℂ) + ((s x / 2 : ℝ) : ℂ) * I with hp
  have hpim : p.im = s x / 2 := by simp [hp]
  have hpre : p.re = x := by simp [hp]
  constructor
  · intro hax hxb
    by_contra! hneg
    have hσ0 : heightSide 0 p = 1 := if_pos (by rw [hpim]; linarith)
    have hσ1 : heightSide (s p.re) p = -1 := if_neg (by rw [hpim, hpre]; linarith)
    have d1 := rayArg_one_sub (p := p) (w := F (-I)) (by rw [hpre]; exact hax.ne)
    have d2 := rayArg_one_sub (p := p) (w := F I) (by rw [hpre]; exact hxb.ne')
    rw [hpre, if_pos hax] at d1
    rw [hpre, if_neg (by linarith)] at d2
    have := h.winding_nonneg (h.hasWinding (p := p) (n := -1) (by rw [hpim]; linarith)
      (by rw [hpim, hpre]; linarith) (by rw [hpre]; exact hxb.ne')
      (by rw [hσ0, hσ1]; push_cast; linarith))
    omega
  · intro hbx hxa
    by_contra! hpos
    have hσ0 : heightSide 0 p = -1 := if_neg (by rw [hpim]; linarith)
    have hσ1 : heightSide (s p.re) p = 1 := if_pos (by rw [hpim, hpre]; linarith)
    have d1 := rayArg_one_sub (p := p) (w := F (-I)) (by rw [hpre]; exact hxa.ne')
    have d2 := rayArg_one_sub (p := p) (w := F I) (by rw [hpre]; exact hbx.ne)
    rw [hpre, if_neg (by linarith)] at d1
    rw [hpre, if_pos hbx] at d2
    have := h.winding_nonneg (h.hasWinding (p := p) (n := -1) (by rw [hpim]; linarith)
      (by rw [hpim, hpre]; linarith) (by rw [hpre]; exact hbx.ne)
      (by rw [hσ0, hσ1]; push_cast; linarith))
    omega

/-- **The values lie between the axis and the graph**, over the part between the corners. -/
theorem mem_graphRegion (hs : Continuous s) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    F z ∈ graphRegion s (F (-I)).re (F I).re := by
  set a := (F (-I)).re
  set b := (F I).re
  set R := graphRegion s a b with hR
  have hRc : IsClosed R := isClosed_graphRegion hs a b
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  suffices hin : ∀ w ∈ ball (0 : ℂ) 1, F w ∈ R by
    have hc := h.continuousOn
    rw [← hcl] at hc hz
    exact hRc.closure_subset_iff.2 (image_subset_iff.2 hin)
      (hc.image_closure (mem_image_of_mem F hz))
  rcases (h.differentiableOn.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w₀, hw₀⟩ | ho
  · have hconst : EqOn F (fun _ => w₀) (closedBall 0 1) := EqOn.of_subset_closure hw₀
      h.continuousOn continuousOn_const ball_subset_closedBall hcl.ge
    intro w hw
    have e : F w = F (-I) := (hconst (ball_subset_closedBall hw)).trans
      (hconst (by simp : (-I : ℂ) ∈ closedBall 0 1)).symm
    rw [e]
    refine ⟨left_mem_uIcc, ?_⟩
    rw [h.im_eq_zero (-I) (by simp) (by simp)]
    exact left_mem_uIcc
  · intro w hw
    by_contra hwR
    obtain ⟨p, ⟨⟨u, hu, rfl⟩, hpR⟩, h0, h1, ha, hb⟩ := exists_mem_off_graphs
      ((ho _ Subset.rfl isOpen_ball).inter hRc.isOpen_compl) ⟨F w, mem_image_of_mem F hw, hwR⟩ s a b
    set p := F u
    have d1 := rayArg_one_sub (p := p) (w := F (-I)) ha
    have d2 := rayArg_one_sub (p := p) (w := F I) hb
    refine (h.hasWinding (p := p) (n := 0) h0 h1 hb ?_).forall_ne_zero_of_zero
      (h.continuousOn.sub continuousOn_const) (h.differentiableOn.sub_const _) u
      (ball_subset_closedBall hu) (sub_self _)
    push_cast
    by_cases hre : p.re ∈ uIcc a b
    · -- the point is on one side of both curves
      have him : p.im ∉ uIcc 0 (s p.re) := fun hi => hpR ⟨hre, hi⟩
      have hσ : heightSide 0 p = heightSide (s p.re) p := by
        unfold heightSide
        rw [mem_uIcc] at him
        push Not at him
        split_ifs with h2 h3 h3
        · rfl
        · exact absurd (him.2 (not_lt.1 h3)) (not_lt.2 h2.le)
        · exact absurd (him.1 (not_lt.1 h2)) (not_lt.2 h3.le)
        · rfl
      rw [hσ]
      ring
    · -- both corners are on one side of the point
      have hside : rayArg 1 p (F I) - rayArg (-1) p (F I) =
          rayArg 1 p (F (-I)) - rayArg (-1) p (F (-I)) := by
        rw [d1, d2]
        rw [mem_uIcc] at hre
        push Not at hre
        refine if_congr ⟨fun h2 => ?_, fun h2 => ?_⟩ rfl rfl
        · by_contra! h3
          exact absurd (hre.2 h2.le) (not_lt.2 h3)
        · by_contra! h3
          exact absurd (hre.1 h2.le) (not_lt.2 h3)
      unfold heightSide
      split_ifs <;> linarith

end IsGraphPolygon

end FurtherProofs.NeckTriangles

end
