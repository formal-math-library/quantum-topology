/-
Lemmas on the model singular connections of the Hopf link of two great circles with its arc: the
holonomy around the small circles that link the arc and the first circle.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.InstantonFloer.HopfDisc
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Model singular connections of the Hopf link with its arc

A model singular connection has prescribed holonomy around the boundary of every small disc that
is transverse to the link or to the arc.  For the Hopf link `SingularInstanton.greatHopf` the
discs `SingularInstanton.arcDisc` and `SingularInstanton.linkDisc` are such discs, so that a model
connection has holonomy `-1` around the circles `SingularInstanton.arcDisc_circle` and holonomy
of real part zero and of square `-1` around the circles `SingularInstanton.linkDisc_circle`.  A
connection that is bounded has holonomy near `1` around small circles, so a model connection is
not bounded near the arc.
-/

open scoped Quaternion ContDiff
open Metric

namespace SingularInstanton

variable {n : ℕ}

/-- A model singular connection takes values of real part zero on the velocity of a curve at the
times at which the curve is in the complement of the link and the arc. -/
theorem IsSingularModel.re_alongCurve {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {A : Form} (h : IsSingularModel Γ A) {c : ℝ → ℍ[ℝ]} {τ : ℝ} (hc : c τ ∈ Γ.complement) :
    (alongCurve A c τ).re = 0 := by
  simp [alongCurve, h.2.1 _ _ hc]

/-- The holonomy of a model singular connection around a closed curve in the complement of the
link and the arc is a unit quaternion. -/
theorem IsSingularModel.norm_holonomyAround
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}
    (h : IsSingularModel Γ A) {c : ℝ → ℍ[ℝ]}
    (hc : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), c τ ∈ Γ.complement) : ‖holonomyAround A c‖ = 1 :=
  norm_holonomyAround_of_re_eq_zero fun τ hτ => h.re_alongCurve (hc τ hτ)

/-- A model singular connection of the Hopf link with its arc has holonomy `-1` around the small
circles that link the arc. -/
theorem IsSingularModel.holonomyAround_arcDisc {A : Form} (h : IsSingularModel greatHopf A) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      holonomyAround A (fun τ => arcDisc s r !₂[Real.cos τ, Real.sin τ]) = -1 := by
  obtain ⟨-, -, ε, hε, -, hδ⟩ := h
  refine ⟨min ε 1, lt_min hε one_pos, fun r hr hr₀ s hs => ?_⟩
  have hrε : r < ε := hr₀.trans_le (min_le_left _ _)
  have hr1 : r ≤ 1 := (hr₀.trans_le (min_le_right _ _)).le
  refine (hδ (arcDisc s r) (contDiff_stereoDisc _ _ _ r) fun y hy =>
    ⟨norm_arcDisc s r y, mem_thickening_iff.2 ⟨toQuaternion (greatArc s),
      Or.inr ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩, ?_⟩,
      arcDisc_notMem_singularSet hs hr hr1 (mem_closedBall_zero_iff.1 hy)⟩).2 s hs
    (arcDisc_zero s r) (linearIndependent_arcDisc s hr.ne')
  calc dist (arcDisc s r y) (toQuaternion (greatArc s))
      = ‖arcDisc s r y - toQuaternion (greatArc s)‖ := dist_eq_norm _ _
    _ ≤ r * ‖y‖ := norm_arcDisc_sub_le s hr.le y
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) hr.le
    _ < ε := by rwa [mul_one]

/-- A model singular connection of the Hopf link with its arc has holonomy of real part zero
around the small circles that link the first circle at its point `i`. -/
theorem IsSingularModel.re_holonomyAround_linkDisc {A : Form} (h : IsSingularModel greatHopf A) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      (holonomyAround A fun τ => linkDisc r !₂[Real.cos τ, Real.sin τ]).re = 0 := by
  obtain ⟨-, -, ε, hε, -, hδ⟩ := h
  refine ⟨min ε 1, lt_min hε one_pos, fun r hr hr₀ => ?_⟩
  have hrε : r < ε := hr₀.trans_le (min_le_left _ _)
  have hr1 : r ≤ 1 := (hr₀.trans_le (min_le_right _ _)).le
  refine (hδ (linkDisc r) (contDiff_stereoDisc _ _ _ r) fun y hy =>
    ⟨norm_linkDisc r y, mem_thickening_iff.2 ⟨imUnit 0,
      Or.inl ⟨0, Real.pi / 2, toQuaternion_greatCircle_zero_pi_div_two.symm⟩, ?_⟩,
      linkDisc_notMem_singularSet hr hr1 (mem_closedBall_zero_iff.1 hy)⟩).1 0 (Real.pi / 2)
    (linkDisc_zero r) (linearIndependent_linkDisc hr.ne')
  calc dist (linkDisc r y) (imUnit 0) = ‖linkDisc r y - imUnit 0‖ := dist_eq_norm _ _
    _ ≤ r * ‖y‖ := norm_linkDisc_sub_le hr.le y
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) hr.le
    _ < ε := by rwa [mul_one]

/-- A unit quaternion of real part zero has square `-1`. -/
theorem mul_self_eq_neg_one_of_re_eq_zero {q : ℍ[ℝ]} (h : q.re = 0) (hq : ‖q‖ = 1) :
    q * q = -1 := by
  have h1 : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one,
      Quaternion.coe_one]
  rw [Quaternion.star_eq_neg.2 h, mul_neg] at h1
  exact neg_eq_iff_eq_neg.1 h1

/-- A model singular connection of the Hopf link with its arc has holonomy of square `-1` around
the small circles that link the first circle at its point `i`: the holonomy is a unit quaternion
of real part zero, so it is conjugate to `i`. -/
theorem IsSingularModel.holonomyAround_linkDisc_mul_self {A : Form}
    (h : IsSingularModel greatHopf A) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      (holonomyAround A fun τ => linkDisc r !₂[Real.cos τ, Real.sin τ]) *
        (holonomyAround A fun τ => linkDisc r !₂[Real.cos τ, Real.sin τ]) = -1 := by
  obtain ⟨r₀, hr₀, hr⟩ := h.re_holonomyAround_linkDisc
  refine ⟨min r₀ 1, lt_min hr₀ one_pos, fun r hr0 hr1 => ?_⟩
  exact mul_self_eq_neg_one_of_re_eq_zero (hr r hr0 (hr1.trans_le (min_le_left _ _)))
    (h.norm_holonomyAround fun τ _ =>
      linkDisc_circle_mem_complement hr0 (hr1.trans_le (min_le_right _ _)).le τ)

/-- Each of the three imaginary components of a quaternion is at most its norm in absolute
value. -/
theorem abs_im_le_norm (w : ℍ[ℝ]) : |w.imI| ≤ ‖w‖ ∧ |w.imJ| ≤ ‖w‖ ∧ |w.imK| ≤ ‖w‖ := by
  have h : ‖w‖ ^ 2 = w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  refine ⟨abs_le.2 (abs_le_of_sq_le_sq' ?_ (norm_nonneg w)),
    abs_le.2 (abs_le_of_sq_le_sq' ?_ (norm_nonneg w)),
    abs_le.2 (abs_le_of_sq_le_sq' ?_ (norm_nonneg w))⟩ <;>
  nlinarith [sq_nonneg w.re, sq_nonneg w.imI, sq_nonneg w.imJ, sq_nonneg w.imK]

/-- On the velocity of a curve on the unit sphere, a connection form whose components are bounded
by `C` at the point of the curve takes a value of norm at most `3 C` times the speed. -/
theorem norm_alongCurve_le {A : Form} {c : ℝ → ℍ[ℝ]} {τ C : ℝ} (hc : ‖c τ‖ = 1)
    (hC : ∀ b, ‖A b (c τ)‖ ≤ C) : ‖alongCurve A c τ‖ ≤ 3 * (C * ‖deriv c τ‖) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hw : ‖star (c τ) * deriv c τ‖ = ‖deriv c τ‖ := by
    rw [norm_mul, norm_star, hc, one_mul]
  obtain ⟨h1, h2, h3⟩ := abs_im_le_norm (star (c τ) * deriv c τ)
  rw [hw] at h1 h2 h3
  have hb : ∀ (x : ℝ) (b : Fin 3), |x| ≤ ‖deriv c τ‖ → ‖x • A b (c τ)‖ ≤ C * ‖deriv c τ‖ := by
    intro x b hx
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hC b) hx (abs_nonneg x) hC0
  calc ‖alongCurve A c τ‖ ≤ ‖(star (c τ) * deriv c τ).imI • A 0 (c τ)‖ +
        ‖(star (c τ) * deriv c τ).imJ • A 1 (c τ)‖ +
        ‖(star (c τ) * deriv c τ).imK • A 2 (c τ)‖ := norm_add₃_le
    _ ≤ C * ‖deriv c τ‖ + C * ‖deriv c τ‖ + C * ‖deriv c τ‖ :=
        add_le_add (add_le_add (hb _ 0 h1) (hb _ 1 h2)) (hb _ 2 h3)
    _ = 3 * (C * ‖deriv c τ‖) := by ring

/-- A model singular connection of the Hopf link with its arc is not bounded on the complement of
the two circles and the arc: around a small circle that links the arc a bounded connection has
holonomy near `1`, and not `-1`. -/
theorem IsSingularModel.not_bounded {A : Form} (h : IsSingularModel greatHopf A) :
    ¬ ∃ C : ℝ, ∀ b, ∀ x ∈ greatHopf.complement, ‖A b x‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨r₀, hr₀, hr⟩ := h.holonomyAround_arcDisc
  have hpi := Real.pi_pos
  set C' : ℝ := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set r : ℝ := min (min (r₀ / 2) 1) (1 / (12 * Real.pi * C')) with hrdef
  have hr0 : 0 < r := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrr : r < r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hrC : r ≤ 1 / (12 * Real.pi * C') := min_le_right _ _
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhol := hr r hr0 hrr (1 / 2) hs
  have hL : ∀ τ ∈ Set.Icc 0 (2 * Real.pi),
      ‖alongCurve A (fun τ => arcDisc (1 / 2) r !₂[Real.cos τ, Real.sin τ]) τ‖ ≤
        3 * (C' * (2 * r)) := by
    intro τ _
    refine (norm_alongCurve_le (A := A)
      (c := fun τ => arcDisc (1 / 2) r !₂[Real.cos τ, Real.sin τ]) (τ := τ) (C := C')
      (norm_arcDisc _ _ _) fun b =>
      (hC b _ (arcDisc_circle_mem_complement hs hr0 hr1 τ)).trans (le_max_left _ _)).trans ?_
    have hd := norm_deriv_stereoDisc_circle_le (toQuaternion (greatArc (1 / 2))) (norm_imUnit 0)
      (norm_imUnit 2) hr0.le τ
    have hC'0 : 0 ≤ C' := zero_le_one.trans hC'1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hC'0) (by norm_num)
  have hb := norm_holonomyAround_sub_one_le hL
  rw [hhol] at hb
  have h2 : ‖(-1 : ℍ[ℝ]) - 1‖ = 2 := by
    have h : (-1 : ℍ[ℝ]) - 1 = ((-2 : ℝ) : ℍ[ℝ]) := by
      ext <;> simp
      norm_num
    rw [h, Quaternion.norm_coe]
    norm_num
  rw [h2] at hb
  have h3 : 3 * (C' * (2 * r)) * (2 * Real.pi) ≤ 1 := by
    have h4 : r * (12 * Real.pi * C') ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact hrC
    nlinarith
  have h5 : Real.exp (3 * (C' * (2 * r)) * (2 * Real.pi)) ≤ Real.exp 1 := Real.exp_le_exp.2 h3
  have h6 := Real.exp_one_lt_three
  linarith

end SingularInstanton
