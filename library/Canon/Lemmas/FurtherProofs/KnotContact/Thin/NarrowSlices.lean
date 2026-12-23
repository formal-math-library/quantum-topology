/-
Detours of the chords of a thin knot at a narrow slice.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Tame
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Chords at narrow slices

At a narrow slice all chords of a thin knot are shorter than at the slices next to it, and other
chords at these slices that lead from one end of a chord to the other are together longer.

## Main result

* `KnotContact.Thin.IsTame.eventually_eq_one`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε C : ℝ}

/-- A wave grows from a narrow slice to the next slices, at least as fast as its slopes say. -/
theorem IsWave.add_le {f : ℝ → ℝ} (hf : IsWave m f) (hm : 0 < m) (hd : Differentiable ℝ f)
    {L P : ℝ} (hC : 0 < C) (hf' : ∀ θ, |Real.sin (2 * m * θ)| ≤ C * |deriv f θ|)
    (h0 : Real.sin (2 * m * L) = 0) (h1 : Real.cos (2 * m * L) < 0) (hP : |P| ≤ Real.pi / (2 * m)) :
    f L + (1 - Real.cos (2 * m * P)) / (2 * m * C) ≤ f (L + P) := by
  have hm' : (0 : ℝ) < 2 * m := by positivity
  set φ : ℝ → ℝ := fun x => f (L + x) + Real.cos (2 * m * x) / (2 * m * C)
  have h2 (x : ℝ) : HasDerivAt φ (deriv f (L + x) - Real.sin (2 * m * x) / C) x := by
    have h3 := ((hd (L + x)).hasDerivAt.comp_const_add L x).add
      ((((hasDerivAt_id x).const_mul (2 * m : ℝ)).cos).div_const (2 * m * C))
    refine h3.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
    ring
  have h3 (x : ℝ) (hx : Real.sin (2 * m * x) ≠ 0) :
      0 ≤ (deriv f (L + x) - Real.sin (2 * m * x) / C) * Real.sin (2 * m * x) := by
    have h4 : Real.sin (2 * m * (L + x)) = -Real.sin (2 * m * x) := by
      have h5 : Real.cos (2 * m * L) = -1 := by
        have := Real.sin_sq_add_cos_sq (2 * m * L)
        rw [h0] at this
        nlinarith
      rw [mul_add, Real.sin_add, h0, h5]
      ring
    have h5 := hf.deriv_mul_neg (L + x) (h4 ▸ neg_ne_zero.2 hx)
    have h6 := hf' (L + x)
    rw [h4, abs_neg] at h6
    rw [h4, mul_neg, neg_neg_iff_pos] at h5
    have h7 : |Real.sin (2 * m * x)| * |Real.sin (2 * m * x)| ≤
        C * (deriv f (L + x) * Real.sin (2 * m * x)) := by
      rw [← abs_of_pos h5, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
    rw [abs_mul_abs_self] at h7
    have h8 : (deriv f (L + x) - Real.sin (2 * m * x) / C) * Real.sin (2 * m * x) =
        (C * (deriv f (L + x) * Real.sin (2 * m * x)) -
          Real.sin (2 * m * x) * Real.sin (2 * m * x)) / C := by
      field_simp
    rw [h8]
    exact div_nonneg (sub_nonneg.2 h7) hC.le
  obtain rfl | hP0 := eq_or_ne P 0
  · simp
  have h4 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (2 * m * (x * P)) * P := by
    have h5 : x * |P| < Real.pi / (2 * m) :=
      (mul_lt_of_lt_one_left (abs_pos.2 hP0) hx.2).trans_le hP
    have h6 : 0 < Real.sin (2 * m * (x * |P|)) * |P| := mul_pos (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hm' (mul_pos hx.1 (abs_pos.2 hP0))) ((lt_div_iff₀' hm').1 h5)) (abs_pos.2 hP0)
    obtain h7 | h7 := abs_choice P <;> simpa [h7] using h6
  have h5 (x : ℝ) : HasDerivAt (fun x => φ (x * P))
      ((deriv f (L + x * P) - Real.sin (2 * m * (x * P)) / C) * P) x :=
    HasDerivAt.comp (h₂ := φ) x (h2 (x * P)) (hasDerivAt_mul_const P)
  have h6 : MonotoneOn (fun x => φ (x * P)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ =>
      (h5 x).continuousAt.continuousWithinAt) (fun x _ =>
        (h5 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have h7 := h4 x hx
    have h8 : Real.sin (2 * m * (x * P)) ≠ 0 := left_ne_zero_of_mul h7.ne'
    rw [(h5 x).deriv]
    refine nonneg_of_mul_nonneg_left (b := Real.sin (2 * m * (x * P)) * P) ?_ h7
    nlinarith [mul_nonneg (h3 (x * P) h8) (sq_nonneg P)]
  have h7 := h6 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_mul, one_mul, add_zero, mul_zero, Real.cos_zero] at h7
  rw [sub_div]
  linarith

/-- Nearer than the next slices the waves do not return. -/
theorem cos_lt_one (hm : 0 < m) {P : ℝ} (hP : |P| ≤ Real.pi / (2 * m)) (hP0 : P ≠ 0) :
    Real.cos (2 * m * P) < 1 := by
  have hm' : (0 : ℝ) < 2 * m := by positivity
  have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ((le_div_iff₀' hm').1 hP)
    (mul_pos hm' (abs_pos.2 hP0))
  rwa [Real.cos_zero, ← abs_of_pos hm', ← abs_mul, Real.cos_abs] at h1

/-- The length of a short chord. -/
theorem dist_point (hε : 0 < ε) (i j : Fin n) (t : ℝ) : dist (point r z ε i t) (point r z ε j t) =
    ε * √((r i t - r j t) ^ 2 + (z i t - z j t) ^ 2) := by
  rw [dist_eq_norm, point_sub_point, norm_eq_sqrt_real_inner, cyl, inner_vec]
  have h1 := Real.sin_sq_add_cos_sq t
  rw [← Real.sqrt_sq hε.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le]
  congr 1
  linear_combination (ε * (r i t - r j t)) ^ 2 * h1

/-- The length of a long chord. -/
theorem dist_point_add_pi (i j : Fin n) (t : ℝ) :
    dist (point r z ε i t) (point r z ε j (t + Real.pi)) =
      √((2 + ε * (r i t + r j (t + Real.pi))) ^ 2 + (ε * (z j (t + Real.pi) - z i t)) ^ 2) := by
  rw [dist_comm, dist_eq_norm, point_add_pi_sub_point, norm_eq_sqrt_real_inner, cyl, inner_vec]
  have h1 := Real.sin_sq_add_cos_sq t
  congr 1
  linear_combination (2 + ε * r i t + ε * r j (t + Real.pi)) ^ 2 * h1

/-- Points of the plane that differ in height are farther apart than their first coordinates. -/
theorem exists_gap_le_sqrt (hC : 0 < C) : ∃ g > 0, ∀ a b : ℝ, |a| ≤ 2 * C → 1 ≤ C * |b| →
    g + |a| ≤ √(a ^ 2 + b ^ 2) := by
  refine ⟨min 1 (1 / (C ^ 2 * (1 + 4 * C))), by positivity, fun a b ha hb =>
    Real.le_sqrt_of_sq_le ?_⟩
  set g := min 1 (1 / (C ^ 2 * (1 + 4 * C)))
  have hg0 : 0 < g := by positivity
  have h1 : g * (C ^ 2 * (1 + 4 * C)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h2 : g * (1 + 4 * C) ≤ b ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hC)
    have := one_le_pow₀ hb (n := 2)
    rw [mul_pow, sq_abs] at this
    linarith
  have h3 : g * g ≤ g := mul_le_of_le_one_right hg0.le (min_le_left _ _)
  rw [← sq_abs a]
  nlinarith [mul_le_mul_of_nonneg_left ha hg0.le]

/-- Short chords are short. -/
theorem IsSteep.dist_point_lt (h : IsSteep m C ρ r z) (hε : 0 < ε) (hεC : ε * C ≤ 1 / 8)
    (i j : Fin n) (t : ℝ) :
    dist (point r z ε i t) (point r z ε j t) < 1 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.abs_le i t).1
  have h1 : |r i t - r j t| ≤ 2 * C := by
    linarith [abs_sub (r i t) (r j t), (h.abs_le i t).1, (h.abs_le j t).1]
  have h2 : |z i t - z j t| ≤ 2 * C := by
    linarith [abs_sub (z i t) (z j t), (h.abs_le i t).2, (h.abs_le j t).2]
  have h3 : √((r i t - r j t) ^ 2 + (z i t - z j t) ^ 2) ≤ 4 * C := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith [sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2, sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2,
      sq_nonneg C]
  rw [dist_point hε]
  linarith [mul_le_mul_of_nonneg_left h3 hε.le]

/-- At a narrow slice the short chords are shorter than nearby. -/
theorem IsSteep.dist_point_lt_add (h : IsSteep m C ρ r z) (hε : 0 < ε) {i j : Fin n} {L P : ℝ}
    (hm : 0 < m) (h0 : Real.sin (2 * m * L) = 0) (h1 : Real.cos (2 * m * L) < 0)
    (hP : |P| ≤ Real.pi / (2 * m)) (hP0 : P ≠ 0) (hij : i ≠ j) :
    dist (point r z ε i L) (point r z ε j L) <
      dist (point r z ε i (L + P)) (point r z ε j (L + P)) := by
  have hr (i) := (h.contDiff_r i).differentiable (by simp)
  have hz (i) := (h.contDiff_z i).differentiable (by simp)
  have hC := (abs_pos.2 (h.pos i 0).ne').trans_le (h.abs_le i 0).1
  have h2 := (h.distance i j hij).add_le hm (by fun_prop) hC (h.le_deriv_distance i j · hij) h0 h1
    hP
  rw [dist_point hε, dist_point hε]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ((lt_add_of_pos_right _
    (div_pos (sub_pos.2 (cos_lt_one hm hP hP0)) (by positivity))).trans_le h2)) hε

section

variable {L P : ℝ} (h : IsTame m C ρ r z) (hε : 0 < ε) (i j l : Fin n) (t : ℝ)
include h hε

/-- The length of a long chord, up to smaller terms. -/
private theorem dist_point_add_pi_mem :
    dist (point r z ε i t) (point r z ε j (t + Real.pi)) ∈
      Icc (2 + ε * (r i t + r j (t + Real.pi)))
        (2 + ε * (r i t + r j (t + Real.pi)) + ε ^ 2 * C ^ 2) := by
  have h1 : 0 ≤ ε * (r i t + r j (t + Real.pi)) :=
    mul_nonneg hε.le (add_nonneg (h.pos _ _).le (h.pos _ _).le)
  rw [dist_point_add_pi]
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · have h2 : |z j (t + Real.pi) - z i t| ≤ 2 * C := by
      linarith [abs_sub (z j (t + Real.pi)) (z i t), (h.abs_le i t).2, (h.abs_le j (t + Real.pi)).2]
    have h3 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ε),
      mul_nonneg h1 (mul_nonneg (sq_nonneg ε) (sq_nonneg C)), sq_nonneg (ε ^ 2 * C ^ 2)]

omit hε in
/-- At a narrow slice the widths are smaller than nearby. -/
private theorem width_add_le (hm : 0 < m) (h0 : Real.sin (2 * m * L) = 0)
    (h1 : Real.cos (2 * m * L) < 0) (hP : |P| ≤ Real.pi / (2 * m)) :
    r i L + r j (L + Real.pi) + (1 - Real.cos (2 * m * P)) / (2 * m * C) ≤
      r i (L + P) + r j (L + P + Real.pi) :=
  (h.width i j).add_le hm (((h.contDiff_r i).differentiable (by simp)).add
    (((h.contDiff_r j).differentiable (by simp)).comp (differentiable_id.add_const _)))
    ((abs_pos.2 (h.pos i 0).ne').trans_le (h.abs_le i 0).1) (h.le_deriv_width i j) h0 h1 hP

/-- The same for strands that may be equal. -/
theorem dist_point_le_add (hm : 0 < m) (h0 : Real.sin (2 * m * L) = 0)
    (h1 : Real.cos (2 * m * L) < 0) (hP : |P| ≤ Real.pi / (2 * m)) :
    dist (point r z ε i L) (point r z ε j L) ≤
      dist (point r z ε i (L + P)) (point r z ε j (L + P)) := by
  obtain rfl | hij := eq_or_ne i j
  · simp
  obtain rfl | hP0 := eq_or_ne P 0
  · rw [add_zero]
  exact (h.toIsSteep.dist_point_lt_add hε hm h0 h1 hP hP0 hij).le

/-- At a narrow slice long chords are hardly longer than nearby. -/
private theorem dist_point_add_pi_le_add (hm : 0 < m) (h0 : Real.sin (2 * m * L) = 0)
    (h1 : Real.cos (2 * m * L) < 0) (hP : |P| ≤ Real.pi / (2 * m)) :
    dist (point r z ε i L) (point r z ε j (L + Real.pi)) +
        ε * ((1 - Real.cos (2 * m * P)) / (2 * m * C)) ≤
      dist (point r z ε i (L + P)) (point r z ε j (L + P + Real.pi)) + ε ^ 2 * C ^ 2 := by
  linarith [(dist_point_add_pi_mem h hε i j L).2, (dist_point_add_pi_mem h hε i j (L + P)).1,
    mul_le_mul_of_nonneg_left (width_add_le h i j hm h0 h1 hP) hε.le]

/-- Detours of long chords. -/
private theorem dist_add_gap_le {g : ℝ}
    (hg : g + |r i t - r j t| ≤ √((r i t - r j t) ^ 2 + (z i t - z j t) ^ 2)) :
    ε * g + dist (point r z ε i t) (point r z ε l (t + Real.pi)) ≤
      dist (point r z ε i t) (point r z ε j t) +
        dist (point r z ε j t) (point r z ε l (t + Real.pi)) + ε ^ 2 * C ^ 2 := by
  rw [dist_point hε]
  linarith [(dist_point_add_pi_mem h hε i l t).2, (dist_point_add_pi_mem h hε j l t).1,
    mul_le_mul_of_nonneg_left hg hε.le,
    mul_le_mul_of_nonneg_left (le_abs_self (r i t - r j t)) hε.le]

/-- Detours of short chords. -/
private theorem dist_lt_add (h0 : Real.sin (2 * m * t) = 0) (hij : i ≠ j) (hjl : j ≠ l)
    (hli : l ≠ i) : dist (point r z ε i t) (point r z ε l t) <
      dist (point r z ε i t) (point r z ε j t) + dist (point r z ε j t) (point r z ε l t) := by
  refine (dist_triangle _ _ _).lt_of_ne fun e => ?_
  obtain ⟨s, -, hs⟩ := dist_add_dist_eq_iff.1 e.symm
  have h1 : point r z ε j t - point r z ε i t = s • (point r z ε l t - point r z ε i t) := by
    rw [← hs, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
  rw [point_sub_point] at h1
  have h2 := mul_eq_of_cyl_eq_smul h1 ((point_sub_point r z ε i l t).symm.trans (one_smul ℝ _).symm)
  exact (h.general t h0).line i j l hij hjl hli
    (mul_left_cancel₀ (pow_ne_zero 2 hε.ne') (by linear_combination h2))

end

/-- The place on the strand `i` at the angle `t`, after `a` half turns. -/
private def place (r z : Fin n → ℝ → ℝ) (ε : ℝ) (i : Fin n) (a : ℤ) (t : ℝ) : Space :=
  point r z ε i (t + a * Real.pi)

section

variable {L P : ℝ} {i : Fin n} {a b c : ℤ}

/-- An even number of half turns leads to another strand. -/
private theorem exists_place_eq (h : IsConfLoop ρ r z) (ε : ℝ) (i : Fin n) (hab : Even (b - a)) :
    ∃ j, ∀ t, place r z ε i b t = point r z ε j (t + a * Real.pi) := by
  obtain ⟨q, hq⟩ := hab
  refine ⟨(ρ ^ q) i, fun t => ?_⟩
  rw [← point_add h, place]
  congr 1
  rw [← sub_add_cancel b a, hq]
  push_cast
  ring

/-- An odd number of half turns leads to a strand on the other side of the axis. -/
private theorem exists_place_eq_add_pi (h : IsConfLoop ρ r z) (ε : ℝ) (i : Fin n)
    (hab : ¬Even (b - a)) :
    ∃ j, ∀ t, place r z ε i b t = point r z ε j (t + a * Real.pi + Real.pi) := by
  obtain ⟨j, hj⟩ := exists_place_eq h ε i (a := a + 1) (b := b) (by
    rw [← sub_sub, Int.even_sub_one]
    exact hab)
  refine ⟨j, fun t => (hj t).trans (congrArg _ ?_)⟩
  push_cast
  ring

/-- Half turns take slices to slices. -/
theorem slice_add (L : ℝ) (a : ℤ) :
    Real.sin (2 * m * (L + a * Real.pi)) = Real.sin (2 * m * L) ∧
      Real.cos (2 * m * (L + a * Real.pi)) = Real.cos (2 * m * L) := by
  have h2 : 2 * m * (L + a * Real.pi) = 2 * m * L + (m * a : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h2, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

variable (h : IsTame m C ρ r z) (hε : 0 < ε)
include h hε

/-- Strands that differ once differ always. -/
private theorem place_ne (hab : Even (b - a)) {t : ℝ} (ht : place r z ε i a t ≠ place r z ε i b t)
    (t' : ℝ) : place r z ε i a t' ≠ place r z ε i b t' := by
  obtain ⟨j, hj⟩ := exists_place_eq h.toIsConfLoop ε i hab
  rw [hj, place] at ht ⊢
  intro e
  obtain ⟨⟨h1, h2⟩, -⟩ := eq_of_point_eq h.toIsConfLoop hε e
  rw [h.inj _ _ _ h1 h2] at ht
  exact ht rfl

/-- Detours of long chords. -/
private theorem dist_place_add_gap_le {g : ℝ}
    (hg : ∀ a b : ℝ, |a| ≤ 2 * C → 1 ≤ C * |b| → g + |a| ≤ √(a ^ 2 + b ^ 2))
    (h0 : Real.sin (2 * m * L) = 0) (hab : Even (b - a)) (hac : ¬Even (c - a))
    (hne : place r z ε i a L ≠ place r z ε i b L) :
    ε * g + dist (place r z ε i a L) (place r z ε i c L) ≤
      dist (place r z ε i a L) (place r z ε i b L) +
        dist (place r z ε i b L) (place r z ε i c L) + ε ^ 2 * C ^ 2 := by
  obtain ⟨j, hj⟩ := exists_place_eq h.toIsConfLoop ε i hab
  obtain ⟨l, hl⟩ := exists_place_eq_add_pi h.toIsConfLoop ε i hac
  rw [hj, place] at hne
  rw [hj, hl, place]
  refine dist_add_gap_le h hε i j l _ (hg _ _ ?_ (h.le_height i j _ (fun e => hne (by rw [e]))
    ((slice_add L a).1.trans h0)))
  exact (abs_sub _ _).trans (by linarith [(h.abs_le i (L + a * Real.pi)).1,
    (h.abs_le j (L + a * Real.pi)).1])

/-- Detours of short chords. -/
private theorem dist_place_lt_add (h0 : Real.sin (2 * m * L) = 0) (hab : Even (b - a))
    (hac : Even (c - a))
    (hne : place r z ε i a L ≠ place r z ε i b L) (hne' : place r z ε i b L ≠ place r z ε i c L)
    (hne'' : place r z ε i c L ≠ place r z ε i a L) :
    dist (place r z ε i a L) (place r z ε i c L) <
      dist (place r z ε i a L) (place r z ε i b L) +
        dist (place r z ε i b L) (place r z ε i c L) := by
  obtain ⟨j, hj⟩ := exists_place_eq h.toIsConfLoop ε i hab
  obtain ⟨l, hl⟩ := exists_place_eq h.toIsConfLoop ε i hac
  rw [hj, place] at hne
  rw [hj, hl] at hne'
  rw [hl, place] at hne''
  rw [hj, hl, place]
  exact dist_lt_add h hε i j l _ ((slice_add L a).1.trans h0) (fun e => hne (by rw [e]))
    (fun e => hne' (by rw [e])) fun e => hne'' (by rw [e])

/-- Chords at a narrow slice are shorter than those at the next slices. -/
private theorem dist_place_lt_of_ne (hm : 0 < m) (hεC' : ε * C ^ 2 * (m * C) < 1)
    (h0 : Real.sin (2 * m * L) = 0) (h1 : Real.cos (2 * m * L) < 0)
    (hP : |P| ≤ Real.pi / (2 * m)) (hP0 : P ≠ 0) (hP' : Real.sin (2 * m * (L + P)) = 0)
    (hne : place r z ε i a L ≠ place r z ε i b L) :
    dist (place r z ε i a L) (place r z ε i b L) <
      dist (place r z ε i a (L + P)) (place r z ε i b (L + P)) := by
  have h2 := (slice_add L a).1.trans h0
  have h3 := (slice_add L a).2.trans_lt h1
  have h4 : L + P + a * Real.pi = L + a * Real.pi + P := by ring
  by_cases hab : Even (b - a)
  · obtain ⟨j, hj⟩ := exists_place_eq h.toIsConfLoop ε i hab
    rw [hj, place] at hne
    rw [hj, hj, place, place, h4]
    exact h.toIsSteep.dist_point_lt_add hε hm h2 h3 hP hP0 fun e => hne (by rw [e])
  · obtain ⟨j, hj⟩ := exists_place_eq_add_pi h.toIsConfLoop ε i hab
    have hC : 0 < C := (abs_pos.2 (h.pos i 0).ne').trans_le (h.abs_le i 0).1
    have h5 : Real.cos (2 * m * P) = -1 := by
      rw [mul_add, Real.sin_add, h0, zero_mul, zero_add, mul_eq_zero, or_iff_right h1.ne] at hP'
      have h6 := Real.sin_sq_add_cos_sq (2 * m * P)
      rw [hP', sq, zero_mul, zero_add, sq_eq_one_iff] at h6
      exact h6.resolve_left (cos_lt_one hm hP hP0).ne
    have h6 := dist_point_add_pi_le_add h hε i j hm h2 h3 hP
    have h7 : ε * C ^ 2 < (1 - -1) / (2 * m * C) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    rw [h5] at h6
    rw [hj, hj, place, place, h4]
    linarith [mul_lt_mul_of_pos_left h7 hε]

variable (hεC : ε * C ≤ 1 / 8)
include hεC

/-- Short chords are short. -/
private theorem dist_place_lt (hab : Even (b - a)) (t : ℝ) :
    dist (place r z ε i a t) (place r z ε i b t) < 1 := by
  obtain ⟨j, hj⟩ := exists_place_eq h.toIsConfLoop ε i hab
  rw [hj]
  exact h.toIsSteep.dist_point_lt hε hεC _ _ _

/-- Long chords are about as long as the diameter. -/
private theorem dist_place_mem (hab : ¬Even (b - a)) (t : ℝ) :
    dist (place r z ε i a t) (place r z ε i b t) ∈ Icc 2 3 := by
  obtain ⟨j, hj⟩ := exists_place_eq_add_pi h.toIsConfLoop ε i hab
  rw [hj, place]
  have h1 := dist_point_add_pi_mem h hε i j (t + a * Real.pi)
  have h2 := mul_nonneg hε.le (add_nonneg (h.pos i (t + a * Real.pi)).le
    (h.pos j (t + a * Real.pi + Real.pi)).le)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add
    ((le_abs_self _).trans (h.abs_le i (t + a * Real.pi)).1)
    ((le_abs_self _).trans (h.abs_le j (t + a * Real.pi + Real.pi)).1)) hε.le
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.abs_le i 0).1
  exact ⟨by linarith [h1.1], h1.2.trans (by nlinarith [h3])⟩

/-- Chords at a narrow slice and near it. -/
private theorem dist_place_le (hm : 0 < m) (h0 : Real.sin (2 * m * L) = 0)
    (h1 : Real.cos (2 * m * L) < 0) (hP : |P| ≤ Real.pi / (2 * m)) (a b : ℤ) :
    (Even (b - a) → dist (place r z ε i a L) (place r z ε i b L) ≤
      dist (place r z ε i a (L + P)) (place r z ε i b (L + P))) ∧
    dist (place r z ε i a L) (place r z ε i b L) ≤
      (1 + ε ^ 2 * C ^ 2) * dist (place r z ε i a (L + P)) (place r z ε i b (L + P)) := by
  have h2 := (slice_add L a).1.trans h0
  have h3 := (slice_add L a).2.trans_lt h1
  have h4 : L + P + a * Real.pi = L + a * Real.pi + P := by ring
  by_cases hab : Even (b - a)
  · obtain ⟨j, hj⟩ := exists_place_eq h.toIsConfLoop ε i hab
    have h5 : dist (place r z ε i a L) (place r z ε i b L) ≤
        dist (place r z ε i a (L + P)) (place r z ε i b (L + P)) := by
      rw [hj, hj, place, place, h4]
      exact dist_point_le_add h hε i j hm h2 h3 hP
    exact ⟨fun _ => h5, h5.trans (le_mul_of_one_le_left dist_nonneg
      (le_add_of_nonneg_right (by positivity)))⟩
  · refine ⟨fun h => absurd h hab, ?_⟩
    have h6 := (dist_place_mem h hε hεC (i := i) hab (L + P)).1
    obtain ⟨j, hj⟩ := exists_place_eq_add_pi h.toIsConfLoop ε i hab
    have h5 := dist_point_add_pi_le_add h hε i j hm h2 h3 hP
    have h7 : 0 ≤ ε * ((1 - Real.cos (2 * m * P)) / (2 * m * C)) := by
      have hC : 0 ≤ C := (abs_nonneg _).trans (h.abs_le i 0).1
      exact mul_nonneg hε.le (div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (by positivity))
    rw [← h4, ← hj, ← hj] at h5
    change dist (place r z ε i a L) _ + _ ≤ dist (place r z ε i a (L + P)) _ + _ at h5
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg C)]

end

/-- The length of a polygon. -/
theorem dist_le_sum {X : Type*} [PseudoMetricSpace X] {k : ℕ} (p : Fin (k + 1) → X) :
    dist (p 0) (p (Fin.last k)) ≤ ∑ i : Fin k, dist (p i.castSucc) (p i.succ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact (dist_triangle _ (p (Fin.last k).castSucc) _).trans
      (add_le_add_left (ih fun i => p i.castSucc) _)

/-- **Detours of the chords at a narrow slice.**  Chords at the slice `L`, and at the next slices
`L + P j`, that lead from one end of a chord at the slice `L` to the other end are together longer
than this chord. -/
theorem IsTame.eventually_eq_one (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (i : Fin n) (L : ℝ), Real.sin (2 * m * L) = 0 → Real.cos (2 * m * L) < 0 →
      ∀ (k : ℕ) (P : Fin k → ℝ) (l : Fin (k + 1) → ℤ),
      (∀ j, |P j| ≤ Real.pi / (2 * m) ∧ Real.sin (2 * m * (L + P j)) = 0) →
      (∀ j, point r z ε i (L + P j + l j.castSucc * Real.pi) ≠
        point r z ε i (L + P j + l j.succ * Real.pi)) →
      point r z ε i (L + l 0 * Real.pi) ≠ point r z ε i (L + l (Fin.last k) * Real.pi) →
      ∑ j, dist (point r z ε i (L + P j + l j.castSucc * Real.pi))
          (point r z ε i (L + P j + l j.succ * Real.pi)) ≤
        dist (point r z ε i (L + l 0 * Real.pi)) (point r z ε i (L + l (Fin.last k) * Real.pi)) →
          k = 1 ∧ ∀ j, P j = 0 := by
  obtain hC | hC := le_or_gt C 0
  · exact .of_forall fun ε ρ r z h i => absurd
      ((abs_pos.2 (h.pos i 0).ne').trans_le (h.abs_le i 0).1) hC.not_gt
  obtain ⟨g, hg0, hg⟩ := exists_gap_le_sqrt hC
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / (8 * C) by positivity),
    Ioo_mem_nhdsGT (show 0 < g / (4 * C ^ 2) by positivity),
    Ioo_mem_nhdsGT (show 0 < 1 / (C ^ 2 * (m * C)) by positivity)] with ε hε hε' hε'' ρ r z h i L h0
      h1 k P l hP hne hne' hsum
  replace hne (j) : place r z ε i (l j.castSucc) (L + P j) ≠ place r z ε i (l j.succ) (L + P j) :=
    hne j
  replace hne' : place r z ε i (l 0) L ≠ place r z ε i (l (Fin.last k)) L := hne'
  replace hsum : ∑ j, dist (place r z ε i (l j.castSucc) (L + P j))
      (place r z ε i (l j.succ) (L + P j)) ≤
        dist (place r z ε i (l 0) L) (place r z ε i (l (Fin.last k)) L) := hsum
  have hεC : ε * C ≤ 1 / 8 := by
    have := (lt_div_iff₀ (by positivity)).1 hε.2
    linarith
  have hεg : 4 * ε * C ^ 2 < g := by
    have := (lt_div_iff₀ (by positivity)).1 hε'.2
    linarith
  have hεC' : ε * C ^ 2 * (m * C) < 1 := by
    have := (lt_div_iff₀ (by positivity)).1 hε''.2
    linarith
  have hle (j) := dist_place_le h hε.1 hεC hm h0 h1 (hP j).1 (i := i) (l j.castSucc) (l j.succ)
  obtain _ | _ | k := k
  · exact absurd rfl hne'
  · refine ⟨rfl, fun j => by_contra fun hP0 => hsum.not_gt ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [Fin.sum_univ_one]
    exact dist_place_lt_of_ne h hε.1 hm hεC' h0 h1 (hP 0).1 hP0 (hP 0).2 hne'
  exfalso
  set p : Fin (k + 3) → Space := fun j => place r z ε i (l j) L
  by_cases hev : Even (l (Fin.last (k + 2)) - l 0)
  · -- short chords
    have h2 (j : Fin (k + 2)) : Even (l j.succ - l j.castSucc) := by
      by_contra h3
      have h4 := (dist_place_mem h hε.1 hεC (i := i) h3 (L + P j)).1
      have h5 := dist_place_lt h hε.1 hεC (i := i) hev L
      have h6 := Finset.single_le_sum (f := fun j => dist (place r z ε i (l j.castSucc) (L + P j))
        (place r z ε i (l j.succ) (L + P j))) (fun _ _ => dist_nonneg) (Finset.mem_univ j)
      linarith
    have h3 : ∑ j : Fin (k + 2), dist (p j.castSucc) (p j.succ) ≤ dist (p 0) (p (Fin.last _)) :=
      (Finset.sum_le_sum fun j _ => (hle j).1 (h2 j)).trans hsum
    have h4 (j : Fin (k + 2)) : p j.castSucc ≠ p j.succ := place_ne h hε.1 (h2 j) (hne j) L
    rw [Fin.sum_univ_succ] at h3
    by_cases h5 : p (Fin.succ 0) = p (Fin.last _)
    · have h6 := Finset.single_le_sum (f := fun j : Fin (k + 1) =>
        dist (p j.succ.castSucc) (p j.succ.succ)) (fun _ _ => dist_nonneg) (Finset.mem_univ 0)
      have h7 := dist_pos.2 (h4 (Fin.succ 0))
      rw [← h5] at h3
      exact absurd (h7.trans_le h6) (not_lt.2 ((add_le_iff_nonpos_right _).1 h3))
    · have h6 := dist_place_lt_add h hε.1 h0 (h2 0) hev (h4 0) h5 hne'.symm
      have h7 := dist_le_sum fun j : Fin (k + 2) => p j.succ
      exact (h6.trans_le (add_le_add_right h7 _)).not_ge h3
  · -- a long chord
    have h2 := (dist_place_mem h hε.1 hεC (i := i) hev L).2
    have h3 : ∑ j : Fin (k + 2), dist (p j.castSucc) (p j.succ) ≤
        dist (p 0) (p (Fin.last _)) + 3 * (ε ^ 2 * C ^ 2) := by
      refine (Finset.sum_le_sum fun j _ => (hle j).2).trans ?_
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (hsum.trans h2) (mul_nonneg (sq_nonneg ε) (sq_nonneg C))]
    have hεg' := mul_lt_mul_of_pos_left hεg hε.1
    obtain h5 | h5 := em (Even (l (Fin.succ 0) - l 0))
    · rw [Fin.sum_univ_succ] at h3
      have h6 : ε * g + dist (p 0) (p (Fin.last _)) ≤ dist (p (Fin.castSucc 0)) (p (Fin.succ 0)) +
          dist (p (Fin.succ 0)) (p (Fin.last _)) + ε ^ 2 * C ^ 2 :=
        dist_place_add_gap_le h hε.1 hg h0 h5 hev (place_ne h hε.1 h5 (hne 0) L)
      have h7 : dist (p (Fin.succ 0)) (p (Fin.last _)) ≤
          ∑ j : Fin (k + 1), dist (p j.succ.castSucc) (p j.succ.succ) :=
        dist_le_sum fun j : Fin (k + 2) => p j.succ
      linarith
    · have h4 : Even (l (Fin.last (k + 1)).castSucc - l (Fin.last (k + 2))) := by
        by_contra h6
        have h7 := (dist_place_mem h hε.1 hεC (i := i) h5 (L + P 0)).1
        have h8 := (dist_place_mem h hε.1 hεC (i := i) h6 (L + P (Fin.last _))).1
        rw [Fin.sum_univ_succ] at hsum
        have h9 := Finset.single_le_sum (f := fun j : Fin (k + 1) =>
          dist (place r z ε i (l j.succ.castSucc) (L + P j.succ))
            (place r z ε i (l j.succ.succ) (L + P j.succ))) (fun _ _ => dist_nonneg)
            (Finset.mem_univ (Fin.last k))
        rw [dist_comm] at h8
        have h10 := h8.trans h9
        have h11 := (add_le_add h7 h10).trans (hsum.trans h2)
        norm_num at h11
      rw [Fin.sum_univ_castSucc] at h3
      have h6 : ε * g + dist (p (Fin.last _)) (p 0) ≤
          dist (p (Fin.last (k + 1)).succ) (p (Fin.last (k + 1)).castSucc) +
            dist (p (Fin.last (k + 1)).castSucc) (p 0) + ε ^ 2 * C ^ 2 :=
        dist_place_add_gap_le h hε.1 hg h0 h4 (by rwa [← even_neg, neg_sub])
          (place_ne h hε.1 h4 (hne (Fin.last _)).symm L)
      have h7 : dist (p 0) (p (Fin.last (k + 1)).castSucc) ≤
          ∑ j : Fin (k + 1), dist (p j.castSucc.castSucc) (p j.castSucc.succ) :=
        dist_le_sum fun j : Fin (k + 2) => p j.castSucc
      rw [dist_comm _ (p 0), dist_comm _ (p 0), dist_comm (p (Fin.succ _))] at h6
      linarith

end KnotContact.Thin
