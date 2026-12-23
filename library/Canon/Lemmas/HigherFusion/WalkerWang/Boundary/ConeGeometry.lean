/-
The geometry of the cones along the boundary of the half space.
-/
import Canon.HigherFusion.WalkerWang.Sector
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Cones along the boundary

A cone is kept into itself when it is pushed along its middle direction, two cones with one apex
and arcs that do not meet are disjoint, every finite set of sites lies over some cone, and no
cone contains the far part of a line in the forbidden direction.

## Main results

* `HigherFusion.WalkerWang.Cone.sites_push_subset`
* `HigherFusion.WalkerWang.Cone.disjoint_sites_of_finish_le_start`
* `HigherFusion.WalkerWang.Cone.exists_subset_sites`
* `HigherFusion.WalkerWang.Cone.exists_axisSite_notMem`
-/

open Quantum.Lattice

namespace HigherFusion.WalkerWang

/-- The cubic edge along the first axis at the point `(n, 0, 0)`. -/
abbrev axisSite (n : ℕ) : Site := Sum.inl (Sum.inl (((n : ℤ), 0, 0), 0))

namespace Cone

variable {θ₀ : ℝ}

/-- Pushed along its middle direction a cone lies within itself. -/
theorem sites_push_subset (C : Cone θ₀) {t : ℝ} (ht : 0 ≤ t) :
    (C.push t).sites ⊆ C.sites := by
  rintro s ⟨u, ⟨hu₁, hu₂⟩, r, hr, hx, hy⟩
  change C.start < u at hu₁
  change u < C.finish at hu₂
  set m : ℝ := (C.start + C.finish) / 2 with hm
  set α : ℝ := (C.finish - C.start) / 2 with hα
  have hpi := Real.pi_pos
  have hαπ : α < Real.pi := by linarith [C.lt_start, C.finish_lt]
  have hα0 : 0 < α := by linarith [C.start_lt_finish]
  set φ : ℝ := u - m with hφ
  have hφα : |φ| < α := abs_lt.2 ⟨by linarith, by linarith⟩
  have hc : Real.cos α < Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hαπ.le hφα
  set z : ℂ := ⟨r * Real.cos φ + t, r * Real.sin φ⟩ with hz
  have hsq := Real.sin_sq_add_cos_sq φ
  have he : (r * Real.cos φ + t) ^ 2 + (r * Real.sin φ) ^ 2 =
      r ^ 2 + 2 * (r * t * Real.cos φ) + t ^ 2 := by linear_combination r ^ 2 * hsq
  have hup : ‖z‖ ≤ r + t := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    refine (Real.sqrt_le_left (by linarith)).2 ?_
    change (r * Real.cos φ + t) ^ 2 + (r * Real.sin φ) ^ 2 ≤ _
    rw [he]
    nlinarith [mul_le_of_le_one_right (mul_nonneg hr.le ht) (Real.cos_le_one φ)]
  have hlow : r - t ≤ ‖z‖ := by
    rcases le_or_gt r t with h | h
    · linarith [norm_nonneg z]
    · rw [Complex.norm_eq_sqrt_sq_add_sq]
      refine Real.le_sqrt_of_sq_le ?_
      change _ ≤ (r * Real.cos φ + t) ^ 2 + (r * Real.sin φ) ^ 2
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) (mul_nonneg hr.le ht)]
  have hre : Real.cos α * ‖z‖ < r * Real.cos φ + t := by
    have h₁ : r * Real.cos α < r * Real.cos φ := mul_lt_mul_of_pos_left hc hr
    rcases le_or_gt 0 (Real.cos α) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hup h,
        mul_le_of_le_one_left ht (Real.cos_le_one α)]
    · nlinarith [mul_le_mul_of_nonpos_left hlow h.le,
        mul_le_mul_of_nonneg_right (Real.neg_one_le_cos α) ht]
  have hz0 : z ≠ 0 := by
    intro h
    have : z.re = 0 := by rw [h]; rfl
    rw [h, norm_zero, mul_zero] at hre
    simp only [hz] at this
    linarith
  have harg : |z.arg| < α := by
    by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (Complex.abs_arg_le_pi z) (not_lt.1 h)
    rw [Real.cos_abs, Complex.cos_arg hz0, div_le_iff₀ (norm_pos_iff.2 hz0)] at this
    linarith [show z.re = r * Real.cos φ + t from rfl]
  have hcos : ‖z‖ * Real.cos z.arg = r * Real.cos φ + t := by
    rw [Complex.cos_arg hz0, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
  have hsin : ‖z‖ * Real.sin z.arg = r * Real.sin φ := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 harg
  refine ⟨m + z.arg, ⟨by linarith, by linarith⟩, ‖z‖, norm_pos_iff.2 hz0, ?_, ?_⟩
  · rw [hx, show u = m + φ by rw [hφ]; ring, Real.cos_add, Real.cos_add]
    simp only [push, ← hm]
    linear_combination (- Real.cos m) * hcos + Real.sin m * hsin
  · rw [hy, show u = m + φ by rw [hφ]; ring, Real.sin_add, Real.sin_add]
    simp only [push, ← hm]
    linear_combination (- Real.sin m) * hcos - Real.cos m * hsin

/-- Two cones with one apex, of which the first ends before the second begins, are disjoint. -/
theorem disjoint_sites_of_finish_le_start (C C' : Cone θ₀) (h : C.apex = C'.apex)
    (h' : C'.finish ≤ C.start) : Disjoint C.sites C'.sites := by
  rw [Set.disjoint_left]
  rintro s ⟨t, ht, r, hr, hx, hy⟩ ⟨t', ht', r', hr', hx', hy'⟩
  rw [h] at hx hy
  have h₁ : r * Real.cos t = r' * Real.cos t' := by linarith
  have h₂ : r * Real.sin t = r' * Real.sin t' := by linarith
  have hrr : r = r' := by
    have : r ^ 2 = r' ^ 2 := by
      linear_combination (r * Real.cos t + r' * Real.cos t') * h₁ +
        (r * Real.sin t + r' * Real.sin t') * h₂ - r ^ 2 * Real.sin_sq_add_cos_sq t +
        r' ^ 2 * Real.sin_sq_add_cos_sq t'
    exact (sq_eq_sq₀ hr.le hr'.le).1 this
  subst hrr
  have ha : (t : Real.Angle) = t' := Real.Angle.cos_sin_inj
    (mul_left_cancel₀ hr.ne' h₁) (mul_left_cancel₀ hr.ne' h₂)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  have hlo := ht.1
  have hhi := ht.2
  have hlo' := ht'.1
  have hhi' := ht'.2
  have h₀ : (0 : ℝ) < k := by
    by_contra hk0
    nlinarith [Real.pi_pos, not_lt.1 hk0]
  have h1 : (k : ℝ) < 1 := by
    by_contra hk1
    nlinarith [Real.pi_pos, not_lt.1 hk1, C.finish_lt, C'.lt_start]
  have h₀' : (0 : ℤ) < k := by exact_mod_cast h₀
  have h1' : k < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Every finite set of sites lies over some cone. -/
theorem exists_subset_sites (θ₀ : ℝ) (X : Finset Site) : ∃ C : Cone θ₀, ↑X ⊆ C.sites := by
  set e : Site → ℝ := fun s =>
    ((basePoint s).1 : ℝ) * Real.cos θ₀ + ((basePoint s).2.1 : ℝ) * Real.sin θ₀ with he
  obtain ⟨K, hK⟩ : ∃ K, ∀ s ∈ X, e s < K :=
    ⟨∑ s ∈ X, |e s| + 1, fun s hs => lt_add_of_le_of_pos ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (e i)) hs)) one_pos⟩
  have hpi := Real.pi_pos
  refine ⟨⟨(K * Real.cos θ₀, K * Real.sin θ₀), θ₀ + Real.pi / 2, θ₀ + 3 * Real.pi / 2,
    by linarith, by linarith, by linarith⟩, fun s hs => ?_⟩
  set p : ℝ := ((basePoint s).1 : ℝ)
  set q : ℝ := ((basePoint s).2.1 : ℝ)
  set u : ℝ := e s - K with hu
  set v : ℝ := q * Real.cos θ₀ - p * Real.sin θ₀
  have hu0 : u < 0 := by linarith [hK s hs]
  set z : ℂ := ⟨-u, -v⟩ with hz
  have hz0 : z ≠ 0 := fun h => by
    have : z.re = 0 := by rw [h]; rfl
    simp only [hz] at this
    linarith
  have harg : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show (0 : ℝ) < -u by linarith))
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 harg
  have hcos : ‖z‖ * Real.cos z.arg = -u := by
    rw [Complex.cos_arg hz0, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
  have hsin : ‖z‖ * Real.sin z.arg = -v := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
  have hsq := Real.sin_sq_add_cos_sq θ₀
  refine ⟨θ₀ + Real.pi + z.arg, ⟨show θ₀ + Real.pi / 2 < θ₀ + Real.pi + z.arg by linarith,
    show θ₀ + Real.pi + z.arg < θ₀ + 3 * Real.pi / 2 by linarith⟩, ‖z‖, norm_pos_iff.2 hz0, ?_, ?_⟩
  · change p = K * Real.cos θ₀ + _
    rw [add_right_comm, Real.cos_add_pi, Real.cos_add]
    linear_combination Real.cos θ₀ * hcos - Real.sin θ₀ * hsin + (-p) * hsq
  · change q = K * Real.sin θ₀ + _
    rw [add_right_comm, Real.sin_add_pi, Real.sin_add]
    linear_combination Real.sin θ₀ * hcos + Real.cos θ₀ * hsin + (-q) * hsq

/-- A cone that avoids the direction of the first axis misses that axis far enough out. -/
theorem exists_axisSite_notMem (C : Cone 0) : ∃ N, ∀ n ≥ N, axisSite n ∉ C.sites := by
  have hlo := C.lt_start
  have hhi := C.finish_lt
  obtain ⟨c, hc1, hc⟩ : ∃ c < (1 : ℝ), ∀ t ∈ Set.Ioo C.start C.finish, Real.cos t ≤ c := by
    have hne : ∀ x, 0 < x → x < 0 + 2 * Real.pi → Real.cos x < 1 := fun x h₀ h₁ =>
      lt_of_le_of_ne (Real.cos_le_one x) fun h => by
        have h₂ : x < 2 * Real.pi := by linarith
        exact h₀.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h₂).1 h)
    refine ⟨max (Real.cos C.start) (Real.cos C.finish),
      max_lt (hne _ hlo (C.start_lt_finish.trans hhi)) (hne _ (hlo.trans C.start_lt_finish) hhi),
      fun t ht => ?_⟩
    rcases le_total t Real.pi with h | h
    · exact le_max_of_le_left (Real.cos_le_cos_of_nonneg_of_le_pi hlo.le h ht.1.le)
    · refine le_max_of_le_right ?_
      rw [← Real.cos_two_pi_sub t, ← Real.cos_two_pi_sub C.finish]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [ht.2])
  set a := C.apex.1
  set b := C.apex.2
  set c' := max c 0 with hc'
  have hc'1 : c' < 1 := max_lt hc1 one_pos
  have hc'0 : 0 ≤ c' := le_max_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (a + |b| / (1 - c') + |b|)
  refine ⟨N, fun n hn hmem => ?_⟩
  obtain ⟨t, ht, r, hr, hx, hy⟩ := hmem
  simp only [basePoint, Int.cast_natCast, Int.cast_zero] at hx hy
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ |b| / (1 - c') := div_nonneg (abs_nonneg _) (by linarith)
  have hd' : |b| < ((n : ℝ) - a) * (1 - c') := by
    rw [← div_lt_iff₀ (by linarith)]
    linarith [abs_nonneg b]
  have hle : (n : ℝ) - a ≤ r * c' := by
    have := mul_le_mul_of_nonneg_left ((hc t ht).trans (le_max_left c 0)) hr.le
    linarith
  have hb : r * |Real.sin t| = |b| := by
    rw [show r * |Real.sin t| = |r * Real.sin t| by rw [abs_mul, abs_of_pos hr],
      show r * Real.sin t = -b by linarith, abs_neg]
  have hr' : r ≤ ((n : ℝ) - a) + |b| := by
    have h₁ : |Real.cos t| + |Real.sin t| ≥ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq t, abs_nonneg (Real.cos t), abs_nonneg (Real.sin t),
        sq_abs (Real.cos t), sq_abs (Real.sin t)]
    have h₂ : r * |Real.cos t| = (n : ℝ) - a := by
      rw [show r * |Real.cos t| = |r * Real.cos t| by rw [abs_mul, abs_of_pos hr],
        abs_of_nonneg (by linarith [abs_nonneg b])]
      linarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hr' hc'0, abs_nonneg b]

end Cone

end HigherFusion.WalkerWang
