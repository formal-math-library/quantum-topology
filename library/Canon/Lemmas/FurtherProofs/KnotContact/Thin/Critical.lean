/-
Critical points of the distance on a knot near a round circle.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TameFamilies
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Critical points of the distance on thin knots

At a critical point of the distance of two points of a thin knot the angle from one to the other is
near `0` or `π`.  There the sum of the two derivatives is, up to smaller terms, the derivative of
the distance of the strands, or of the width of the knot across the axis.  For sliced strands these
vanish at the slices only.

## Main definitions

* `KnotContact.Thin.slope`: the derivative of half the squared distance in the first angle.

## Main results

* `KnotContact.Thin.IsSteep.eventually_slice`: the critical points lie at the slices.
-/

open Filter Set Asymptotics Function
open scoped Topology ContDiff

noncomputable section

namespace KnotContact.Thin

/-- The derivative of half the squared distance of two points near the unit circle, in the angle of
the first point; for `σ = -1` the second point is on the other side of the axis. -/
def slope (σ : ℝ) (f g f' g' : ℝ → ℝ) (ε t t' : ℝ) : ℝ :=
  ε * deriv f t * (1 + ε * f t - σ * (1 + ε * f' t') * Real.cos (t' - t)) -
    σ * (1 + ε * f t) * (1 + ε * f' t') * Real.sin (t' - t) + ε ^ 2 * deriv g t * (g t - g' t')

section Estimates

variable {α : Type*} {l : Filter α} {ε t e : α → ℝ} {m : ℕ} {f g f' g' : α → ℝ → ℝ} {σ : ℝ}

/-- Functions of the angle with common bounds, constant to first order at the slices. -/
private structure IsStill (m : ℕ) (f : α → ℝ → ℝ) : Prop where
  isBigO_one : (fun p : α × ℝ => f p.1 p.2) =O[⊤] fun _ => (1 : ℝ)
  deriv_isBigO : (fun p : α × ℝ => deriv (f p.1) p.2) =O[⊤] fun p => Real.sin (2 * m * p.2)
  sub_isBigO : (fun p : α × ℝ × ℝ => f p.1 (p.2.1 + p.2.2) - f p.1 p.2.1) =O[⊤] fun p => p.2.2
  deriv_sub_isBigO : (fun p : α × ℝ × ℝ => deriv (f p.1) (p.2.1 + p.2.2) - deriv (f p.1) p.2.1)
    =O[⊤] fun p => p.2.2

private theorem abs_add_sub_le {f : ℝ → ℝ} {C : ℝ} (hf : Differentiable ℝ f)
    (h : ∀ t, |deriv f t| ≤ C) (t e : ℝ) : |f (t + e) - f t| ≤ C * |e| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x) (fun x _ => h x)
    (mem_univ t) (mem_univ (t + e))

private theorem IsStill.of_le {C : ℝ} (hf : ∀ x, ContDiff ℝ ∞ (f x)) (h0 : ∀ x t, |f x t| ≤ C)
    (h1 : ∀ x t, |deriv (f x) t| ≤ C * |Real.sin (2 * m * t)|)
    (h2 : ∀ x t, |deriv (deriv (f x)) t| ≤ C) : IsStill m f where
  isBigO_one := .of_bound C (eventually_top.2 fun p => by simpa using h0 p.1 p.2)
  deriv_isBigO := .of_bound C (eventually_top.2 fun p => h1 p.1 p.2)
  sub_isBigO := .of_bound C (eventually_top.2 fun p => abs_add_sub_le
    ((hf p.1).differentiable (by simp)) (fun t => (h1 p.1 t).trans (mul_le_of_le_one_right
      ((abs_nonneg _).trans (h0 p.1 0)) (Real.abs_sin_le_one _))) _ _)
  deriv_sub_isBigO := .of_bound C (eventually_top.2 fun p => abs_add_sub_le
    ((show ContDiff ℝ ∞ (deriv (f p.1)) from (hf p.1).deriv').differentiable (by simp)) (h2 p.1)
      _ _)

private theorem IsStill.add_pi (hf : IsStill m f) : IsStill m fun x t => f x (t + Real.pi) where
  isBigO_one := hf.isBigO_one.comp_tendsto (k := fun p : α × ℝ => (p.1, p.2 + Real.pi)) tendsto_top
  deriv_isBigO := by
    simpa only [deriv_comp_add_const, comp_def, sin_slice_add_pi] using
      hf.deriv_isBigO.comp_tendsto (k := fun p : α × ℝ => (p.1, p.2 + Real.pi)) tendsto_top
  sub_isBigO := by
    simpa only [comp_def, add_right_comm] using
      hf.sub_isBigO.comp_tendsto (k := fun p : α × ℝ × ℝ => (p.1, p.2.1 + Real.pi, p.2.2))
        tendsto_top
  deriv_sub_isBigO := by
    simpa only [deriv_comp_add_const, comp_def, add_right_comm] using
      hf.deriv_sub_isBigO.comp_tendsto (k := fun p : α × ℝ × ℝ => (p.1, p.2.1 + Real.pi, p.2.2))
        tendsto_top

private theorem isBigO_mul {u v w : α → ℝ} (hu : u =O[l] w) (hv : v =O[l] fun _ => (1 : ℝ)) :
    (fun x => u x * v x) =O[l] w := by
  simpa only [mul_one] using hu.mul hv

private theorem IsStill.comp (hf : IsStill m f) (t : α → ℝ) :
    (fun x => f x (t x)) =O[l] (fun _ => (1 : ℝ)) ∧
      (fun x => deriv (f x) (t x)) =O[l] fun x => Real.sin (2 * m * t x) :=
  ⟨hf.isBigO_one.comp_tendsto (k := fun x => (x, t x)) tendsto_top,
    hf.deriv_isBigO.comp_tendsto (k := fun x => (x, t x)) tendsto_top⟩

private theorem IsStill.radius (hf : IsStill m f) (hε : ε =O[l] fun _ => (1 : ℝ)) (t : α → ℝ) :
    (fun x => 1 + ε x * f x (t x)) =O[l] fun _ => (1 : ℝ) :=
  (isBigO_refl _ _).add (isBigO_mul hε (hf.comp t).1)

private theorem isBigO_cos (e : α → ℝ) : (fun x => Real.cos (e x)) =O[l] fun _ => (1 : ℝ) :=
  .of_bound 1 (.of_forall fun x => by simpa using Real.abs_cos_le_one (e x))

/-- At a critical point the difference of the angles is bounded by the other forces. -/
private theorem isBigO_angle_force (hσ : |σ| = 1) (hε : Tendsto ε l (𝓝[>] 0))
    (he : ∀ᶠ x in l, |e x| ≤ Real.pi / 2) (h0 : ∀ x t, 0 ≤ f x t) (h0' : ∀ x t, 0 ≤ f' x t)
    (h : ∀ᶠ x in l, slope σ (f x) (g x) (f' x) (g' x) (ε x) (t x) (t x + e x) = 0) :
    e =O[l] fun x => ε x * (deriv (f x) (t x) *
      (1 + ε x * f x (t x) - σ * (1 + ε x * f' x (t x + e x)) * Real.cos (e x)) +
        deriv (g x) (t x) * (ε x * (g x (t x) - g' x (t x + e x)))) := by
  refine .of_bound (Real.pi / 2) ?_
  filter_upwards [h, he, hε self_mem_nhdsWithin] with x hx hex hεx
  have h3 : ε x * (deriv (f x) (t x) * (1 + ε x * f x (t x) - σ * (1 + ε x * f' x (t x + e x)) *
      Real.cos (e x)) + deriv (g x) (t x) * (ε x * (g x (t x) - g' x (t x + e x)))) =
      σ * ((1 + ε x * f x (t x)) * (1 + ε x * f' x (t x + e x))) * Real.sin (e x) := by
    rw [slope, add_sub_cancel_left] at hx
    linear_combination hx
  have h4 : 1 ≤ (1 + ε x * f x (t x)) * (1 + ε x * f' x (t x + e x)) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (mul_nonneg (le_of_lt hεx) (h0 _ _)))
      (le_add_of_nonneg_right (mul_nonneg (le_of_lt hεx) (h0' _ _)))
  rw [h3, norm_mul, norm_mul, Real.norm_eq_abs σ, hσ, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (one_pos.trans_le h4)]
  have h5 := Real.mul_abs_le_abs_sin hex
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h5
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (mul_nonneg (sub_nonneg.2 h4)
    (abs_nonneg (Real.sin (e x))))]

/-- At a critical point the difference of the angles is small. -/
private theorem isBigO_angle (hf : IsStill m f) (hg : IsStill m g) (hf' : IsStill m f')
    (hg' : IsStill m g') (hσ : |σ| = 1) (hε : Tendsto ε l (𝓝[>] 0))
    (he : ∀ᶠ x in l, |e x| ≤ Real.pi / 2) (h0 : ∀ x t, 0 ≤ f x t) (h0' : ∀ x t, 0 ≤ f' x t)
    (h : ∀ᶠ x in l, slope σ (f x) (g x) (f' x) (g' x) (ε x) (t x) (t x + e x) = 0) :
    e =O[l] fun x => ε x * Real.sin (2 * m * t x) := by
  have h1 : ε =O[l] fun _ => (1 : ℝ) := (hε.mono_right nhdsWithin_le_nhds).isBigO_one ℝ
  exact (isBigO_angle_force hσ hε he h0 h0' h).trans
    ((isBigO_refl ε l).mul ((isBigO_mul (hf.comp t).2 ((hf.radius h1 t).sub
      (isBigO_mul ((hf'.radius h1 fun x => t x + e x).const_mul_left σ) (isBigO_cos e)))).add
        (isBigO_mul (hg.comp t).2 (isBigO_mul h1 ((hg.comp t).1.sub
          (hg'.comp fun x => t x + e x).1)))))

private theorem IsStill.shift (hf : IsStill m f) (t e : α → ℝ) :
    (fun x => f x (t x + e x) - f x (t x)) =O[l] e ∧
      (fun x => deriv (f x) (t x + e x) - deriv (f x) (t x)) =O[l] e :=
  ⟨hf.sub_isBigO.comp_tendsto (k := fun x => (x, t x, e x)) tendsto_top,
    hf.deriv_sub_isBigO.comp_tendsto (k := fun x => (x, t x, e x)) tendsto_top⟩

private theorem eventually_eq_zero {s : α → ℝ} (hε : Tendsto ε l (𝓝[>] 0))
    (h : s =O[l] fun x => ε x * s x) : ∀ᶠ x in l, s x = 0 := by
  have h1 : ε =o[l] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (hε.mono_right nhdsWithin_le_nhds)
  have h2 := h.trans_isLittleO (h1.mul_isBigO (isBigO_refl s l))
  filter_upwards [h2.def one_half_pos] with x hx
  rw [one_mul] at hx
  exact norm_le_zero_iff.1 (by linarith)

/-- Critical points on different sides of the axis lie at the slices. -/
private theorem eventually_slice_long (hf : IsStill m f) (hg : IsStill m g) (hf' : IsStill m f')
    (hg' : IsStill m g')
    (hW : (fun x => Real.sin (2 * m * t x)) =O[l] fun x => deriv (f x) (t x) + deriv (f' x) (t x))
    (hε : Tendsto ε l (𝓝[>] 0)) (he : ∀ᶠ x in l, |e x| ≤ Real.pi / 2)
    (h0 : ∀ x t, 0 ≤ f x t) (h0' : ∀ x t, 0 ≤ f' x t)
    (h : ∀ᶠ x in l, slope (-1) (f x) (g x) (f' x) (g' x) (ε x) (t x) (t x + e x) = 0)
    (h' : ∀ᶠ x in l, slope (-1) (f' x) (g' x) (f x) (g x) (ε x) (t x + e x) (t x) = 0) :
    ∀ᶠ x in l, Real.sin (2 * m * t x) = 0 ∧ e x = 0 := by
  have h1 : ε =O[l] fun _ => (1 : ℝ) := (hε.mono_right nhdsWithin_le_nhds).isBigO_one ℝ
  have h2 := isBigO_angle hf hg hf' hg' (by simp) hε he h0 h0' h
  set s := fun x => Real.sin (2 * m * t x) with hs
  have h3 : s =O[l] fun _ => (1 : ℝ) :=
    .of_bound 1 (.of_forall fun x => by simpa using Real.abs_sin_le_one _)
  have h4 : (fun x => ε x * s x) =O[l] s := by
    simpa only [mul_comm] using isBigO_mul (isBigO_refl s l) h1
  have h5 : (fun x => ε x * s x) =O[l] ε := isBigO_mul (isBigO_refl ε l) h3
  have h6 : (fun x => Real.cos (e x) - 1) =O[l] ε :=
    (IsBigO.of_bound 1 (.of_forall fun x => by
      simpa using Real.abs_cos_sub_cos_le (e x) 0)).trans (h2.trans h5)
  have h8 : ∀ {k : α → ℝ → ℝ}, IsStill m k → (fun x => deriv (k x) (t x + e x)) =O[l] s :=
    fun hk => by simpa using ((hk.shift t e).2.trans (h2.trans h4)).add (hk.comp t).2
  have h9 : ∀ {k k' : α → ℝ → ℝ} {t t' : α → ℝ}, IsStill m k → IsStill m k' →
      (fun x => ε x * (k x (t x) + k' x (t' x) * Real.cos (e x)) + (Real.cos (e x) - 1)) =O[l] ε :=
    fun hk hk' => (isBigO_mul (isBigO_refl ε l)
      ((hk.comp _).1.add (isBigO_mul (hk'.comp _).1 (isBigO_cos e)))).add h6
  have key : (fun x => deriv (f x) (t x) + deriv (f' x) (t x)) =O[l] fun x => ε x * s x := by
    refine IsBigO.congr' ((((h9 (t := t) (t' := fun x => t x + e x) hf hf').mul (hf.comp t).2).add
      ((h9 (t := fun x => t x + e x) (t' := t) hf' hf).mul (h8 hf'))).add
      (isBigO_mul ((isBigO_refl ε l).mul ((hg.comp t).2.sub (h8 hg')))
        ((hg.comp t).1.sub (hg'.comp fun x => t x + e x).1)) |>.const_mul_left (-1 / 2) |>.sub
          ((hf'.shift t e).2.trans h2)) ?_ .rfl
    filter_upwards [h, h', hε self_mem_nhdsWithin] with x hx hx' hεx
    rw [slope, add_sub_cancel_left] at hx
    rw [slope, sub_add_cancel_left, Real.cos_neg, Real.sin_neg] at hx'
    have h10 : ε x ≠ 0 := ne_of_gt hεx
    refine mul_left_cancel₀ h10 ?_
    linear_combination (-1 / 2) * hx + (-1 / 2) * hx'
  filter_upwards [eventually_eq_zero hε (hW.trans key), h2.eq_zero_imp] with x hx h2x
    using ⟨hx, h2x (mul_eq_zero_of_right _ hx)⟩

/-- Critical points on different strands on one side of the axis lie at the slices. -/
private theorem eventually_slice_short (hf : IsStill m f) (hg : IsStill m g) (hf' : IsStill m f')
    (hg' : IsStill m g') (hD : (fun x => Real.sin (2 * m * t x)) =O[l] fun x =>
      (f x (t x) - f' x (t x)) * (deriv (f x) (t x) - deriv (f' x) (t x)) +
        (g x (t x) - g' x (t x)) * (deriv (g x) (t x) - deriv (g' x) (t x)))
    (hε : Tendsto ε l (𝓝[>] 0)) (he : ∀ᶠ x in l, |e x| ≤ Real.pi / 2)
    (h0 : ∀ x t, 0 ≤ f x t) (h0' : ∀ x t, 0 ≤ f' x t)
    (h : ∀ᶠ x in l, slope 1 (f x) (g x) (f' x) (g' x) (ε x) (t x) (t x + e x) = 0)
    (h' : ∀ᶠ x in l, slope 1 (f' x) (g' x) (f x) (g x) (ε x) (t x + e x) (t x) = 0) :
    ∀ᶠ x in l, Real.sin (2 * m * t x) = 0 ∧ e x = 0 := by
  have h1 : ε =O[l] fun _ => (1 : ℝ) := (hε.mono_right nhdsWithin_le_nhds).isBigO_one ℝ
  have h2 := isBigO_angle hf hg hf' hg' (by simp) hε he h0 h0' h
  have h3 : (fun x => Real.sin (2 * m * t x)) =O[l] fun _ => (1 : ℝ) :=
    .of_bound 1 (.of_forall fun x => by simpa using Real.abs_sin_le_one _)
  have h4 : ∀ {k : α → ℝ → ℝ} (t : α → ℝ), IsStill m k →
      (fun x => deriv (k x) (t x)) =O[l] fun _ => (1 : ℝ) := fun t hk =>
    (hk.comp t).2.trans (.of_bound 1 (.of_forall fun x => by simpa using Real.abs_sin_le_one _))
  have h5 : (fun x => (1 - Real.cos (e x)) / ε x) =O[l] e := by
    have h6 : (fun x => 1 - Real.cos (e x)) =O[l] fun x => e x * ε x :=
      (IsBigO.of_bound 1 (.of_forall fun x => by
        have := Real.one_sub_sq_div_two_le_cos (x := e x)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _)), one_mul,
          Real.norm_eq_abs, abs_mul_self]
        nlinarith [sq_nonneg (e x)])).trans
        ((isBigO_refl e l).mul (h2.trans (isBigO_mul (isBigO_refl ε l) h3)))
    refine (h6.mul (isBigO_refl (fun x => (ε x)⁻¹) l)).congr' .rfl ?_
    filter_upwards [hε self_mem_nhdsWithin] with x hx
    exact mul_inv_cancel_right₀ (ne_of_gt hx) _
  have key : (fun x => (f x (t x) - f' x (t x)) * (deriv (f x) (t x) - deriv (f' x) (t x)) +
      (g x (t x) - g' x (t x)) * (deriv (g x) (t x) - deriv (g' x) (t x))) =O[l] e := by
    set t' := fun x => t x + e x
    have h6 : ∀ {k k' : α → ℝ → ℝ}, IsStill m k → IsStill m k' →
        (fun x => (deriv (k' x) (t' x) - deriv (k' x) (t x)) * (k x (t x) - k' x (t x)) +
          (k' x (t' x) - k' x (t x)) * (deriv (k x) (t x) - deriv (k' x) (t' x))) =O[l] e :=
      fun hk hk' => (isBigO_mul (hk'.shift t e).2 ((hk.comp t).1.sub (hk'.comp t).1)).add
        (isBigO_mul (hk'.shift t e).1 ((h4 t hk).sub (h4 t' hk')))
    refine IsBigO.congr' (((h6 hf hf').add (h6 hg hg')).sub (isBigO_mul h5
      ((isBigO_mul (h4 t hf) (hf'.radius h1 t')).add (isBigO_mul (h4 t' hf') (hf.radius h1 t)))))
        ?_ .rfl
    filter_upwards [h, h', hε self_mem_nhdsWithin] with x hx hx' hεx
    rw [slope, add_sub_cancel_left] at hx
    rw [slope, sub_add_cancel_left, Real.cos_neg, Real.sin_neg] at hx'
    have h10 : ε x ≠ 0 := ne_of_gt hεx
    have h11 : ε x * ((1 - Real.cos (e x)) / ε x) = 1 - Real.cos (e x) := mul_div_cancel₀ _ h10
    refine mul_left_cancel₀ (pow_ne_zero 2 h10) ?_
    linear_combination (-1) * hx - hx' - ε x * (deriv (f x) (t x) * (1 + ε x * f' x (t x + e x)) +
      deriv (f' x) (t x + e x) * (1 + ε x * f x (t x))) * h11
  filter_upwards [eventually_eq_zero hε ((hD.trans key).trans h2), h2.eq_zero_imp] with x hx h2x
    using ⟨hx, h2x (mul_eq_zero_of_right _ hx)⟩

/-- Two near points of one strand are not critical. -/
private theorem eventually_eq_zero_of_slope (hf : IsStill m f) (hg : IsStill m g)
    (hε : Tendsto ε l (𝓝[>] 0)) (he : ∀ᶠ x in l, |e x| ≤ Real.pi / 2) (h0 : ∀ x t, 0 ≤ f x t)
    (h : ∀ᶠ x in l, slope 1 (f x) (g x) (f x) (g x) (ε x) (t x) (t x + e x) = 0) :
    ∀ᶠ x in l, e x = 0 := by
  have h1 : ε =O[l] fun _ => (1 : ℝ) := (hε.mono_right nhdsWithin_le_nhds).isBigO_one ℝ
  have h2 : ∀ {k : α → ℝ → ℝ}, IsStill m k →
      (fun x => deriv (k x) (t x)) =O[l] fun _ => (1 : ℝ) := fun hk =>
    (hk.comp t).2.trans (.of_bound 1 (.of_forall fun x => by simpa using Real.abs_sin_le_one _))
  refine eventually_eq_zero hε ((isBigO_angle_force (by simp) hε he h0 h0 h).trans
    ((isBigO_refl ε l).mul ?_))
  have h3 : (fun x => 1 - Real.cos (e x)) =O[l] e := .of_bound 1 (.of_forall fun x => by
    simpa using Real.abs_cos_sub_cos_le 0 (e x))
  have h4 := (isBigO_mul ((isBigO_mul h3 (hf.radius h1 fun x => t x + e x)).sub
    (isBigO_mul (hf.shift t e).1 h1)) (h2 hf)).sub
      (isBigO_mul (isBigO_mul (hg.shift t e).1 h1) (h2 hg))
  exact h4.congr_left fun x => by ring

end Estimates

/-- A property of small sizes and two angles, for many strands at once, follows along filters. -/
private theorem eventually_forall {β : Type*} {p q : β → ℝ → ℝ → ℝ → Prop}
    (h : ∀ l : Filter (β × ℝ × ℝ × ℝ), Tendsto (fun x => x.2.1) l (𝓝[>] 0) →
      (∀ᶠ x in l, p x.1 x.2.1 x.2.2.1 x.2.2.2) → ∀ᶠ x in l, q x.1 x.2.1 x.2.2.1 x.2.2.2) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ b t e, p b ε t e → q b ε t e := by
  have h1 := eventually_inf_principal.1 (h (comap (fun x => x.2.1) (𝓝[>] 0) ⊓
    𝓟 {x | p x.1 x.2.1 x.2.2.1 x.2.2.2}) (tendsto_comap.mono_left inf_le_left)
      (mem_inf_of_right (mem_principal_self _)))
  filter_upwards [eventually_comap.1 h1] with ε hε b t e using hε (b, ε, t, e) rfl

/-- The second point seen from the other side of the axis. -/
theorem slope_add_pi (f g f' g' : ℝ → ℝ) (ε t t' : ℝ) :
    slope 1 f g f' g' ε t (t' + Real.pi) =
      slope (-1) f g (fun t => f' (t + Real.pi)) (fun t => g' (t + Real.pi)) ε t t' ∧
    slope 1 f' g' f g ε (t' + Real.pi) t =
      slope (-1) (fun t => f' (t + Real.pi)) (fun t => g' (t + Real.pi)) f g ε t' t := by
  simp only [slope, deriv_comp_add_const, add_sub_right_comm _ Real.pi, Real.cos_add_pi,
    Real.sin_add_pi, ← sub_sub t, Real.cos_sub_pi, Real.sin_sub_pi]
  constructor <;> ring

/-- **The critical points of the distance on a thin knot.** -/
theorem IsSteep.eventually_slice {n m : ℕ} (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ i j t, ∀ t' ∈ Icc (t - Real.pi / 2) (t + 3 * Real.pi / 2),
        slope 1 (r i) (z i) (r j) (z j) ε t t' = 0 → slope 1 (r j) (z j) (r i) (z i) ε t' t = 0 →
          i = j ∧ t' = t ∨ Real.sin (2 * m * t) = 0 ∧ (t' = t ∨ t' = t + Real.pi) := by
  let S := {x : Equiv.Perm (Fin n) × (Fin n → ℝ → ℝ) × (Fin n → ℝ → ℝ) //
    IsSteep m C x.1 x.2.1 x.2.2}
  have hr (i) : IsStill m fun x : S × ℝ × ℝ × ℝ => x.1.1.2.1 i := .of_le
    (fun x => x.1.2.contDiff_r i) (fun x t => (x.1.2.abs_le i t).1)
      (fun x t => (x.1.2.abs_deriv_le i t).1) fun x t => (x.1.2.abs_deriv_deriv_le i t).1
  have hz (i) : IsStill m fun x : S × ℝ × ℝ × ℝ => x.1.1.2.2 i := .of_le
    (fun x => x.1.2.contDiff_z i) (fun x t => (x.1.2.abs_le i t).2)
      (fun x t => (x.1.2.abs_deriv_le i t).2) fun x t => (x.1.2.abs_deriv_deriv_le i t).2
  have h1 (i j) := eventually_forall (β := S)
    (p := fun x ε t e => |e| ≤ Real.pi / 2 ∧
      slope 1 (x.1.2.1 i) (x.1.2.2 i) (x.1.2.1 j) (x.1.2.2 j) ε t (t + e) = 0 ∧
      slope 1 (x.1.2.1 j) (x.1.2.2 j) (x.1.2.1 i) (x.1.2.2 i) ε (t + e) t = 0)
    (q := fun _ ε t e => i = j ∧ e = 0 ∨ Real.sin (2 * m * t) = 0 ∧ e = 0) fun l hε hp => by
      simp only [eventually_and] at hp
      by_cases hij : i = j
      · subst hij
        exact (eventually_eq_zero_of_slope (hr i) (hz i) hε hp.1 (fun x t => (x.1.2.pos i t).le)
          hp.2.1).mono fun x hx => .inl ⟨rfl, hx⟩
      · refine (eventually_slice_short (hr i) (hz i) (hr j) (hz j)
          (.of_bound (C * 2) (.of_forall fun x => ?_)) hε hp.1 (fun x t => (x.1.2.pos i t).le)
            (fun x t => (x.1.2.pos j t).le) hp.2.1 hp.2.2).mono fun x => .inr
        have h2 := x.1.2.le_deriv_distance i j x.2.2.1 hij
        rwa [deriv_distance x.1.2.toIsConfLoop, abs_mul, abs_two, ← mul_assoc] at h2
  have h2 (i j) := eventually_forall (β := S)
    (p := fun x ε t e => |e| ≤ Real.pi / 2 ∧
      slope 1 (x.1.2.1 i) (x.1.2.2 i) (x.1.2.1 j) (x.1.2.2 j) ε t (t + e + Real.pi) = 0 ∧
      slope 1 (x.1.2.1 j) (x.1.2.2 j) (x.1.2.1 i) (x.1.2.2 i) ε (t + e + Real.pi) t = 0)
    (q := fun _ ε t e => Real.sin (2 * m * t) = 0 ∧ e = 0) fun l hε hp => by
      simp only [eventually_and, slope_add_pi] at hp
      refine eventually_slice_long (hr i) (hz i) (hr j).add_pi (hz j).add_pi
        (.of_bound C (.of_forall fun x => ?_)) hε hp.1 (fun x t => (x.1.2.pos i t).le)
          (fun x t => (x.1.2.pos j _).le) hp.2.1 hp.2.2
      have h3 := x.1.2.le_deriv_width i j x.2.2.1
      rw [deriv_width x.1.2.toIsConfLoop] at h3
      rwa [deriv_comp_add_const]
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (h1 i),
    eventually_all.2 fun i => eventually_all.2 (h2 i)] with ε hε hε' ρ r z h i j t t' ht' h3 h4
  rcases le_total t' (t + Real.pi / 2) with h5 | h5
  · obtain ⟨h0, h6⟩ | ⟨h0, h6⟩ := hε i j ⟨(ρ, r, z), h⟩ t (t' - t)
      ⟨abs_le.2 ⟨by linarith [ht'.1], by linarith⟩, by simpa, by simpa⟩
    · exact .inl ⟨h0, sub_eq_zero.1 h6⟩
    · exact .inr ⟨h0, .inl (sub_eq_zero.1 h6)⟩
  · have h7 : t + (t' - t - Real.pi) + Real.pi = t' := by ring
    obtain ⟨h0, h6⟩ := hε' i j ⟨(ρ, r, z), h⟩ t (t' - t - Real.pi)
      ⟨abs_le.2 ⟨by linarith, by linarith [ht'.2]⟩, by rwa [h7], by rwa [h7]⟩
    exact .inr ⟨h0, .inr (by linarith)⟩

end KnotContact.Thin
