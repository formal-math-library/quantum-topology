/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.AnnulusCover
import Canon.Lemmas.Homfly.FramedSkein.Spanning.TorusKnot

/-!
# A knot over a diagram of one curve on the annulus

Over a closed curve on the annulus of winding number `k` there is a knot which is isotopic, up to
its framing, to the standard closed curve winding `k` times: near an outermost point of the curve
it runs quickly from one end of its range of heights to the other and it returns slowly.

## Main results

* `Homfly.FramedAnnulus.windingCore k`: the standard closed curve winding `k` times.
* `Homfly.FramedAnnulus.exists_mk_liftBands_mem_of_lift`: such a knot lies in every submodule
  which contains a link along the standard curve of its winding number.
-/

open Set Function Skein Real Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Homfly.FramedAnnulus

open Skein.Lens (solidCover solidCover_apply)

/-! ### The heights -/

/-- The height over the circle which turns at the two points of cosine `c`. -/
def descent (c x : ℝ) : ℝ :=
  sin (2 * π * x) / (1 - c * cos (2 * π * x))

/-- The denominator of the height is positive. -/
theorem one_sub_mul_cos_pos {c : ℝ} (hc : |c| < 1) (x : ℝ) : 0 < 1 - c * cos (2 * π * x) := by
  have h : |c * cos (2 * π * x)| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) hc
  linarith [(abs_lt.1 h).2]

/-- The height is smooth, jointly in the turning cosine and the parameter. -/
theorem contDiff_descent_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {c x : X → ℝ}
    (hc : ContDiff ℝ ∞ c) (hx : ContDiff ℝ ∞ x) (hlt : ∀ q, |c q| < 1) :
    ContDiff ℝ ∞ fun q => descent (c q) (x q) :=
  (Real.contDiff_sin.comp (contDiff_const.mul hx)).div
    (contDiff_const.sub (hc.mul (Real.contDiff_cos.comp (contDiff_const.mul hx))))
    fun q => (one_sub_mul_cos_pos (hlt q) (x q)).ne'

/-- The height has period one. -/
theorem periodic_descent (c : ℝ) : Periodic (descent c) 1 := fun x => by
  simp only [descent, show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, sin_add_two_pi,
    cos_add_two_pi]

/-- The derivative of the height vanishes at the cosine `c` only. -/
theorem hasDerivAt_descent {c : ℝ} (hc : |c| < 1) (x : ℝ) :
    HasDerivAt (descent c)
      (2 * π * (cos (2 * π * x) - c) / (1 - c * cos (2 * π * x)) ^ 2) x := by
  have h := (hasDerivAt_id x).const_mul (2 * π)
  refine (h.sin.div ((h.cos.const_mul c).const_sub 1) (one_sub_mul_cos_pos hc x).ne').congr_deriv ?_
  simp only [id]
  congr 1
  linear_combination (-2 * π * c) * Real.sin_sq_add_cos_sq (2 * π * x)

/-- Two parameters with equal cosine and equal sine are equal modulo `1`. -/
theorem exists_int_of_cos_eq_of_sin_eq {x x' : ℝ} (h₁ : cos (2 * π * x) = cos (2 * π * x'))
    (h₂ : sin (2 * π * x) = sin (2 * π * x')) : ∃ l : ℤ, x' = x + l := by
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * π * x') = Circle.exp (2 * π * x) from
    Circle.coe_injective (by
      apply Complex.ext <;>
        simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im, h₁, h₂]))
  exact ⟨l, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩

/-- Two parameters at one height lie on both sides of the turning cosine. -/
theorem straddle_of_descent_eq {c x x' : ℝ} (hc : |c| < 1) (h : descent c x = descent c x') :
    (∃ l : ℤ, x' = x + l) ∨
      (cos (2 * π * x) - c) * (cos (2 * π * x') - c) < 0 := by
  have ha := one_sub_mul_cos_pos hc x
  have hb := one_sub_mul_cos_pos hc x'
  rw [descent, descent, div_eq_div_iff ha.ne' hb.ne'] at h
  have hp₁ := Real.sin_sq_add_cos_sq (2 * π * x)
  have hp₂ := Real.sin_sq_add_cos_sq (2 * π * x')
  set C₁ := cos (2 * π * x) with hC₁
  set C₂ := cos (2 * π * x') with hC₂
  set S₁ := sin (2 * π * x)
  set S₂ := sin (2 * π * x')
  rcases eq_or_ne C₁ C₂ with he | hne
  · rw [he] at h
    exact Or.inl (exists_int_of_cos_eq_of_sin_eq he (mul_right_cancel₀ hb.ne' h))
  right
  have hc2 : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).2 hc
  have hsum : (C₁ + C₂) * (1 + c ^ 2) = 2 * c * (1 + C₁ * C₂) := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hne) ?_
    linear_combination (-(S₁ * (1 - c * C₂) + S₂ * (1 - c * C₁))) * h +
      (1 - c * C₂) ^ 2 * hp₁ - (1 - c * C₁) ^ 2 * hp₂
  have hprod : C₁ * C₂ < c ^ 2 := by
    have h1 : C₁ * C₂ ≤ 1 := by
      nlinarith [sq_nonneg (C₁ - C₂), sq_nonneg S₁, sq_nonneg S₂]
    have h2 : c ^ 2 * (C₁ * C₂) - 1 < 0 := by nlinarith [sq_nonneg c]
    have h3 : 0 < (C₁ * C₂ - c ^ 2) * (c ^ 2 * (C₁ * C₂) - 1) := by
      have h4 : 0 < (C₁ - C₂) ^ 2 * (1 + c ^ 2) ^ 2 :=
        mul_pos (pow_two_pos_of_ne_zero (sub_ne_zero.2 hne)) (by positivity)
      have h5 : (C₁ - C₂) ^ 2 * (1 + c ^ 2) ^ 2 =
          4 * ((C₁ * C₂ - c ^ 2) * (c ^ 2 * (C₁ * C₂) - 1)) := by
        linear_combination ((C₁ + C₂) * (1 + c ^ 2) + 2 * c * (1 + C₁ * C₂)) * hsum
      linarith
    exact sub_neg.1 (neg_of_mul_pos_left (by linarith) h2.le)
  have hkey : (C₁ - c) * (C₂ - c) * (1 + c ^ 2) = (1 - c ^ 2) * (C₁ * C₂ - c ^ 2) := by
    linear_combination (-c) * hsum
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hc2) (sub_neg.2 hprod)]

/-! ### The knot -/

/-- A curve of `ℝ³` with a moving component moves. -/
theorem deriv_vec3_ne_zero_of_third {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) {t : ℝ} (hne : deriv f t ≠ 0 ∨ deriv g t ≠ 0 ∨ deriv h t ≠ 0) :
    deriv (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
  rcases hne with h1 | h1 | h1
  · exact TorusPlacement.deriv_vec3_ne_zero hf hg hh (Or.inl h1)
  · exact TorusPlacement.deriv_vec3_ne_zero hf hg hh (Or.inr h1)
  intro h0
  have hd : DifferentiableAt ℝ (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) t :=
    (Skein.contDiff_vec3 hf hg hh).differentiable (by simp) t
  refine h1 ?_
  have e := ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    t hd.hasDerivAt).deriv
  simpa [comp_def, h0] using e

/-- A moving curve in the covering gives a family of core systems in the thickened annulus as soon
as it separates the parameters. -/
theorem isCoreFamily_solidCover {k : ℤ} {U Y G : ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ ∞ fun q : ℝ × ℝ => U q.1 q.2) (hY : ContDiff ℝ ∞ fun q : ℝ × ℝ => Y q.1 q.2)
    (hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2) (hUper : ∀ v t, U v (t + 1) = U v t + k)
    (hYper : ∀ v, Periodic (Y v) 1) (hGper : ∀ v, Periodic (G v) 1)
    (himm : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t,
      deriv (U v) t ≠ 0 ∨ deriv (Y v) t ≠ 0 ∨ deriv (G v) t ≠ 0)
    (hsep : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t t' (n : ℤ), U v t = U v t' + n → Y v t = Y v t' →
      G v t = G v t' → ∃ l : ℤ, t' = t + l) :
    Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun v (_ : Fin 1) t => solidCover (2 * π) !₂[U v t, Y v t, G v t] := by
  refine isLatticeCover_solidCover.isCoreFamily_comp
    (c := fun v _ t => !₂[U v t, Y v t, G v t]) (fun _ => Skein.contDiff_vec3 hU hY hG)
    (fun v _ t => KCF.mem_axisLattice_iff.2 ⟨k, by simp [hUper], by simp [hYper v t],
      by simp [hGper v t]⟩)
    (fun v hv _ t => deriv_vec3_ne_zero_of_third (hU.comp (contDiff_const.prodMk contDiff_id))
      (hY.comp (contDiff_const.prodMk contDiff_id)) (hG.comp (contDiff_const.prodMk contDiff_id))
      (himm v hv t)) fun v hv i j t t' he => ?_
  obtain ⟨⟨n, hn⟩, h1, h2⟩ := exists_int_of_solidCover_eq he
  exact ⟨Subsingleton.elim i j, hsep v hv t t' n (by simpa using hn) (by simpa using h1)
    (by simpa using h2)⟩

/-- The sense in which the standard curve turns in the meridian disc. -/
def turning (k : ℤ) : ℝ :=
  if 0 ≤ k then 1 else -1

/-- The turning is not zero. -/
theorem turning_ne_zero (k : ℤ) : turning k ≠ 0 := by
  unfold turning
  split <;> norm_num

/-- The standard closed curve which winds `k` times around the annulus while it turns once in the
meridian disc. -/
def windingCore (k : ℤ) (t : ℝ) : (Circle × ℝ) × ℝ :=
  ((Circle.exp (2 * π * (k * t)), cos (2 * π * t)), turning k * sin (2 * π * t))

/-- Near the cosine `1` a parameter is near an integer. -/
theorem exists_near_of_cos_le {η x : ℝ} (hη : η ∈ Icc (0 : ℝ) (1 / 2))
    (h : cos (2 * π * η) ≤ cos (2 * π * x)) : ∃ l : ℤ, |x - l| ≤ η := by
  refine ⟨round x, le_of_not_gt fun hlt => ?_⟩
  have hround : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have e : cos (2 * π * x) = cos (2 * π * |x - round x|) := by
    rw [show 2 * π * |x - (round x : ℝ)| = |2 * π * (x - round x)| by
      rw [abs_mul, abs_of_pos Real.two_pi_pos], cos_abs, mul_sub, mul_comm (2 * π) (round x : ℝ),
      cos_sub_int_mul_two_pi]
  have hlt' : cos (2 * π * |x - round x|) < cos (2 * π * η) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by have := hη.1; positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

/-- An outermost point of a closed curve on the annulus, with a window around it in which the
curve moves along the annulus and outside which it does not come back above. -/
theorem exists_outermost {u y : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hy : ContDiff ℝ ∞ y) {k : ℤ}
    (huper : ∀ t, u (t + 1) = u t + k) (hyper : Periodic y 1)
    (himm : ∀ t, deriv u t ≠ 0 ∨ deriv y t ≠ 0)
    (hdouble : ∀ t t' (n : ℤ), u t' = u t + n → y t' = y t → (∀ l : ℤ, t' ≠ t + l) →
      deriv y t ≠ 0 ∨ deriv y t' ≠ 0) :
    ∃ t₀ c : ℝ, |c| < 1 ∧ (∀ t, c ≤ cos (2 * π * (t - t₀)) → deriv u t ≠ 0) ∧
      ∀ t t' (n : ℤ), c ≤ cos (2 * π * (t - t₀)) →
        u t' = u t + n → (∀ l : ℤ, t' ≠ t + l) → y t' < y t := by
  obtain ⟨t₀, -, ht₀⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hy.continuous.continuousOn
  have hmax : ∀ t, y t ≤ y t₀ := fun t => by
    obtain ⟨t', ht', he⟩ := hyper.exists_mem_Ico₀ one_pos t
    exact he ▸ ht₀ (Ico_subset_Icc_self ht')
  have hy0 : ∀ t, y t₀ ≤ y t → deriv y t = 0 := fun t ht =>
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun x => (hmax x).trans ht)
  have hu0 : deriv u t₀ ≠ 0 := (himm t₀).resolve_right (not_not.2 (hy0 t₀ le_rfl))
  have hperu : ∀ t (l : ℤ), u (t + l) = u t + l * k := by
    intro t l
    have h : Periodic (fun t => u t - k * t) 1 := fun t => by
      simp only [huper]
      ring
    have := h.int_mul l t
    simp only [mul_one] at this
    linarith
  have hdu : ∀ t (l : ℤ), deriv u (t + l) = deriv u t := fun t l => by
    rw [← deriv_comp_add_const, funext fun x => hperu x l, deriv_add_const]
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.1
    (((hu.continuous_deriv (by simp)).continuousAt.eventually_ne hu0).and
      ((hu.continuous.tendsto t₀).eventually (Metric.ball_mem_nhds _ (one_half_pos (α := ℝ)))))
  set ρ := min (δ / 2) (1 / 4) with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hδ) (by norm_num)
  have hin : ∀ t, |t - t₀| ≤ ρ → deriv u t ≠ 0 ∧ |u t - u t₀| < 1 / 2 := fun t ht => by
    have h := @hδsub t (lt_of_le_of_lt ht (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    exact ⟨h.1, by simpa [Real.dist_eq] using h.2⟩
  -- away from `t₀` the curve stays below
  set K : Set ℝ := {t | t ∈ Icc (t₀ - 1 / 2) (t₀ + 1 / 2) ∧ ρ ≤ |t - t₀|} with hKdef
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
  have hP : IsClosed {p : ℝ × ℝ | u p.2 - u p.1 ∈ range ((↑) : ℤ → ℝ) ∧ y p.1 ≤ y p.2} :=
    (Int.isClosedEmbedding_coe_real.isClosed_range.preimage ((hu.continuous.comp continuous_snd).sub
      (hu.continuous.comp continuous_fst))).inter
      (isClosed_le (hy.continuous.comp continuous_fst) (hy.continuous.comp continuous_snd))
  have hnot : ∀ t' ∈ K, (t₀, t') ∉
      {p : ℝ × ℝ | u p.2 - u p.1 ∈ range ((↑) : ℤ → ℝ) ∧ y p.1 ≤ y p.2} := by
    rintro t' ⟨ht', ht'ρ⟩ ⟨⟨n, hn⟩, hle⟩
    refine (hdouble t₀ t' n (by simp only at hn; linarith) (le_antisymm (hmax t') hle)
      fun l hl => ?_).elim (not_not.2 (hy0 t₀ le_rfl)) (not_not.2 (hy0 t' hle))
    have hl0 : l = 0 := TorusAlgebra.eq_zero_of_abs_cast_lt_one (abs_lt.2
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
    rw [hl, hl0, Int.cast_zero, add_zero, sub_self, abs_zero] at ht'ρ
    linarith
  obtain ⟨η₀, hη₀, hη₀sub⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (P := fun x t' => (x, t') ∉
      {p : ℝ × ℝ | u p.2 - u p.1 ∈ range ((↑) : ℤ → ℝ) ∧ y p.1 ≤ y p.2}) fun t' ht' =>
      hP.isOpen_compl.mem_nhds (hnot t' ht'))
  set η := min (η₀ / 2) ρ with hηdef
  have hη : 0 < η := lt_min (half_pos hη₀) hρ
  have hη' : η ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨hη.le, (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))⟩
  have hη4 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t₀, cos (2 * π * η), abs_lt.2 ⟨?_, ?_⟩, fun t ht => ?_, fun t t' n ht hn hne => ?_⟩
  · have := Real.cos_nonneg_of_mem_Icc (x := 2 * π * η)
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    linarith
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
  · obtain ⟨l, hl⟩ := exists_near_of_cos_le hη' ht
    rw [← sub_add_cancel t l, hdu]
    exact (hin _ (by rw [sub_right_comm]; exact hl.trans (min_le_right _ _))).1
  obtain ⟨l, hl⟩ := exists_near_of_cos_le hη' ht
  set l' := round (t' - t₀) with hl'
  have hr : |t' - l' - t₀| ≤ 1 / 2 := by
    rw [sub_right_comm]
    exact abs_sub_round _
  set x := t - l with hx
  set x' := t' - l' with hx'
  have hxy : u x' = u x + (n + l * k - l' * k : ℤ) := by
    have e := hperu x l
    have e' := hperu x' l'
    simp only [hx, hx', sub_add_cancel] at e e'
    push_cast
    linarith
  have hxρ : |x - t₀| ≤ η := by rwa [hx, sub_right_comm]
  have hyl : ∀ t (l : ℤ), y (t + l) = y t := fun t l => by simpa using hyper.int_mul l t
  rw [← sub_add_cancel t l, ← sub_add_cancel t' l', hyl, hyl]
  rcases le_or_gt ρ |x' - t₀| with hfar | hnear
  · refine lt_of_not_ge fun hle => @hη₀sub x (lt_of_le_of_lt hxρ
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))) x'
      ⟨⟨by linarith [(abs_le.1 hr).1], by linarith [(abs_le.1 hr).2]⟩, hfar⟩
      ⟨⟨_, (sub_eq_iff_eq_add'.2 hxy).symm⟩, hle⟩
  · exfalso
    obtain ⟨-, h1⟩ := hin x' hnear.le
    obtain ⟨-, h2⟩ := hin x (hxρ.trans (min_le_right _ _))
    have hn0 : n + l * k - l' * k = 0 := TorusAlgebra.eq_zero_of_abs_cast_lt_one (by
      rw [show ((n + l * k - l' * k : ℤ) : ℝ) = (u x' - u t₀) - (u x - u t₀) by linarith, abs_lt]
      constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2, (abs_lt.1 h2).1, (abs_lt.1 h2).2])
    rw [hn0, Int.cast_zero, add_zero] at hxy
    have hinj : x' = x := by
      by_contra hne'
      obtain ⟨a, b, hab, ha, hb, hua⟩ : ∃ a b : ℝ, a < b ∧ |a - t₀| ≤ ρ ∧ |b - t₀| ≤ ρ ∧
          u a = u b := by
        rcases lt_or_gt_of_ne hne' with h | h
        · exact ⟨x', x, h, hnear.le, hxρ.trans (min_le_right _ _), hxy⟩
        · exact ⟨x, x', h, hxρ.trans (min_le_right _ _), hnear.le, hxy.symm⟩
      obtain ⟨m, hm, hm'⟩ := exists_deriv_eq_zero hab hu.continuous.continuousOn hua
      exact (hin m (abs_le.2 ⟨by linarith [(abs_le.1 ha).1, hm.1],
        by linarith [(abs_le.1 hb).2, hm.2]⟩)).1 hm'
    exact hne (l' - l) (by push_cast; linarith)

variable {R : Type*} [CommRing R] {a z δ : R}
  {S : Submodule R (FramedSkeinAlgebra Skein.annulusOrientation a z δ)}

/-- Over a diagram of one curve on the annulus with a lift which advances by `k` some knot lies in
every submodule which contains a link along the standard curve winding `k` times, the framing
parameter being a unit. -/
theorem exists_mk_liftBands_mem_of_lift (ha : IsUnit a) {k : ℤ}
    (hS : ∃ (b : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      (∀ i t, b i (t, 0) = windingCore k t) ∧
      FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ b hb ∈ S)
    {c : Fin 1 → ℝ → Circle × ℝ} (h : Goldman.IsDiagram ((𝓡 1).prod 𝓘(ℝ, ℝ)) c)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (huper : ∀ t, u (t + 1) = u t + k)
    (hlift : ∀ t, Circle.exp (2 * π * u t) = (c 0 t).1) :
    ∃ (g : Fin 1 → ℝ → ℝ) (hg : Goldman.IsHeights c g) (r : ℝ) (hr : Goldman.IsGap c g r),
      FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ _
        (Goldman.isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S := by
  set y : ℝ → ℝ := fun t => (c 0 t).2 with hydef
  have hy : ContDiff ℝ ∞ y := contMDiff_iff_contDiff.1 (h.contMDiff 0).snd
  have hyper : Periodic y 1 := fun t => by simp only [hydef, h.periodic 0 t]
  have heq : ∀ t t' (n : ℤ), u t' = u t + n → y t' = y t → c 0 t = c 0 t' := by
    intro t t' n hn hy'
    refine Prod.ext ?_ hy'.symm
    rw [← hlift, ← hlift, Circle.exp_eq_exp]
    exact ⟨-n, by rw [hn]; push_cast; ring⟩
  have himm : ∀ t, deriv u t ≠ 0 ∨ deriv y t ≠ 0 := fun t =>
    deriv_lift_ne_zero (h.contMDiff 0) hu hlift (h.velocity_ne_zero 0 t)
  obtain ⟨t₀, c₀, hc₀, hwin, hout⟩ := exists_outermost hu hy huper hyper himm
    fun t t' n hn hy' hne => deriv_ne_zero_of_double h (heq t t' n hn hy')
      fun ⟨_, l, hl⟩ => hne l hl
  have hε := turning_ne_zero k
  set g : Fin 1 → ℝ → ℝ := fun _ t => turning k * descent c₀ (t - t₀) with hgdef
  have hgs : ContDiff ℝ ∞ fun t => descent c₀ (t - t₀) :=
    contDiff_descent_comp contDiff_const (contDiff_id.sub contDiff_const) fun _ => hc₀
  have hgp : Periodic (fun t => descent c₀ (t - t₀)) 1 := fun t => by
    simp only [add_sub_right_comm, periodic_descent c₀ (t - t₀)]
  -- the higher cosine lies strictly further out
  have hhigh : ∀ t t' (n : ℤ), u t = u t' + n → descent c₀ (t - t₀) = descent c₀ (t' - t₀) →
      (∀ l : ℤ, t' ≠ t + l) →
      (cos (2 * π * (t' - t₀)) < cos (2 * π * (t - t₀)) ∧ y t' < y t) ∨
        (cos (2 * π * (t - t₀)) < cos (2 * π * (t' - t₀)) ∧ y t < y t') := by
    intro t t' n hn hh hne
    rcases straddle_of_descent_eq hc₀ hh with ⟨l, hl⟩ | hlt
    · exact absurd (by linarith) (hne l)
    rcases lt_or_ge (cos (2 * π * (t - t₀))) c₀ with h1 | h1
    · have h2 : c₀ < cos (2 * π * (t' - t₀)) := by nlinarith
      exact Or.inr ⟨h1.trans h2, hout t' t n h2.le hn fun l hl =>
        hne (-l) (by push_cast; linarith)⟩
    · have h2 : cos (2 * π * (t' - t₀)) < c₀ := by nlinarith
      exact Or.inl ⟨h2.trans_le h1, hout t t' (-n) h1 (by push_cast; linarith) hne⟩
  have hg : Goldman.IsHeights c g := by
    refine ⟨fun _ => contDiff_const.mul hgs, fun _ t => ?_, fun i t j t' he hne hh => ?_⟩
    · simp only [hgdef, hgp t]
    fin_cases i; fin_cases j
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hlift t).trans
      ((congrArg Prod.fst he).trans (hlift t').symm))
    have hy' : y t = y t' := congrArg Prod.snd he
    rcases hhigh t t' n (mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith))
      (mul_left_cancel₀ hε hh) (fun l hl => hne ⟨rfl, l, hl⟩) with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
      linarith
  obtain ⟨r, hr⟩ := hg.exists_isGap h
  refine ⟨g, hg, r, hr, ?_⟩
  have hcos : ∀ w t : ℝ, cos (2 * π * (t + 1 - w)) = cos (2 * π * (t - w)) := fun w t => by
    rw [show 2 * π * (t + 1 - w) = 2 * π * (t - w) + 2 * π by ring, cos_add_two_pi]
  have hdcos : ∀ w t : ℝ, deriv (fun x => cos (2 * π * (x - w))) t =
      -sin (2 * π * (t - w)) * (2 * π) := fun w t => by
    simpa using ((((hasDerivAt_id t).sub_const w).const_mul (2 * π)).cos).deriv
  have hddesc : ∀ b w t : ℝ, |b| < 1 → cos (2 * π * (t - w)) ≠ b →
      deriv (fun x => turning k * descent b (x - w)) t ≠ 0 := fun b w t hb hne => by
    have hd : HasDerivAt (fun x => turning k * descent b (x - w)) _ t :=
      (((hasDerivAt_descent hb (t - w)).comp_sub_const t w)).const_mul (turning k)
    rw [hd.deriv]
    have := (one_sub_mul_cos_pos hb (t - w)).ne'
    simp [hε, this, sub_ne_zero.2 hne, Real.pi_ne_zero]
  -- first pull the curve straight across the annulus
  have hC₁ := isCoreFamily_solidCover (k := k) (U := fun _ t => u t)
    (Y := fun v t => (1 - v) * y t + v * cos (2 * π * (t - t₀)))
    (G := fun _ t => turning k * descent c₀ (t - t₀)) (hu.comp contDiff_snd)
    (((contDiff_const.sub contDiff_fst).mul (hy.comp contDiff_snd)).add (contDiff_fst.mul
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const)))))
    ((contDiff_const.mul hgs).comp contDiff_snd) (fun _ => huper)
    (fun v t => by simp only [hyper t, hcos]) (fun _ t => by simp only [hgp t])
    (fun _ _ t => by
      by_cases hu' : deriv u t = 0
      · exact Or.inr (Or.inr (hddesc c₀ t₀ t hc₀ fun he => hwin t he.ge hu'))
      · exact Or.inl hu')
    fun v hv t t' n hn hY hG => by
      by_contra hcon
      rcases hhigh t t' n hn (mul_left_cancel₀ hε hG) (fun l hl => hcon ⟨l, hl⟩) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv.2.eq_or_lt with rfl | hlt <;>
        nlinarith [mul_le_mul_of_nonneg_left h1.le hv.1]
  -- then straighten it along the annulus, turn it and centre it
  set γ : ℝ → ℝ := fun v => c₀ * Real.smoothTransition (1 - v) with hγdef
  have hγ : ContDiff ℝ ∞ γ :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hγlt : ∀ v, |γ v| < 1 := fun v => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)) hc₀
  have hsub : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 - (1 - q.1) * t₀ :=
    contDiff_snd.sub ((contDiff_const.sub contDiff_fst).mul contDiff_const)
  have hC₂ := isCoreFamily_solidCover (k := k) (U := fun v t => (1 - v) * u t + v * (k * t))
    (Y := fun v t => cos (2 * π * (t - (1 - v) * t₀)))
    (G := fun v t => turning k * descent (γ v) (t - (1 - v) * t₀))
    (((contDiff_const.sub contDiff_fst).mul (hu.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_const.mul contDiff_snd)))
    (Real.contDiff_cos.comp (contDiff_const.mul hsub))
    (contDiff_const.mul (contDiff_descent_comp (hγ.comp contDiff_fst) hsub fun q => hγlt q.1))
    (fun v t => by simp only [huper]; ring) (fun v t => by simp only [hcos])
    (fun v t => by simp only [add_sub_right_comm, periodic_descent (γ v) (t - (1 - v) * t₀)])
    (fun v _ t => by
      refine Or.inr ?_
      by_cases hs : sin (2 * π * (t - (1 - v) * t₀)) = 0
      · refine Or.inr (hddesc _ _ t (hγlt v) fun he => ?_)
        have := Real.sin_sq_add_cos_sq (2 * π * (t - (1 - v) * t₀))
        rw [hs, he] at this
        nlinarith [(abs_lt.1 (hγlt v)).1, (abs_lt.1 (hγlt v)).2]
      · exact Or.inl (by simp [hdcos, hs, Real.pi_ne_zero]))
    fun v _ t t' n _ hY hG => by
      rcases straddle_of_descent_eq (hγlt v) (mul_left_cancel₀ hε hG) with ⟨l, hl⟩ | hlt
      · exact ⟨l, by linarith⟩
      · rw [hY] at hlt
        exact absurd hlt (not_lt.2 (mul_self_nonneg _))
  obtain ⟨b₂, hb₂, hb₂0, hmem⟩ := hS
  have hE : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) = 3 := by simp
  obtain ⟨b₁, hb₁, hb₁0⟩ :=
    Fibred.IsCoreSystem.exists_isBandFamily hE (hC₁.2 1 (right_mem_Icc.2 zero_le_one))
  refine (FramedSkein.mk_mem_iff_of_isCoreFamily (S := S) ha hE hC₁ _ hb₁ (fun i t => ?_)
    hb₁0).2 ((FramedSkein.mk_mem_iff_of_isCoreFamily (S := S) ha hE hC₂ hb₁ hb₂ (fun i t => ?_)
    fun i t => ?_).2 hmem)
  · fin_cases i
    simp [Goldman.liftBands_apply, g, solidCover_apply, hlift, y]
  · rw [hb₁0]
    simp [γ, Real.smoothTransition.one, solidCover_apply]
  · rw [hb₂0]
    simp [windingCore, γ, Real.smoothTransition.zero, descent, solidCover_apply]

/-- Over a diagram of one curve on the annulus some knot lies in every submodule which contains
links along all the standard closed curves, the framing parameter being a unit. -/
theorem exists_mk_liftBands_mem (ha : IsUnit a)
    (hS : ∀ k : ℤ, ∃ (b : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      (∀ i t, b i (t, 0) = windingCore k t) ∧
      FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ b hb ∈ S)
    {c : Fin 1 → ℝ → Circle × ℝ} (h : Goldman.IsDiagram ((𝓡 1).prod 𝓘(ℝ, ℝ)) c) :
    ∃ (g : Fin 1 → ℝ → ℝ) (hg : Goldman.IsHeights c g) (r : ℝ) (hr : Goldman.IsGap c g r),
      FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ _
        (Goldman.isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S :=
  have ⟨k, _, hu, huper, hlift⟩ := exists_lift (h.contMDiff 0) (h.periodic 0)
  exists_mk_liftBands_mem_of_lift ha (hS k) h hu huper hlift

end Homfly.FramedAnnulus
