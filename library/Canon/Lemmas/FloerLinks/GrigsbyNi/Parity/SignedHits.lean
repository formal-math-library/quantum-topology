/-
A periodic angle passes every direction as often upwards as downwards.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.LocallyConstant.Basic
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Knot.AnnulusWinding

/-!
# Crossings of a level by a periodic function, and loops of winding number zero

A continuous periodic function passes the levels `a + 2 π j` upwards as often as downwards.  A
family of loops in the punctured plane that contains a loop avoiding the positive real axis lifts
to periodic angles.

## Main results

* `FloerLinks.GrigsbyNi.sum_crossingDirection_eq_zero`: the count.
* `FloerLinks.GrigsbyNi.exists_periodic_angle`: the periodic angle.
-/

open Filter Set
open scoped Topology Real

namespace FloerLinks.GrigsbyNi

noncomputable section

/-- A periodic continuous function crosses a lattice of levels upwards as often as downwards: if
`S` holds the times in `[a, a + T]` at which `θ` takes a value in `ℤ`, none at `a`, and at each of
them `θ` crosses upwards or downwards as `up` tells, then the directions add up to zero. -/
theorem sum_crossingDirection_eq_zero {θ : ℝ → ℝ} (hθ : Continuous θ) {a T : ℝ} (hT : 0 ≤ T)
    (hper : θ (a + T) = θ a) (S : Finset ℝ) (up : ℝ → Bool) (ha : a ∉ S) (hb : a + T ∉ S)
    (hin : ∀ t ∈ S, t ∈ Icc a (a + T))
    (hS : ∀ t ∈ Icc a (a + T), t ∈ S ↔ ∃ j : ℤ, θ t = j)
    (hup : ∀ t ∈ S, ∀ᶠ u in 𝓝 t, (u < t → if up t = true then θ u < θ t else θ t < θ u) ∧
      (t < u → if up t = true then θ t < θ u else θ u < θ t)) :
    ∑ t ∈ S, (if up t = true then (1 : ℤ) else -1) = 0 := by
  set G : ℝ → ℤ := fun u => ⌊θ u⌋ - ∑ t ∈ S, (if up t = true then (if t ≤ u then (1 : ℤ) else 0)
    else -(if t < u then (1 : ℤ) else 0)) with hG
  have hloc : ∀ u ∈ Icc a (a + T), ∀ᶠ w in 𝓝[Icc a (a + T)] u, G w = G u := by
    intro u hu
    have hoff : ∀ t ∈ S.erase u, ∀ᶠ w in 𝓝 u, (t ≤ w ↔ t ≤ u) ∧ (t < w ↔ t < u) := by
      intro t ht
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase ht) with h | h
      · filter_upwards [lt_mem_nhds h] with w hw
        exact ⟨iff_of_true hw.le h.le, iff_of_true hw h⟩
      · filter_upwards [gt_mem_nhds h] with w hw
        exact ⟨iff_of_false (not_le.2 hw) (not_le.2 h), iff_of_false (not_lt.2 hw.le) (not_lt.2 h.le)⟩
    have hoff' : ∀ᶠ w in 𝓝 u, ∀ t ∈ S.erase u, (t ≤ w ↔ t ≤ u) ∧ (t < w ↔ t < u) :=
      (S.erase u).eventually_all.2 hoff
    have hsum : ∀ w, (∀ t ∈ S.erase u, (t ≤ w ↔ t ≤ u) ∧ (t < w ↔ t < u)) →
        ∀ (p : ℤ), (u ∈ S → p = (if up u = true then (if u ≤ w then (1 : ℤ) else 0)
            else -(if u < w then (1 : ℤ) else 0)) -
              (if up u = true then (if u ≤ u then (1 : ℤ) else 0)
            else -(if u < u then (1 : ℤ) else 0))) → (u ∉ S → p = 0) →
        (∑ t ∈ S, (if up t = true then (if t ≤ w then (1 : ℤ) else 0)
          else -(if t < w then (1 : ℤ) else 0))) =
        (∑ t ∈ S, (if up t = true then (if t ≤ u then (1 : ℤ) else 0)
          else -(if t < u then (1 : ℤ) else 0))) + p := by
      intro w hw p hp hp'
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      by_cases huS : u ∈ S
      · rw [Finset.sum_eq_single u, hp huS]
        · intro t ht htu
          obtain ⟨h1, h2⟩ := hw t (Finset.mem_erase.2 ⟨htu, ht⟩)
          simp only [h1, h2, sub_self]
        · exact fun h => absurd huS h
      · rw [hp' huS, Finset.sum_eq_zero]
        intro t ht
        obtain ⟨h1, h2⟩ := hw t (Finset.mem_erase.2 ⟨fun h => huS (h ▸ ht), ht⟩)
        simp only [h1, h2, sub_self]
    by_cases huS : u ∈ S
    · obtain ⟨j, hj⟩ := (hS u hu).1 huS
      have hnear : ∀ᶠ w in 𝓝 u, θ w ∈ Ioo ((j : ℝ) - 1) (j + 1) :=
        hθ.continuousAt.eventually (Ioo_mem_nhds (by rw [hj]; linarith) (by rw [hj]; linarith))
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hnear, hoff', hup u huS] with w hw hwo ⟨hlt, hgt⟩
      rw [hj] at hlt hgt
      have hfl : ∀ {x : ℝ}, x ∈ Ioo ((j : ℝ) - 1) (j + 1) →
          ⌊x⌋ = if (j : ℝ) ≤ x then j else j - 1 := by
        intro x hx
        split_ifs with h <;> rw [Int.floor_eq_iff] <;> push_cast <;>
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [hG]
      rw [hsum w hwo (⌊θ w⌋ - ⌊θ u⌋) ?_ fun h => absurd huS h]
      · ring
      intro _
      rw [hfl hw, hj, Int.floor_intCast]
      rcases lt_trichotomy w u with h | rfl | h
      · have h1 := hlt h
        cases hupu : up u
        · rw [hupu, if_neg (by decide)] at h1
          rw [if_pos h1.le, if_neg (by decide), if_neg (not_lt.2 h.le), if_neg (by decide),
            if_neg (lt_irrefl u)]
          ring
        · rw [hupu, if_pos rfl] at h1
          rw [if_neg (not_le.2 h1), if_pos rfl, if_neg (not_le.2 h), if_pos rfl, if_pos le_rfl]
          ring
      · rw [if_pos hj.ge]
        cases up w <;> simp
      · have h1 := hgt h
        cases hupu : up u
        · rw [hupu, if_neg (by decide)] at h1
          rw [if_neg (not_le.2 h1), if_neg (by decide), if_pos h, if_neg (by decide),
            if_neg (lt_irrefl u)]
          ring
        · rw [hupu, if_pos rfl] at h1
          rw [if_pos h1.le, if_pos rfl, if_pos h.le, if_pos rfl, if_pos le_rfl]
          ring
    · have hne : ∀ j : ℤ, θ u ≠ j := fun j hj => huS ((hS u hu).2 ⟨j, hj⟩)
      have hnear : ∀ᶠ w in 𝓝 u, θ w ∈ Ioo (⌊θ u⌋ : ℝ) (⌊θ u⌋ + 1) :=
        hθ.continuousAt.eventually (Ioo_mem_nhds
          ((Int.floor_le _).lt_of_ne fun h => hne _ h.symm) (Int.lt_floor_add_one _))
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hnear, hoff'] with w hw hwo
      simp only [hG]
      rw [hsum w hwo 0 (fun h => absurd h huS) (fun _ => rfl), add_zero,
        Int.floor_eq_iff.2 ⟨hw.1.le, hw.2⟩]
  have hconst : G (a + T) = G a := by
    have hl : IsLocallyConstant fun u : Icc a (a + T) => G u := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro u
      rw [nhds_subtype_eq_comap_nhdsWithin]
      exact (hloc u u.2).comap _
    have : PreconnectedSpace (Icc a (a + T)) := Subtype.preconnectedSpace isPreconnected_Icc
    exact hl.apply_eq_of_preconnectedSpace ⟨a + T, by simp [hT]⟩ ⟨a, by simp [hT]⟩
  simp only [hG, hper] at hconst
  rw [sub_right_inj] at hconst
  have h0 : ∀ t ∈ S, (if up t = true then (if t ≤ a then (1 : ℤ) else 0)
      else -(if t < a then (1 : ℤ) else 0)) = 0 := by
    intro t ht
    have : a < t := (hin t ht).1.lt_of_ne fun h => ha (h ▸ ht)
    simp [not_le.2 this, not_lt.2 this.le]
  have h1 : ∀ t ∈ S, (if up t = true then (if t ≤ a + T then (1 : ℤ) else 0)
      else -(if t < a + T then (1 : ℤ) else 0)) = if up t = true then 1 else -1 := by
    intro t ht
    have : t < a + T := (hin t ht).2.lt_of_ne fun h => hb (h ▸ ht)
    simp [this, this.le]
  rwa [Finset.sum_eq_zero h0, Finset.sum_congr rfl h1] at hconst

/-- A family of loops in the punctured plane, one of which avoids the positive real axis, lifts
to angles of period `2π`. -/
theorem exists_periodic_angle (H : ℝ × ℝ → ℂ) (hH : Continuous H) (hne : ∀ p, H p ≠ 0)
    (hper : ∀ s t, H (s, t + 2 * π) = H (s, t))
    (havoid : ∀ t, (H (0, t)).im = 0 → (H (0, t)).re < 0) :
    ∃ θ : ℝ × ℝ → ℝ, Continuous θ ∧
      (∀ p, H p = ‖H p‖ * Complex.exp (θ p * Complex.I)) ∧
      ∀ s t, θ (s, t + 2 * π) = θ (s, t) := by
  have hbase : Complex.exp (Complex.log (H (0, 0))) = (⟨H, hH⟩ : C(ℝ × ℝ, ℂ)) (0, 0) :=
    Complex.exp_log (hne _)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨H, hH⟩ : C(ℝ × ℝ, ℂ))
      (a₀ := ((0 : ℝ), (0 : ℝ))) (e₀ := Complex.log (H (0, 0))) hbase (fun a => by simpa using hne a)
  have hF' : ∀ p, Complex.exp (F p) = H p := fun p => congrFun hF p
  refine ⟨fun p => (F p).im, Complex.continuous_im.comp F.continuous, fun p => ?_, fun s t => ?_⟩
  · rw [← hF', Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im _).symm
  · -- on the loop that avoids the axis the increment is zero
    have hexp : ∀ x : ℝ × ℝ, Circle.exp (F (x.1, x.2 + 2 * π)).im = Circle.exp (F x).im := by
      intro x
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((hF' (x.1, x.2 + 2 * π)).trans ((hper x.1 x.2).trans (hF' x).symm))
      rw [Circle.exp_eq_exp]
      exact ⟨k, by rw [hk]; simp⟩
    have hzero : (F ((0 : ℝ), (0 : ℝ) + 2 * π)).im = (F (0, 0)).im := by
      have hK : Continuous fun u : ℝ => Complex.arg (-H (0, u)) := by
        refine continuous_iff_continuousAt.2 fun u => ?_
        refine ContinuousAt.comp' (Complex.continuousAt_arg ?_) (by fun_prop)
        rw [Complex.mem_slitPlane_iff]
        by_cases him : (H (0, u)).im = 0
        · exact Or.inl (by rw [Complex.neg_re]; linarith [havoid u him])
        · exact Or.inr (by rwa [Complex.neg_im, neg_ne_zero])
      obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := ℝ)
        (F := fun u => (F (0, u)).im) (G := fun u => Complex.arg (-H (0, u)) + π)
        (by fun_prop) (hK.add continuous_const) fun u => by
          refine Subtype.ext ?_
          rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
            Complex.exp_pi_mul_I]
          have h1 : (‖H (0, u)‖ : ℂ) * Complex.exp ((F (0, u)).im * Complex.I) = H (0, u) := by
            conv_rhs => rw [← hF', ← Complex.re_add_im (F (0, u)), Complex.exp_add]
            rw [← hF', Complex.norm_exp, Complex.ofReal_exp]
          have h2 := Complex.norm_mul_exp_arg_mul_I (-H (0, u))
          rw [norm_neg] at h2
          refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne (0, u)))) ?_
          rw [h1, ← mul_assoc, h2]
          ring
      rw [hm (0 + 2 * π), hm 0, hper]
    exact congrFun (Circle.eq_of_exp_eq (F := fun x : ℝ × ℝ => (F (x.1, x.2 + 2 * π)).im)
      (G := fun x => (F x).im) (by fun_prop) (by fun_prop) hexp (0, 0) hzero) (s, t)

/-- At a time at which the sine of a continuous angle vanishes with a derivative of known sign,
and its cosine is positive, the angle crosses the level in that direction. -/
theorem eventually_crossing {θ : ℝ → ℝ} {t : ℝ} {j : ℤ} {f : ℝ → ℝ} {f' : ℝ} (up : Bool)
    (hθ : ContinuousAt θ t) (hj : θ t = j * (2 * π))
    (hpos : ∀ᶠ u in 𝓝 t, ∃ r > 0, f u = r * Real.sin (θ u)) (hf : HasDerivAt f f' t)
    (hup : if up = true then 0 < f' else f' < 0) :
    ∀ᶠ u in 𝓝 t, (u < t → if up = true then θ u < θ t else θ t < θ u) ∧
      (t < u → if up = true then θ t < θ u else θ u < θ t) := by
  have hf0 : f t = 0 := by
    obtain ⟨r, -, hr⟩ := hpos.self_of_nhds
    rw [hr, hj, show (j : ℝ) * (2 * π) = ((2 * j : ℤ) : ℝ) * π by push_cast; ring,
      Real.sin_int_mul_pi, mul_zero]
  have hne : f' ≠ 0 := by cases up <;> simp at hup <;> linarith
  have hslope : ∀ᶠ u in 𝓝[≠] t, 0 < f' * slope f t u := by
    have h : Tendsto (fun u => f' * slope f t u) (𝓝[≠] t) (𝓝 (f' * f')) :=
      tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.1 hf)
    exact h.eventually (lt_mem_nhds (mul_self_pos.2 hne))
  rw [eventually_nhdsWithin_iff] at hslope
  have hnear : ∀ᶠ u in 𝓝 t, θ u - θ t ∈ Ioo (-π) π :=
    (hθ.sub continuousAt_const).eventually
      (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [hpos, hslope, hnear] with u ⟨r, hr, hfu⟩ hs hn
  have key : u ≠ t → (0 < f' * (u - t) → θ t < θ u) ∧ (f' * (u - t) < 0 → θ u < θ t) := by
    intro hut
    have h1 := hs hut
    rw [slope_def_field, hf0, sub_zero, hfu] at h1
    have hsin : Real.sin (θ u) = Real.sin (θ u - θ t) := by
      rw [hj, Real.sin_sub_int_mul_two_pi]
    rw [hsin] at h1
    have h3 : 0 < f' * (u - t) * (r * Real.sin (θ u - θ t)) := by
      have h4 := mul_pos h1 (mul_self_pos.2 (sub_ne_zero.2 hut))
      field_simp at h4
      linarith [h4]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · by_contra hle
      have hs' : Real.sin (θ u - θ t) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hn.1.le
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hs']
    · by_contra hle
      have hs' : 0 ≤ Real.sin (θ u - θ t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hn.2.le
      nlinarith [mul_nonneg hr.le hs']
  constructor <;> intro h <;> cases up <;> simp at hup ⊢ <;>
    obtain ⟨k1, k2⟩ := key (by first | exact h.ne | exact h.ne') <;>
    first | exact k1 (by nlinarith) | exact k2 (by nlinarith)

end

end FloerLinks.GrigsbyNi
