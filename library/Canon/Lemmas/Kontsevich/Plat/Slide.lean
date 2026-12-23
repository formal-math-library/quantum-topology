/-
The holonomy of a slab in which one strand slides along the real axis.
-/
import Canon.Lemmas.Kontsevich.Plat.HalfTurn
import Canon.Lemmas.Kontsevich.Plat.SlabModel
import Canon.Lemmas.Kontsevich.Plat.SlidePerturb

/-!
# The holonomy of a slide

In a slab of a picture one edge `e` slides along the real axis while all the other edges stand
still at real points (`Kontsevich.Invariance.Picture.IsSlideOn`).  The forms of the slab are
then the forms of the chords from the moving point to the fixed points.  Suppose that the fixed
points are of three kinds: a cluster of points, a partner `f`, and points far away on the other
side of the partner, and that the edge slides from the cluster to the partner.  If the cluster
is small against its distance from the path, and the path is short against its distance from
the far points, the holonomy of the slab is asymptotically that of the connection with the two
forms `ζ'/ζ` and `ζ'/(ζ - 1)`, and so the associator between two exponentials.

## Main definitions

* `Kontsevich.Invariance.Picture.IsSlideOn`: on an open set of heights one edge slides along
  the real axis and the others stand still.
* `Kontsevich.Plat.slideModelForm`: the forms of the model of a slide.

## Main statements

* `Kontsevich.Plat.asympEq_slabHol_of_isSlideOn_up`: the holonomy of a slide from a cluster to
  a partner is asymptotically `exp (log v B) Φ(A, B) exp (-log u A)`, where `A` is the sum of
  the elements of the pairs of the sliding edge and an edge of the cluster and `B` that of the
  pair of the sliding edge and its partner.
* `Kontsevich.Plat.asympEq_slabHol_of_isSlideOn_down`: the holonomy of a slide from a partner
  to a cluster is asymptotically `exp (log u A) Φ(B, A) exp (-log v B)`.
* `Kontsevich.Plat.asympEq_slabHol_chordLetter_of_isSlideOn_up`,
  `Kontsevich.Plat.asympEq_slabHol_chordLetter_of_isSlideOn_down`: the same in the algebra of
  chord diagrams on the edges, for the chords scaled by a constant.
-/

open MeasureTheory Set Filter Topology KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture

variable {M : Picture} {e : Fin M.c} {I : Set ℝ} {z z' : ℝ → ℝ} {y : Fin M.c → ℝ}

/-- On the open set `I` of heights the edge `e` of the picture slides along the real axis: at
the height `t` it is at the real point `z t`, where `z` is a function on the line with the
continuous derivative `z'`, and every other edge `g` stands still at the real point `y g`. -/
structure IsSlideOn (M : Picture) (e : Fin M.c) (I : Set ℝ) (z z' : ℝ → ℝ)
    (y : Fin M.c → ℝ) : Prop where
  /-- The set of heights is open. -/
  isOpen : IsOpen I
  /-- The position of the sliding edge. -/
  pos_slide : ∀ t ∈ I, M.pos e t = (z t : ℂ)
  /-- The other edges stand still. -/
  pos_still : ∀ g, g ≠ e → ∀ t ∈ I, M.pos g t = (y g : ℂ)
  /-- The derivative of the position of the sliding edge. -/
  hasDerivAt : ∀ t, HasDerivAt z (z' t) t
  /-- The velocity of the sliding edge is continuous. -/
  continuous : Continuous z'

namespace IsSlideOn

/-- The velocity of the sliding edge at a height of the slide. -/
theorem deriv_pos_slide (h : M.IsSlideOn e I z z' y) {t : ℝ} (ht : t ∈ I) :
    deriv (M.pos e) t = (z' t : ℂ) :=
  ((h.hasDerivAt t).ofReal_comp.congr_of_eventuallyEq
    (Filter.eventually_of_mem (h.isOpen.mem_nhds ht) h.pos_slide)).deriv

/-- The velocity of an edge that stands still vanishes at a height of the slide. -/
theorem deriv_pos_still (h : M.IsSlideOn e I z z' y) {g : Fin M.c} (hg : g ≠ e) {t : ℝ}
    (ht : t ∈ I) : deriv (M.pos g) t = 0 :=
  ((hasDerivAt_const t (y g : ℂ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (h.isOpen.mem_nhds ht) (h.pos_still g hg))).deriv

/-- The form of a pair of the sliding edge and an edge that stands still is the form of the
chord from the moving point to the fixed point. -/
theorem form_of_mem (h : M.IsSlideOn e I z z' y) {g : Fin M.c} (hg : g ≠ e)
    {q : Fin M.c × Fin M.c} (hq : q = (e, g) ∨ q = (g, e)) {t : ℝ} (ht : t ∈ I) :
    M.form q t = Plat.slideForm z z' (y g) t := by
  rw [Plat.slideForm_eq]
  rcases hq with rfl | rfl
  · show (deriv (M.pos e) t - deriv (M.pos g) t) / (M.pos e t - M.pos g t) = _
    rw [h.deriv_pos_slide ht, h.deriv_pos_still hg ht, h.pos_slide t ht, h.pos_still g hg t ht,
      sub_zero]
  · show (deriv (M.pos g) t - deriv (M.pos e) t) / (M.pos g t - M.pos e t) = _
    rw [h.deriv_pos_slide ht, h.deriv_pos_still hg ht, h.pos_slide t ht, h.pos_still g hg t ht,
      zero_sub, ← neg_sub (z t : ℂ), neg_div_neg_eq]

/-- The form of a pair of edges that stand still, or of an edge with itself, vanishes at the
heights of the slide. -/
theorem form_eq_zero (h : M.IsSlideOn e I z z' y) {q : Fin M.c × Fin M.c}
    (hq : (q.1 ≠ e ∧ q.2 ≠ e) ∨ q.1 = q.2) {t : ℝ} (ht : t ∈ I) : M.form q t = 0 := by
  show (deriv (M.pos q.1) t - deriv (M.pos q.2) t) / (M.pos q.1 t - M.pos q.2 t) = 0
  rcases hq with ⟨h1, h2⟩ | h12
  · rw [h.deriv_pos_still h1 ht, h.deriv_pos_still h2 ht, sub_zero, zero_div]
  · rw [h12, sub_self, zero_div]

end IsSlideOn

end Picture

end Invariance

namespace Plat

open Invariance

section Model

variable {c : ℕ}

/-- The forms of the model of a slide of the edge `e` from a cluster `In` of edges to the
partner `f`: the form of the chord from the moving point to the point `x₀` for the pairs of `e`
and an edge of the cluster, the form of the chord to the point `x₁` for the pair of `e` and
`f`, and zero for every other pair. -/
def slideModelForm (e f : Fin c) (In : Finset (Fin c)) (z z' : ℝ → ℝ) (x₀ x₁ : ℝ)
    (q : Fin c × Fin c) (t : ℝ) : ℂ :=
  (if (q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In) then 1 else 0) * slideForm z z' x₀ t +
    (if q = (e, f) ∨ q = (f, e) then 1 else 0) * slideForm z z' x₁ t

variable {e f : Fin c} {In : Finset (Fin c)} {z z' : ℝ → ℝ} {x₀ x₁ : ℝ}

/-- The model form of a pair of the sliding edge and an edge of the cluster. -/
theorem slideModelForm_of_mem (heIn : e ∉ In) (hfIn : f ∉ In) {g : Fin c} (hg : g ∈ In)
    {q : Fin c × Fin c} (hq : q = (e, g) ∨ q = (g, e)) :
    slideModelForm e f In z z' x₀ x₁ q = slideForm z z' x₀ := by
  have hge : g ≠ e := fun hh => heIn (hh ▸ hg)
  have hgf : g ≠ f := fun hh => hfIn (hh ▸ hg)
  funext t
  unfold slideModelForm
  rcases hq with rfl | rfl
  · rw [if_pos (Or.inl ⟨rfl, hg⟩), if_neg, one_mul, zero_mul, add_zero]
    rintro (hh | hh)
    · exact hgf (Prod.mk.inj hh).2
    · exact hge (Prod.mk.inj hh).2
  · rw [if_pos (Or.inr ⟨rfl, hg⟩), if_neg, one_mul, zero_mul, add_zero]
    rintro (hh | hh)
    · exact hge (Prod.mk.inj hh).1
    · exact hgf (Prod.mk.inj hh).1

/-- The model form of the pair of the sliding edge and its partner. -/
theorem slideModelForm_partner (hef : e ≠ f) (hfIn : f ∉ In) {q : Fin c × Fin c}
    (hq : q = (e, f) ∨ q = (f, e)) :
    slideModelForm e f In z z' x₀ x₁ q = slideForm z z' x₁ := by
  funext t
  unfold slideModelForm
  rw [if_pos hq, if_neg, zero_mul, zero_add, one_mul]
  rcases hq with rfl | rfl
  · rintro (⟨-, hh⟩ | ⟨hh, -⟩)
    · exact hfIn hh
    · exact hef hh.symm
  · rintro (⟨hh, -⟩ | ⟨-, hh⟩)
    · exact hef hh.symm
    · exact hfIn hh

/-- The model form of a pair that is neither the sliding edge with an edge of the cluster nor
the sliding edge with its partner vanishes. -/
theorem slideModelForm_eq_zero {q : Fin c × Fin c}
    (h1 : ¬((q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In))) (h2 : ¬(q = (e, f) ∨ q = (f, e))) :
    slideModelForm e f In z z' x₀ x₁ q = 0 := by
  funext t
  unfold slideModelForm
  rw [if_neg h1, if_neg h2, zero_mul, zero_mul, add_zero, Pi.zero_apply]

end Model

section Estimates

/-- A path with a nonnegative velocity on an interval stays between its values at the ends. -/
theorem le_and_le_of_deriv_nonneg {z z' : ℝ → ℝ} {a b : ℝ}
    (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t) (h0 : ∀ t ∈ Icc b a, 0 ≤ z' t) {t : ℝ}
    (ht : t ∈ Icc b a) : z b ≤ z t ∧ z t ≤ z a := by
  have hmono : MonotoneOn z (Icc b a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc b a)
      (fun s hs => (hz s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hz s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => by
        rw [(hz s (interior_subset hs)).deriv]
        exact h0 s (interior_subset hs)
  have hab : b ≤ a := ht.1.trans ht.2
  exact ⟨hmono (left_mem_Icc.2 hab) ht ht.1, hmono ht (right_mem_Icc.2 hab) ht.2⟩

/-- A path with a nonpositive velocity on an interval stays between its values at the ends. -/
theorem le_and_le_of_deriv_nonpos {z z' : ℝ → ℝ} {a b : ℝ}
    (hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t) (h0 : ∀ t ∈ Icc b a, z' t ≤ 0) {t : ℝ}
    (ht : t ∈ Icc b a) : z a ≤ z t ∧ z t ≤ z b := by
  have hanti : AntitoneOn z (Icc b a) :=
    antitoneOn_of_deriv_nonpos (convex_Icc b a)
      (fun s hs => (hz s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hz s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => by
        rw [(hz s (interior_subset hs)).deriv]
        exact h0 s (interior_subset hs)
  have hab : b ≤ a := ht.1.trans ht.2
  exact ⟨hanti ht (right_mem_Icc.2 hab) ht.2, hanti (left_mem_Icc.2 hab) ht ht.1⟩

variable {M : Picture} {e f : Fin M.c} {In : Finset (Fin M.c)} {I : Set ℝ} {z z' : ℝ → ℝ}
  {y : Fin M.c → ℝ} {a b x₀ d₀ d₁ zlo zhi : ℝ}

/-- **The forms of a slide are close to the forms of its model.**  Let the heights strictly
between `b` and `a` be heights of a slide of the edge `e`, monotone between the points `zlo` and
`zhi`, let the edges of the cluster `In` stand to the left of `zlo - d₀`, as does the point
`x₀`, let the partner `f` stand to the right of `zhi`, and every other edge to the right of
`zhi + d₁`.  Then the forms of the picture and of the model are integrable over `[b, a]`; the
integrals of the absolute values of the model forms are at most the sum of the absolute values
of the logarithms of `(zlo - x₀) / (y f - x₀)` and `(y f - zhi) / (y f - x₀)`; and the
integrals of the absolute values of the differences of the forms and the model forms are at
most the sum of the `2 |y g - x₀| / d₀` over the edges `g` of the cluster plus
`(zhi - zlo) / d₁`. -/
theorem integral_norm_form_sub_slideModelForm_le (h : M.IsSlideOn e I z z' y) (hef : e ≠ f)
    (heIn : e ∉ In) (hfIn : f ∉ In) (hab : b ≤ a) (hI : Ioo b a ⊆ I)
    (hcase : ((∀ t ∈ Icc b a, 0 ≤ z' t) ∧ z b = zlo ∧ z a = zhi) ∨
      ((∀ t ∈ Icc b a, z' t ≤ 0) ∧ z b = zhi ∧ z a = zlo))
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hx₀ : x₀ + d₀ ≤ zlo) (hx₁ : zhi < y f)
    (hin : ∀ g ∈ In, y g + d₀ ≤ zlo) (hout : ∀ g, g ≠ e → g ≠ f → g ∉ In → zhi + d₁ ≤ y g)
    (q : Fin M.c × Fin M.c) :
    IntervalIntegrable (M.form q) volume b a ∧
      IntervalIntegrable (slideModelForm e f In z z' x₀ (y f) q) volume b a ∧
      ∫ s in b..a, ‖slideModelForm e f In z z' x₀ (y f) q s‖ ≤
        -Real.log ((zlo - x₀) / (y f - x₀)) - Real.log ((y f - zhi) / (y f - x₀)) ∧
      ∫ s in b..a, ‖M.form q s - slideModelForm e f In z z' x₀ (y f) q s‖ ≤
        ∑ g ∈ In, 2 * |(y g - x₀) / d₀| + (zhi - zlo) / d₁ := by
  have hz : ∀ t ∈ Icc b a, HasDerivAt z (z' t) t := fun t _ => h.hasDerivAt t
  have hz' : ContinuousOn z' (Icc b a) := h.continuous.continuousOn
  -- the path runs between `zlo` and `zhi`
  have hrange : ∀ t ∈ Icc b a, zlo ≤ z t ∧ z t ≤ zhi := by
    rcases hcase with ⟨h0, hb, ha⟩ | ⟨h0, hb, ha⟩
    · intro t ht
      have := le_and_le_of_deriv_nonneg hz h0 ht
      rwa [hb, ha] at this
    · intro t ht
      have := le_and_le_of_deriv_nonpos hz h0 ht
      rwa [hb, ha] at this
  have hmono : (∀ t ∈ Icc b a, 0 ≤ z' t) ∨ ∀ t ∈ Icc b a, z' t ≤ 0 :=
    hcase.imp (fun h => h.1) fun h => h.1
  have hza := hrange a (right_mem_Icc.2 hab)
  have hzb := hrange b (left_mem_Icc.2 hab)
  have hlohi : zlo ≤ zhi := hzb.1.trans hzb.2
  have hzab : |z a - z b| = zhi - zlo := by
    rcases hcase with ⟨-, hb, ha⟩ | ⟨-, hb, ha⟩
    · rw [hb, ha, abs_of_nonneg (sub_nonneg.2 hlohi)]
    · rw [hb, ha, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlohi)]
  -- the two logarithms
  have hx₀lo : x₀ < zlo := by linarith
  have h01 : x₀ < y f := by linarith
  have hUlog : Real.log ((zlo - x₀) / (y f - x₀)) =
      Real.log (zlo - x₀) - Real.log (y f - x₀) :=
    Real.log_div (sub_pos.2 hx₀lo).ne' (sub_pos.2 h01).ne'
  have hVlog : Real.log ((y f - zhi) / (y f - x₀)) =
      Real.log (y f - zhi) - Real.log (y f - x₀) :=
    Real.log_div (sub_pos.2 hx₁).ne' (sub_pos.2 h01).ne'
  have hU0 : Real.log ((zlo - x₀) / (y f - x₀)) ≤ 0 :=
    Real.log_nonpos (div_nonneg (sub_pos.2 hx₀lo).le (sub_pos.2 h01).le)
      ((div_le_one (sub_pos.2 h01)).2 (by linarith))
  have hV0 : Real.log ((y f - zhi) / (y f - x₀)) ≤ 0 :=
    Real.log_nonpos (div_nonneg (sub_pos.2 hx₁).le (sub_pos.2 h01).le)
      ((div_le_one (sub_pos.2 h01)).2 (by linarith))
  have hsum0 : 0 ≤ ∑ g ∈ In, 2 * |(y g - x₀) / d₀| :=
    Finset.sum_nonneg fun g _ => mul_nonneg zero_le_two (abs_nonneg _)
  have hη0 : 0 ≤ ∑ g ∈ In, 2 * |(y g - x₀) / d₀| + (zhi - zlo) / d₁ :=
    add_nonneg hsum0 (div_nonneg (sub_nonneg.2 hlohi) hd₁.le)
  let P : Fin M.c × Fin M.c → Prop := fun q =>
    IntervalIntegrable (M.form q) volume b a ∧
      IntervalIntegrable (slideModelForm e f In z z' x₀ (y f) q) volume b a ∧
      ∫ s in b..a, ‖slideModelForm e f In z z' x₀ (y f) q s‖ ≤
        -Real.log ((zlo - x₀) / (y f - x₀)) - Real.log ((y f - zhi) / (y f - x₀)) ∧
      ∫ s in b..a, ‖M.form q s - slideModelForm e f In z z' x₀ (y f) q s‖ ≤
        ∑ g ∈ In, 2 * |(y g - x₀) / d₀| + (zhi - zlo) / d₁
  -- the pairs whose forms vanish
  have zero_case : ∀ q : Fin M.c × Fin M.c, ((q.1 ≠ e ∧ q.2 ≠ e) ∨ q.1 = q.2) →
      slideModelForm e f In z z' x₀ (y f) q = 0 → P q := by
    intro q hq hmodel
    have hform : EqOn (fun _ => (0 : ℂ)) (M.form q) (uIoo b a) := fun t ht => by
      rw [uIoo_of_le hab] at ht
      exact (h.form_eq_zero hq (hI ht)).symm
    have hint : IntervalIntegrable (M.form q) volume b a :=
      (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo hform
    refine ⟨hint, ?_, ?_, ?_⟩
    · rw [hmodel]
      exact intervalIntegrable_const
    · rw [hmodel]
      simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero]
      linarith
    · have e0 : ∫ s in b..a, ‖M.form q s - slideModelForm e f In z z' x₀ (y f) q s‖ =
          ∫ _ in b..a, (0 : ℝ) :=
        intervalIntegral.integral_congr_uIoo fun t ht => by
          show ‖M.form q t - slideModelForm e f In z z' x₀ (y f) q t‖ = 0
          rw [← hform ht, hmodel, Pi.zero_apply, sub_zero, norm_zero]
      rw [e0, intervalIntegral.integral_zero]
      exact hη0
  -- the pairs of the sliding edge and an edge that stands still
  have mixed_case : ∀ g : Fin M.c, g ≠ e → ∀ q : Fin M.c × Fin M.c,
      (q = (e, g) ∨ q = (g, e)) → P q := by
    intro g hge q hq
    have hform : EqOn (slideForm z z' (y g)) (M.form q) (uIoo b a) := fun t ht => by
      rw [uIoo_of_le hab] at ht
      exact (h.form_of_mem hge hq (hI ht)).symm
    by_cases hgIn : g ∈ In
    · -- an edge of the cluster
      have hyg : ∀ t ∈ Icc b a, y g < z t ∧ x₀ < z t := fun t ht =>
        ⟨by linarith [hin g hgIn, (hrange t ht).1], by linarith [(hrange t ht).1]⟩
      have hint : IntervalIntegrable (M.form q) volume b a :=
        (intervalIntegrable_slideForm hab hz hz' fun t ht => (hyg t ht).1.ne').congr_uIoo hform
      have hint0 : IntervalIntegrable (slideForm z z' x₀) volume b a :=
        intervalIntegrable_slideForm hab hz hz' fun t ht => (hyg t ht).2.ne'
      show IntervalIntegrable (M.form q) volume b a ∧ _
      rw [slideModelForm_of_mem heIn hfIn hgIn hq]
      refine ⟨hint, hint0, ?_, ?_⟩
      · rw [integral_norm_slideForm hab hz hz' hmono (Or.inl fun t ht => (hyg t ht).2)]
        have hnn : 0 ≤ Real.log (zhi - x₀) - Real.log (zlo - x₀) :=
          sub_nonneg.2 (Real.log_le_log (sub_pos.2 hx₀lo) (by linarith))
        have h1 : |Real.log (z a - x₀) - Real.log (z b - x₀)| =
            Real.log (zhi - x₀) - Real.log (zlo - x₀) := by
          rcases hcase with ⟨-, hb, ha⟩ | ⟨-, hb, ha⟩
          · rw [hb, ha, abs_of_nonneg hnn]
          · rw [hb, ha, abs_sub_comm, abs_of_nonneg hnn]
        have h2 : Real.log (zhi - x₀) ≤ Real.log (y f - x₀) :=
          Real.log_le_log (by linarith) (by linarith)
        rw [h1, hUlog]
        linarith
      · have e0 : ∫ s in b..a, ‖M.form q s - slideForm z z' x₀ s‖ =
            ∫ s in b..a, ‖slideForm z z' (y g) s - slideForm z z' x₀ s‖ :=
          intervalIntegral.integral_congr_uIoo fun t ht => by
            show ‖M.form q t - slideForm z z' x₀ t‖ = _
            rw [← hform ht]
        rw [e0]
        refine (integral_norm_slideForm_sub_le hab hz hz' hmono (Or.inl hyg) hd₀
          ?_ ?_ ?_ ?_).trans ?_
        · exact le_trans (by linarith [hin g hgIn, hza.1]) (le_abs_self _)
        · exact le_trans (by linarith [hza.1]) (le_abs_self _)
        · exact le_trans (by linarith [hin g hgIn, hzb.1]) (le_abs_self _)
        · exact le_trans (by linarith [hzb.1]) (le_abs_self _)
        · have e1 : 2 * |y g - x₀| / d₀ = 2 * |(y g - x₀) / d₀| := by
            rw [abs_div, abs_of_pos hd₀, mul_div_assoc]
          rw [e1]
          exact le_add_of_le_of_nonneg
            (Finset.single_le_sum (f := fun g => 2 * |(y g - x₀) / d₀|)
              (fun g _ => mul_nonneg zero_le_two (abs_nonneg _)) hgIn)
            (div_nonneg (sub_nonneg.2 hlohi) hd₁.le)
    · by_cases hgf : g = f
      · -- the partner
        rw [hgf] at hq hform
        have hside : ∀ t ∈ Icc b a, z t < y f := fun t ht => (hrange t ht).2.trans_lt hx₁
        have hint1 : IntervalIntegrable (slideForm z z' (y f)) volume b a :=
          intervalIntegrable_slideForm hab hz hz' fun t ht => (hside t ht).ne
        show IntervalIntegrable (M.form q) volume b a ∧ _
        rw [slideModelForm_partner hef hfIn hq]
        refine ⟨hint1.congr_uIoo hform, hint1, ?_, ?_⟩
        · rw [integral_norm_slideForm hab hz hz' hmono (Or.inr hside)]
          have e1 : ∀ w : ℝ, Real.log (w - y f) = Real.log (y f - w) := fun w => by
            rw [← neg_sub, Real.log_neg_eq_log]
          have hnn : 0 ≤ Real.log (y f - zlo) - Real.log (y f - zhi) :=
            sub_nonneg.2 (Real.log_le_log (sub_pos.2 hx₁) (by linarith))
          have h1 : |Real.log (z a - y f) - Real.log (z b - y f)| =
              Real.log (y f - zlo) - Real.log (y f - zhi) := by
            rw [e1, e1]
            rcases hcase with ⟨-, hb, ha⟩ | ⟨-, hb, ha⟩
            · rw [hb, ha, abs_sub_comm, abs_of_nonneg hnn]
            · rw [hb, ha, abs_of_nonneg hnn]
          have h2 : Real.log (y f - zlo) ≤ Real.log (y f - x₀) :=
            Real.log_le_log (by linarith) (by linarith)
          rw [h1, hVlog]
          linarith
        · have e0 : ∫ s in b..a, ‖M.form q s - slideForm z z' (y f) s‖ = ∫ _ in b..a, (0 : ℝ) :=
            intervalIntegral.integral_congr_uIoo fun t ht => by
              show ‖M.form q t - slideForm z z' (y f) t‖ = 0
              rw [← hform ht, sub_self, norm_zero]
          rw [e0, intervalIntegral.integral_zero]
          exact hη0
      · -- an edge far away
        have hmodel : slideModelForm e f In z z' x₀ (y f) q = 0 := by
          refine slideModelForm_eq_zero ?_ ?_
          · rcases hq with rfl | rfl
            · rintro (⟨-, hh⟩ | ⟨hh, -⟩)
              · exact hgIn hh
              · exact hge hh
            · rintro (⟨hh, -⟩ | ⟨-, hh⟩)
              · exact hge hh
              · exact hgIn hh
          · rcases hq with rfl | rfl
            · rintro (hh | hh)
              · exact hgf (Prod.mk.inj hh).2
              · exact hge (Prod.mk.inj hh).2
            · rintro (hh | hh)
              · exact hge (Prod.mk.inj hh).1
              · exact hgf (Prod.mk.inj hh).1
        have hyg := hout g hge hgf hgIn
        have hside : ∀ t ∈ Icc b a, z t < y g := fun t ht => by linarith [(hrange t ht).2]
        have hint : IntervalIntegrable (M.form q) volume b a :=
          (intervalIntegrable_slideForm hab hz hz' fun t ht => (hside t ht).ne).congr_uIoo hform
        show IntervalIntegrable (M.form q) volume b a ∧ _
        rw [hmodel]
        refine ⟨hint, intervalIntegrable_const, ?_, ?_⟩
        · simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero]
          linarith
        · have e0 : ∫ s in b..a, ‖M.form q s - (0 : ℝ → ℂ) s‖ =
              ∫ s in b..a, ‖slideForm z z' (y g) s‖ :=
            intervalIntegral.integral_congr_uIoo fun t ht => by
              show ‖M.form q t - (0 : ℝ → ℂ) t‖ = _
              rw [← hform ht, Pi.zero_apply, sub_zero]
          rw [e0]
          refine (integral_norm_slideForm_le hab hz hz' hmono (Or.inr hside) hd₁ ?_ ?_).trans ?_
          · rw [abs_sub_comm]
            exact le_trans (by linarith [hza.2]) (le_abs_self _)
          · rw [abs_sub_comm]
            exact le_trans (by linarith [hzb.2]) (le_abs_self _)
          · rw [hzab]
            exact le_add_of_nonneg_left hsum0
  -- all the pairs
  obtain ⟨q1, q2⟩ := q
  show P (q1, q2)
  by_cases h1 : q1 = e
  · by_cases h2 : q2 = e
    · refine zero_case _ (Or.inr (h1.trans h2.symm)) (slideModelForm_eq_zero ?_ ?_)
      · rintro (⟨-, hh⟩ | ⟨-, hh⟩)
        · exact heIn (h2 ▸ hh)
        · exact heIn (h1 ▸ hh)
      · rintro (hh | hh)
        · exact hef (h2.symm.trans (Prod.mk.inj hh).2)
        · exact hef (h1.symm.trans (Prod.mk.inj hh).1)
    · exact mixed_case q2 h2 _ (Or.inl (by rw [h1]))
  · by_cases h2 : q2 = e
    · exact mixed_case q1 h1 _ (Or.inr (by rw [h2]))
    · exact zero_case _ (Or.inl ⟨h1, h2⟩) (slideModelForm_eq_zero
        (fun hh => hh.elim (fun h => h1 h.1) fun h => h2 h.1)
        fun hh => hh.elim (fun h => h1 (Prod.mk.inj h).1) fun h => h2 (Prod.mk.inj h).2)

end Estimates

section Slide

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A}

/-- The sum of the elements of the pairs of an edge `e` and an edge of a set `In` that does not
contain `e`, in both orders. -/
theorem sum_ite_cluster_smul {c : ℕ} (τ : Fin c × Fin c → 𝒜 1) {e : Fin c}
    {In : Finset (Fin c)} (heIn : e ∉ In) :
    ∑ q : Fin c × Fin c,
        (if (q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In) then (1 : ℂ) else 0) • τ q =
      ∑ g ∈ In, (τ (e, g) + τ (g, e)) := by
  have hset : Finset.univ.filter
        (fun q : Fin c × Fin c => (q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In)) =
      In.image (fun g => (e, g)) ∪ In.image (fun g => (g, e)) := by
    ext ⟨q1, q2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨q2, h2, h1.symm, rfl⟩
      · exact Or.inr ⟨q1, h2, rfl, h1.symm⟩
    · rintro (⟨g, hg, h1, h2⟩ | ⟨g, hg, h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2 ▸ hg⟩
      · exact Or.inr ⟨h2.symm, h1 ▸ hg⟩
  have hdisj : Disjoint (In.image (fun g => (e, g))) (In.image (fun g => (g, e))) := by
    refine Finset.disjoint_left.2 fun q h1 h2 => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨g', hg', hh⟩ := Finset.mem_image.1 h2
    exact heIn ((Prod.mk.inj hh).1 ▸ hg')
  simp only [ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter, hset, Finset.sum_union hdisj,
    Finset.sum_image fun g _ g' _ hh => (Prod.mk.inj hh).2,
    Finset.sum_image fun g _ g' _ hh => (Prod.mk.inj hh).1, Finset.sum_add_distrib]

/-- The sum of the elements of the two orders of a pair of different edges. -/
theorem sum_ite_pair_smul {c : ℕ} (τ : Fin c × Fin c → 𝒜 1) {e f : Fin c} (hef : e ≠ f) :
    ∑ q : Fin c × Fin c, (if q = (e, f) ∨ q = (f, e) then (1 : ℂ) else 0) • τ q =
      τ (e, f) + τ (f, e) := by
  have hne : (e, f) ≠ (f, e) := fun hh => hef (Prod.mk.inj hh).1
  have hset : Finset.univ.filter (fun q : Fin c × Fin c => q = (e, f) ∨ q = (f, e)) =
      {(e, f), (f, e)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
  simp only [ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter, hset, Finset.sum_pair hne]

/-- In the coordinate `ζ = (z - x₀) / (x₁ - x₀)` the model forms of a slide are the forms
`ζ' / ζ` and `ζ' / (ζ - 1)` of the connection with three points. -/
theorem slideModelForm_eq {c : ℕ} (e f : Fin c) (In : Finset (Fin c)) (z z' : ℝ → ℝ)
    {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) (q : Fin c × Fin c) (t : ℝ) :
    slideModelForm e f In z z' x₀ x₁ q t =
      (if (q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In) then 1 else 0) *
          (((z' t : ℂ) / ((x₁ : ℂ) - x₀)) / (((z t : ℂ) - x₀) / ((x₁ : ℂ) - x₀))) +
        (if q = (e, f) ∨ q = (f, e) then 1 else 0) *
          (((z' t : ℂ) / ((x₁ : ℂ) - x₀)) / (((z t : ℂ) - x₀) / ((x₁ : ℂ) - x₀) - 1)) := by
  rw [div_eq_slideForm_zero hne, div_sub_one_eq_slideForm_one hne]
  rfl

/-- A real path that runs strictly between the points `x₀` and `x₁` on an interval `[b, a]`
runs, in the coordinate `ζ = (z - x₀) / (x₁ - x₀)`, in the domain between `0` and `1` on an
open interval that contains `[b, a]`. -/
theorem exists_isOpen_convex_forall_mem_lens {z z' : ℝ → ℝ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') {a b x₀ x₁ : ℝ} (hab : b ≤ a)
    (hrange : ∀ t ∈ Icc b a, x₀ < z t ∧ z t < x₁) :
    ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ a ∈ I ∧ b ∈ I ∧
      (∀ t ∈ I, HasDerivAt (fun t => ((z t : ℂ) - x₀) / ((x₁ : ℂ) - x₀))
        ((z' t : ℂ) / ((x₁ : ℂ) - x₀)) t) ∧
      ContinuousOn (fun t => (z' t : ℂ) / ((x₁ : ℂ) - x₀)) I ∧
      ∀ t ∈ I, ((z t : ℂ) - x₀) / ((x₁ : ℂ) - x₀) ∈ lens := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hS : IsOpen {t | x₀ < z t ∧ z t < x₁} :=
    (isOpen_lt continuous_const hzc).inter (isOpen_lt hzc continuous_const)
  obtain ⟨r, hr, hrS⟩ := isCompact_Icc.exists_thickening_subset_open hS hrange
  refine ⟨Metric.thickening r (Icc b a), Metric.isOpen_thickening,
    (convex_Icc b a).thickening r, Metric.self_subset_thickening hr _ (right_mem_Icc.2 hab),
    Metric.self_subset_thickening hr _ (left_mem_Icc.2 hab), fun t _ => ?_, ?_, fun t ht => ?_⟩
  · exact ((hz t).ofReal_comp.sub_const _).div_const _
  · exact ((Complex.continuous_ofReal.comp hz').div_const _).continuousOn
  · have h1 : x₀ < z t ∧ z t < x₁ := hrS ht
    have e1 : ((z t : ℂ) - x₀) / ((x₁ : ℂ) - x₀) = (((z t - x₀) / (x₁ - x₀) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e1]
    exact ofReal_mem_lens (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith))

variable [SetLike.GradedMonoid 𝒜]

/-- **The holonomy of a slide is asymptotically that of its model.**  For a family of pictures
that have, for all small `ε > 0`, a slide of the edge `e` at the heights strictly between `b ε`
and `a ε`, monotone between the points `zlo ε` and `zhi ε`, with the edges of the cluster `In`
and the point `x₀ ε` to the left of `zlo ε - d₀ ε`, the partner `f` to the right of `zhi ε` and
every other edge to the right of `zhi ε + d₁ ε`: if the quotients of the distances of the
cluster from `x₀ ε` by `d₀ ε` and the quotient of the length of the path by `d₁ ε` are
negligible, and the logarithms of `(zlo - x₀) / (y f - x₀)` and `(y f - zhi) / (y f - x₀)` are
tempered, the holonomy of the slab is asymptotically equal to the holonomy of the model
forms. -/
theorem asympEq_slabHol_slideModelForm (F : PictureFamily) (τ : Fin F.c × Fin F.c → 𝒜 1)
    {e f : Fin F.c} {In : Finset (Fin F.c)} (hef : e ≠ f) (heIn : e ∉ In) (hfIn : f ∉ In)
    {a b : ℝ → ℝ} {I : ℝ → Set ℝ} {z z' : ℝ → ℝ → ℝ} {y : ℝ → Fin F.c → ℝ}
    {x₀ d₀ d₁ zlo zhi : ℝ → ℝ} {u v : ℝ → ℂ}
    (h : ∀ᶠ ε in 𝓝[>] 0, (F.pic ε).IsSlideOn e (I ε) (z ε) (z' ε) (y ε))
    (hab : ∀ᶠ ε in 𝓝[>] 0, b ε ≤ a ε ∧ Ioo (b ε) (a ε) ⊆ I ε)
    (hcase : ∀ᶠ ε in 𝓝[>] 0,
      ((∀ t ∈ Icc (b ε) (a ε), 0 ≤ z' ε t) ∧ z ε (b ε) = zlo ε ∧ z ε (a ε) = zhi ε) ∨
        ((∀ t ∈ Icc (b ε) (a ε), z' ε t ≤ 0) ∧ z ε (b ε) = zhi ε ∧ z ε (a ε) = zlo ε))
    (hd : ∀ᶠ ε in 𝓝[>] 0, 0 < d₀ ε ∧ 0 < d₁ ε ∧ x₀ ε + d₀ ε ≤ zlo ε ∧ zhi ε < y ε f)
    (hin : ∀ g ∈ In, ∀ᶠ ε in 𝓝[>] 0, y ε g + d₀ ε ≤ zlo ε)
    (hin' : ∀ g ∈ In, (fun ε => (((y ε g - x₀ ε) / d₀ ε : ℝ) : ℂ)) ∈ negligible)
    (hout : ∀ g, g ≠ e → g ≠ f → g ∉ In → ∀ᶠ ε in 𝓝[>] 0, zhi ε + d₁ ε ≤ y ε g)
    (hout' : (fun ε => (((zhi ε - zlo ε) / d₁ ε : ℝ) : ℂ)) ∈ negligible)
    (hu : ∀ᶠ ε in 𝓝[>] 0, u ε = (((zlo ε - x₀ ε) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hv : ∀ᶠ ε in 𝓝[>] 0, v ε = (((y ε f - zhi ε) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq 𝒜 (slabHol τ (fun q ε => (F.pic ε).form q) a b)
      (slabHol τ (fun q ε => slideModelForm e f In (z ε) (z' ε) (x₀ ε) (y ε f) q) a b) := by
  have hin_all : ∀ᶠ ε in 𝓝[>] 0, ∀ g ∈ In, y ε g + d₀ ε ≤ zlo ε :=
    (Filter.eventually_all_finset In).2 hin
  have hout_all : ∀ᶠ ε in 𝓝[>] 0, ∀ g, g ≠ e → g ≠ f → g ∉ In → zhi ε + d₁ ε ≤ y ε g := by
    refine Filter.eventually_all.2 fun g => ?_
    by_cases hg : g ≠ e ∧ g ≠ f ∧ g ∉ In
    · exact (hout g hg.1 hg.2.1 hg.2.2).mono fun ε hε _ _ _ => hε
    · exact Filter.Eventually.of_forall fun ε h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hg
  have key : ∀ᶠ ε in 𝓝[>] 0, ∀ q,
      IntervalIntegrable ((F.pic ε).form q) volume (b ε) (a ε) ∧
      IntervalIntegrable (slideModelForm e f In (z ε) (z' ε) (x₀ ε) (y ε f) q) volume
        (b ε) (a ε) ∧
      ∫ s in (b ε)..(a ε), ‖slideModelForm e f In (z ε) (z' ε) (x₀ ε) (y ε f) q s‖ ≤
        -Real.log ((zlo ε - x₀ ε) / (y ε f - x₀ ε)) -
          Real.log ((y ε f - zhi ε) / (y ε f - x₀ ε)) ∧
      ∫ s in (b ε)..(a ε),
          ‖(F.pic ε).form q s - slideModelForm e f In (z ε) (z' ε) (x₀ ε) (y ε f) q s‖ ≤
        ∑ g ∈ In, 2 * |(y ε g - x₀ ε) / d₀ ε| + (zhi ε - zlo ε) / d₁ ε := by
    filter_upwards [h, hab, hcase, hd, hin_all, hout_all] with ε hε habε hcaseε hdε hinε houtε q
    exact integral_norm_form_sub_slideModelForm_le hε hef heIn hfIn habε.1 habε.2 hcaseε hdε.1
      hdε.2.1 hdε.2.2.1 hdε.2.2.2 hinε houtε q
  refine asympEq_slabHol τ
    (Λ := fun ε => -Real.log ((zlo ε - x₀ ε) / (y ε f - x₀ ε)) -
      Real.log ((y ε f - zhi ε) / (y ε f - x₀ ε)))
    (η := fun ε => ∑ g ∈ In, 2 * |(y ε g - x₀ ε) / d₀ ε| + (zhi ε - zlo ε) / d₁ ε)
    (hab.mono fun ε h => h.1) (key.mono fun ε h q => (h q).1) (key.mono fun ε h q => (h q).2.1)
    (key.mono fun ε h q => (h q).2.2.1) (key.mono fun ε h q => (h q).2.2.2) ?_ ?_
  · -- the bound of the model forms is tempered
    refine mem_tempered_congr (tempered.sub_mem (tempered.neg_mem hlogu) hlogv) ?_
    filter_upwards [h, hab, hcase, hd, hu, hv] with ε hε habε hcaseε hdε huε hvε
    have hlohi : zlo ε ≤ zhi ε := by
      rcases hcaseε with ⟨h0, hb, ha⟩ | ⟨h0, hb, ha⟩
      · have := (le_and_le_of_deriv_nonneg (fun t _ => hε.hasDerivAt t) h0
          (right_mem_Icc.2 habε.1)).1
        rwa [hb, ha] at this
      · have := (le_and_le_of_deriv_nonpos (fun t _ => hε.hasDerivAt t) h0
          (right_mem_Icc.2 habε.1)).2
        rwa [hb, ha] at this
    have h1 : 0 ≤ (zlo ε - x₀ ε) / (y ε f - x₀ ε) :=
      div_nonneg (by linarith [hdε.1, hdε.2.2.1]) (by linarith [hdε.1, hdε.2.2.1, hdε.2.2.2])
    have h2 : 0 ≤ (y ε f - zhi ε) / (y ε f - x₀ ε) :=
      div_nonneg (by linarith [hdε.2.2.2]) (by linarith [hdε.1, hdε.2.2.1, hdε.2.2.2])
    show ((-Real.log ((zlo ε - x₀ ε) / (y ε f - x₀ ε)) -
        Real.log ((y ε f - zhi ε) / (y ε f - x₀ ε)) : ℝ) : ℂ) =
      -Complex.log (u ε) - Complex.log (v ε)
    rw [huε, hvε, ← Complex.ofReal_log h1, ← Complex.ofReal_log h2]
    push_cast
    rfl
  · -- the bound of the differences is negligible
    have e : (fun ε => ((∑ g ∈ In, 2 * |(y ε g - x₀ ε) / d₀ ε| +
          (zhi ε - zlo ε) / d₁ ε : ℝ) : ℂ)) =
        (∑ g ∈ In, (2 : ℂ) • fun ε => ((|(y ε g - x₀ ε) / d₀ ε| : ℝ) : ℂ)) +
          fun ε => (((zhi ε - zlo ε) / d₁ ε : ℝ) : ℂ) := by
      funext ε
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    rw [e]
    exact negligible.add_mem (negligible.sum_mem fun g hg =>
      negligible.smul_mem 2 (abs_mem_negligible (hin' g hg))) hout'

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- **The holonomy of a slide towards a strand.**  For a family of pictures that have, for all
small `ε > 0`, a slide of the edge `e` to the right at the heights strictly between `b ε` and
`a ε`, from near a cluster `In` of edges to near the partner `f`, with every other edge far to
the right: let `x₀ ε` be a point to the left of the path, `d₀ ε` a lower bound for the
distances of the path from `x₀ ε` and from the cluster, and `d₁ ε` one for its distances from
the far edges.  If the quotients of the distances of the cluster from `x₀ ε` by `d₀ ε` and of
the length of the path by `d₁ ε` are negligible, and the quotients `u` and `v` of the
distances of the lower end of the path from `x₀` and of its upper end from the partner by the
distance of the partner from `x₀` are negligible with tempered logarithms, then the holonomy of
the slab is asymptotically equal to `exp (log v B) Φ(A, B) exp (-log u A)`, where `A` is the
sum of the elements of the pairs of `e` and an edge of the cluster and `B` the sum of the
elements of the pair of `e` and `f`. -/
theorem asympEq_slabHol_of_isSlideOn_up (F : PictureFamily) (τ : Fin F.c × Fin F.c → 𝒜 1)
    {e f : Fin F.c} {In : Finset (Fin F.c)} (hef : e ≠ f) (heIn : e ∉ In) (hfIn : f ∉ In)
    {a b : ℝ → ℝ} {I : ℝ → Set ℝ} {z z' : ℝ → ℝ → ℝ} {y : ℝ → Fin F.c → ℝ}
    {x₀ d₀ d₁ : ℝ → ℝ} {u v : ℝ → ℂ}
    (h : ∀ᶠ ε in 𝓝[>] 0, (F.pic ε).IsSlideOn e (I ε) (z ε) (z' ε) (y ε))
    (hab : ∀ᶠ ε in 𝓝[>] 0, b ε ≤ a ε ∧ Ioo (b ε) (a ε) ⊆ I ε)
    (hmono : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc (b ε) (a ε), 0 ≤ z' ε t)
    (hd : ∀ᶠ ε in 𝓝[>] 0, 0 < d₀ ε ∧ 0 < d₁ ε ∧ x₀ ε + d₀ ε ≤ z ε (b ε) ∧ z ε (a ε) < y ε f)
    (hin : ∀ g ∈ In, ∀ᶠ ε in 𝓝[>] 0, y ε g + d₀ ε ≤ z ε (b ε))
    (hin' : ∀ g ∈ In, (fun ε => (((y ε g - x₀ ε) / d₀ ε : ℝ) : ℂ)) ∈ negligible)
    (hout : ∀ g, g ≠ e → g ≠ f → g ∉ In → ∀ᶠ ε in 𝓝[>] 0, z ε (a ε) + d₁ ε ≤ y ε g)
    (hout' : (fun ε => (((z ε (a ε) - z ε (b ε)) / d₁ ε : ℝ) : ℂ)) ∈ negligible)
    (hu : ∀ᶠ ε in 𝓝[>] 0, u ε = (((z ε (b ε) - x₀ ε) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hv : ∀ᶠ ε in 𝓝[>] 0, v ε = (((y ε f - z ε (a ε)) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hun : u ∈ negligible) (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hvn : v ∈ negligible) (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq 𝒜 (slabHol τ (fun q ε => (F.pic ε).form q) a b)
      fun ε => expS (τ (e, f) + τ (f, e)) (Complex.log (v ε)) *
        kzPhi (∑ g ∈ In, (τ (e, g) + τ (g, e))) (τ (e, f) + τ (f, e)) *
        expS (∑ g ∈ In, (τ (e, g) + τ (g, e))) (-Complex.log (u ε)) := by
  have hpert := asympEq_slabHol_slideModelForm F τ hef heIn hfIn h hab
    (zlo := fun ε => z ε (b ε)) (zhi := fun ε => z ε (a ε))
    (hmono.mono fun ε hε => Or.inl ⟨hε, rfl, rfl⟩) hd hin hin' hout hout' hu hv hlogu hlogv
  -- the path runs strictly between `x₀` and the partner
  have hrange : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc (b ε) (a ε), x₀ ε < z ε t ∧ z ε t < y ε f := by
    filter_upwards [h, hmono, hd] with ε hε hmonoε hdε t ht
    have := le_and_le_of_deriv_nonneg (fun t _ => hε.hasDerivAt t) hmonoε ht
    exact ⟨by linarith [hdε.1, hdε.2.2.1], by linarith [hdε.2.2.2]⟩
  have hne : ∀ᶠ ε in 𝓝[>] 0, x₀ ε < y ε f := by
    filter_upwards [hab, hrange] with ε habε hε
    exact (hε _ (left_mem_Icc.2 habε.1)).1.trans (hε _ (left_mem_Icc.2 habε.1)).2
  -- the model forms are the forms of the connection with three points
  have hmodel := asympEq_slabHol_threePoint_up τ
    (fun q : Fin F.c × Fin F.c =>
      if (q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In) then (1 : ℂ) else 0)
    (fun q : Fin F.c × Fin F.c => if q = (e, f) ∨ q = (f, e) then (1 : ℂ) else 0)
    (ζ := fun ε t => ((z ε t : ℂ) - x₀ ε) / ((y ε f : ℂ) - x₀ ε))
    (ζ' := fun ε t => (z' ε t : ℂ) / ((y ε f : ℂ) - x₀ ε)) (a := a) (b := b) (u := u) (v := v)
    (by
      filter_upwards [h, hab, hrange] with ε hε habε hrangeε
      exact exists_isOpen_convex_forall_mem_lens hε.hasDerivAt hε.continuous habε.1 hrangeε)
    (by
      filter_upwards [hu] with ε huε
      rw [huε]
      push_cast
      rfl)
    (by
      filter_upwards [hv, hne] with ε hvε hneε
      have h0 : (y ε f : ℂ) - x₀ ε ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.2 (sub_pos.2 hneε).ne'
      rw [hvε]
      push_cast
      field_simp
      ring)
    hun hlogu hvn hlogv
  rw [sum_ite_cluster_smul τ heIn, sum_ite_pair_smul τ hef] at hmodel
  refine (hpert.trans (AsympEq.of_eventuallyEq ?_)).trans hmodel
  filter_upwards [hne] with ε hneε
  show wordSeries τ (fun l => iterInt
    (fun q => slideModelForm e f In (z ε) (z' ε) (x₀ ε) (y ε f) q) l (a ε) (b ε)) = _
  have e1 : (fun q => slideModelForm e f In (z ε) (z' ε) (x₀ ε) (y ε f) q) = fun q t =>
      (if (q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In) then 1 else 0) *
          (((z' ε t : ℂ) / ((y ε f : ℂ) - x₀ ε)) /
            (((z ε t : ℂ) - x₀ ε) / ((y ε f : ℂ) - x₀ ε))) +
        (if q = (e, f) ∨ q = (f, e) then 1 else 0) *
          (((z' ε t : ℂ) / ((y ε f : ℂ) - x₀ ε)) /
            (((z ε t : ℂ) - x₀ ε) / ((y ε f : ℂ) - x₀ ε) - 1)) :=
    funext fun q => funext fun t => slideModelForm_eq e f In (z ε) (z' ε) hneε.ne q t
  rw [e1]
  rfl

/-- **The holonomy of a slide away from a strand.**  For a family of pictures that have, for all
small `ε > 0`, a slide of the edge `e` to the left at the heights strictly between `b ε` and
`a ε`, from near the partner `f` to near a cluster `In` of edges, with every other edge far to
the right: let `x₀ ε` be a point to the left of the path, `d₀ ε` a lower bound for the
distances of the path from `x₀ ε` and from the cluster, and `d₁ ε` one for its distances from
the far edges.  If the quotients of the distances of the cluster from `x₀ ε` by `d₀ ε` and of
the length of the path by `d₁ ε` are negligible, and the quotients `u` and `v` of the
distances of the upper end of the path from `x₀` and of its lower end from the partner by the
distance of the partner from `x₀` are negligible with tempered logarithms, then the holonomy of
the slab is asymptotically equal to `exp (log u A) Φ(B, A) exp (-log v B)`, where `A` is the
sum of the elements of the pairs of `e` and an edge of the cluster and `B` the sum of the
elements of the pair of `e` and `f`. -/
theorem asympEq_slabHol_of_isSlideOn_down (F : PictureFamily) (τ : Fin F.c × Fin F.c → 𝒜 1)
    {e f : Fin F.c} {In : Finset (Fin F.c)} (hef : e ≠ f) (heIn : e ∉ In) (hfIn : f ∉ In)
    {a b : ℝ → ℝ} {I : ℝ → Set ℝ} {z z' : ℝ → ℝ → ℝ} {y : ℝ → Fin F.c → ℝ}
    {x₀ d₀ d₁ : ℝ → ℝ} {u v : ℝ → ℂ}
    (h : ∀ᶠ ε in 𝓝[>] 0, (F.pic ε).IsSlideOn e (I ε) (z ε) (z' ε) (y ε))
    (hab : ∀ᶠ ε in 𝓝[>] 0, b ε ≤ a ε ∧ Ioo (b ε) (a ε) ⊆ I ε)
    (hmono : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc (b ε) (a ε), z' ε t ≤ 0)
    (hd : ∀ᶠ ε in 𝓝[>] 0, 0 < d₀ ε ∧ 0 < d₁ ε ∧ x₀ ε + d₀ ε ≤ z ε (a ε) ∧ z ε (b ε) < y ε f)
    (hin : ∀ g ∈ In, ∀ᶠ ε in 𝓝[>] 0, y ε g + d₀ ε ≤ z ε (a ε))
    (hin' : ∀ g ∈ In, (fun ε => (((y ε g - x₀ ε) / d₀ ε : ℝ) : ℂ)) ∈ negligible)
    (hout : ∀ g, g ≠ e → g ≠ f → g ∉ In → ∀ᶠ ε in 𝓝[>] 0, z ε (b ε) + d₁ ε ≤ y ε g)
    (hout' : (fun ε => (((z ε (b ε) - z ε (a ε)) / d₁ ε : ℝ) : ℂ)) ∈ negligible)
    (hu : ∀ᶠ ε in 𝓝[>] 0, u ε = (((z ε (a ε) - x₀ ε) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hv : ∀ᶠ ε in 𝓝[>] 0, v ε = (((y ε f - z ε (b ε)) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hun : u ∈ negligible) (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hvn : v ∈ negligible) (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq 𝒜 (slabHol τ (fun q ε => (F.pic ε).form q) a b)
      fun ε => expS (∑ g ∈ In, (τ (e, g) + τ (g, e))) (Complex.log (u ε)) *
        kzPhi (τ (e, f) + τ (f, e)) (∑ g ∈ In, (τ (e, g) + τ (g, e))) *
        expS (τ (e, f) + τ (f, e)) (-Complex.log (v ε)) := by
  have hpert := asympEq_slabHol_slideModelForm F τ hef heIn hfIn h hab
    (zlo := fun ε => z ε (a ε)) (zhi := fun ε => z ε (b ε))
    (hmono.mono fun ε hε => Or.inr ⟨hε, rfl, rfl⟩) hd hin hin' hout hout' hu hv hlogu hlogv
  -- the path runs strictly between `x₀` and the partner
  have hrange : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc (b ε) (a ε), x₀ ε < z ε t ∧ z ε t < y ε f := by
    filter_upwards [h, hmono, hd] with ε hε hmonoε hdε t ht
    have := le_and_le_of_deriv_nonpos (fun t _ => hε.hasDerivAt t) hmonoε ht
    exact ⟨by linarith [hdε.1, hdε.2.2.1], by linarith [hdε.2.2.2]⟩
  have hne : ∀ᶠ ε in 𝓝[>] 0, x₀ ε < y ε f := by
    filter_upwards [hab, hrange] with ε habε hε
    exact (hε _ (left_mem_Icc.2 habε.1)).1.trans (hε _ (left_mem_Icc.2 habε.1)).2
  -- the model forms are the forms of the connection with three points
  have hmodel := asympEq_slabHol_threePoint_down τ
    (fun q : Fin F.c × Fin F.c =>
      if (q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In) then (1 : ℂ) else 0)
    (fun q : Fin F.c × Fin F.c => if q = (e, f) ∨ q = (f, e) then (1 : ℂ) else 0)
    (ζ := fun ε t => ((z ε t : ℂ) - x₀ ε) / ((y ε f : ℂ) - x₀ ε))
    (ζ' := fun ε t => (z' ε t : ℂ) / ((y ε f : ℂ) - x₀ ε)) (a := a) (b := b) (u := u) (v := v)
    (by
      filter_upwards [h, hab, hrange] with ε hε habε hrangeε
      exact exists_isOpen_convex_forall_mem_lens hε.hasDerivAt hε.continuous habε.1 hrangeε)
    (by
      filter_upwards [hv, hne] with ε hvε hneε
      have h0 : (y ε f : ℂ) - x₀ ε ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.2 (sub_pos.2 hneε).ne'
      rw [hvε]
      push_cast
      field_simp
      ring)
    (by
      filter_upwards [hu] with ε huε
      rw [huε]
      push_cast
      rfl)
    hun hlogu hvn hlogv
  rw [sum_ite_cluster_smul τ heIn, sum_ite_pair_smul τ hef] at hmodel
  refine (hpert.trans (AsympEq.of_eventuallyEq ?_)).trans hmodel
  filter_upwards [hne] with ε hneε
  show wordSeries τ (fun l => iterInt
    (fun q => slideModelForm e f In (z ε) (z' ε) (x₀ ε) (y ε f) q) l (a ε) (b ε)) = _
  have e1 : (fun q => slideModelForm e f In (z ε) (z' ε) (x₀ ε) (y ε f) q) = fun q t =>
      (if (q.1 = e ∧ q.2 ∈ In) ∨ (q.2 = e ∧ q.1 ∈ In) then 1 else 0) *
          (((z' ε t : ℂ) / ((y ε f : ℂ) - x₀ ε)) /
            (((z ε t : ℂ) - x₀ ε) / ((y ε f : ℂ) - x₀ ε))) +
        (if q = (e, f) ∨ q = (f, e) then 1 else 0) *
          (((z' ε t : ℂ) / ((y ε f : ℂ) - x₀ ε)) /
            (((z ε t : ℂ) - x₀ ε) / ((y ε f : ℂ) - x₀ ε) - 1)) :=
    funext fun q => funext fun t => slideModelForm_eq e f In (z ε) (z' ε) hneε.ne q t
  rw [e1]
  rfl

/-- The sum of the multiples by `c` of the chords of the two orders of a pair of different edges
is the chord joining the two edges, scaled by `c`. -/
theorem smul_chordLetter_add_smul_chordLetter_swap (c : ℂ) {n : ℕ} {e f : Fin n} (h : e ≠ f) :
    c • chordLetter n (e, f) + c • chordLetter n (f, e) =
      StrandChord.ChordAlgebra.chordPart ℂ c e f := by
  rw [← smul_add, chordLetter_add_chordLetter_swap h]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, StrandChord.ChordAlgebra.coe_chordPart,
    StrandChord.ChordAlgebra.coe_chordPart, one_smul]

/-- The sum over a cluster `In` of edges of the multiples by `c` of the chords of the two
orders of the pairs of an edge `e` outside the cluster and an edge of the cluster is the sum of
the chords joining the edges of the cluster to `e`, scaled by `c`. -/
theorem sum_smul_chordLetter_add_smul_chordLetter_swap (c : ℂ) {n : ℕ} {e : Fin n}
    {In : Finset (Fin n)} (heIn : e ∉ In) :
    ∑ g ∈ In, (c • chordLetter n (e, g) + c • chordLetter n (g, e)) =
      ∑ g ∈ In, StrandChord.ChordAlgebra.chordPart ℂ c g e :=
  Finset.sum_congr rfl fun g hg => by
    have hge : g ≠ e := fun hh => heIn (hh ▸ hg)
    rw [smul_chordLetter_add_smul_chordLetter_swap c hge.symm,
      StrandChord.ChordAlgebra.chordPart_comm c hge.symm]

/-- **The holonomy of a slide towards a strand in the algebra of chord diagrams on the edges**,
with the chords scaled by `c`: under the hypotheses of
`Kontsevich.Plat.asympEq_slabHol_of_isSlideOn_up` it is asymptotically equal to
`exp (log v B) Φ(A, B) exp (-log u A)`, where `A` is the sum of the scaled chords joining the
edges of the cluster to the sliding edge `e` and `B` the scaled chord joining `e` and its
partner `f`. -/
theorem asympEq_slabHol_chordLetter_of_isSlideOn_up (F : PictureFamily) (c : ℂ)
    {e f : Fin F.c} {In : Finset (Fin F.c)} (hef : e ≠ f) (heIn : e ∉ In) (hfIn : f ∉ In)
    {a b : ℝ → ℝ} {I : ℝ → Set ℝ} {z z' : ℝ → ℝ → ℝ} {y : ℝ → Fin F.c → ℝ}
    {x₀ d₀ d₁ : ℝ → ℝ} {u v : ℝ → ℂ}
    (h : ∀ᶠ ε in 𝓝[>] 0, (F.pic ε).IsSlideOn e (I ε) (z ε) (z' ε) (y ε))
    (hab : ∀ᶠ ε in 𝓝[>] 0, b ε ≤ a ε ∧ Ioo (b ε) (a ε) ⊆ I ε)
    (hmono : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc (b ε) (a ε), 0 ≤ z' ε t)
    (hd : ∀ᶠ ε in 𝓝[>] 0, 0 < d₀ ε ∧ 0 < d₁ ε ∧ x₀ ε + d₀ ε ≤ z ε (b ε) ∧ z ε (a ε) < y ε f)
    (hin : ∀ g ∈ In, ∀ᶠ ε in 𝓝[>] 0, y ε g + d₀ ε ≤ z ε (b ε))
    (hin' : ∀ g ∈ In, (fun ε => (((y ε g - x₀ ε) / d₀ ε : ℝ) : ℂ)) ∈ negligible)
    (hout : ∀ g, g ≠ e → g ≠ f → g ∉ In → ∀ᶠ ε in 𝓝[>] 0, z ε (a ε) + d₁ ε ≤ y ε g)
    (hout' : (fun ε => (((z ε (a ε) - z ε (b ε)) / d₁ ε : ℝ) : ℂ)) ∈ negligible)
    (hu : ∀ᶠ ε in 𝓝[>] 0, u ε = (((z ε (b ε) - x₀ ε) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hv : ∀ᶠ ε in 𝓝[>] 0, v ε = (((y ε f - z ε (a ε)) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hun : u ∈ negligible) (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hvn : v ∈ negligible) (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq (StrandChord.ChordAlgebra.degreePart ℂ (Fin F.c))
      (slabHol (fun q => c • chordLetter F.c q) (fun q ε => (F.pic ε).form q) a b)
      fun ε => expS (StrandChord.ChordAlgebra.chordPart ℂ c e f) (Complex.log (v ε)) *
        kzPhi (∑ g ∈ In, StrandChord.ChordAlgebra.chordPart ℂ c g e)
          (StrandChord.ChordAlgebra.chordPart ℂ c e f) *
        expS (∑ g ∈ In, StrandChord.ChordAlgebra.chordPart ℂ c g e) (-Complex.log (u ε)) := by
  rw [← smul_chordLetter_add_smul_chordLetter_swap c hef,
    ← sum_smul_chordLetter_add_smul_chordLetter_swap c heIn]
  exact asympEq_slabHol_of_isSlideOn_up F (fun q => c • chordLetter F.c q) hef heIn hfIn h hab
    hmono hd hin hin' hout hout' hu hv hun hlogu hvn hlogv

/-- **The holonomy of a slide away from a strand in the algebra of chord diagrams on the
edges**, with the chords scaled by `c`: under the hypotheses of
`Kontsevich.Plat.asympEq_slabHol_of_isSlideOn_down` it is asymptotically equal to
`exp (log u A) Φ(B, A) exp (-log v B)`, where `A` is the sum of the scaled chords joining the
edges of the cluster to the sliding edge `e` and `B` the scaled chord joining `e` and its
partner `f`. -/
theorem asympEq_slabHol_chordLetter_of_isSlideOn_down (F : PictureFamily) (c : ℂ)
    {e f : Fin F.c} {In : Finset (Fin F.c)} (hef : e ≠ f) (heIn : e ∉ In) (hfIn : f ∉ In)
    {a b : ℝ → ℝ} {I : ℝ → Set ℝ} {z z' : ℝ → ℝ → ℝ} {y : ℝ → Fin F.c → ℝ}
    {x₀ d₀ d₁ : ℝ → ℝ} {u v : ℝ → ℂ}
    (h : ∀ᶠ ε in 𝓝[>] 0, (F.pic ε).IsSlideOn e (I ε) (z ε) (z' ε) (y ε))
    (hab : ∀ᶠ ε in 𝓝[>] 0, b ε ≤ a ε ∧ Ioo (b ε) (a ε) ⊆ I ε)
    (hmono : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc (b ε) (a ε), z' ε t ≤ 0)
    (hd : ∀ᶠ ε in 𝓝[>] 0, 0 < d₀ ε ∧ 0 < d₁ ε ∧ x₀ ε + d₀ ε ≤ z ε (a ε) ∧ z ε (b ε) < y ε f)
    (hin : ∀ g ∈ In, ∀ᶠ ε in 𝓝[>] 0, y ε g + d₀ ε ≤ z ε (a ε))
    (hin' : ∀ g ∈ In, (fun ε => (((y ε g - x₀ ε) / d₀ ε : ℝ) : ℂ)) ∈ negligible)
    (hout : ∀ g, g ≠ e → g ≠ f → g ∉ In → ∀ᶠ ε in 𝓝[>] 0, z ε (b ε) + d₁ ε ≤ y ε g)
    (hout' : (fun ε => (((z ε (b ε) - z ε (a ε)) / d₁ ε : ℝ) : ℂ)) ∈ negligible)
    (hu : ∀ᶠ ε in 𝓝[>] 0, u ε = (((z ε (a ε) - x₀ ε) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hv : ∀ᶠ ε in 𝓝[>] 0, v ε = (((y ε f - z ε (b ε)) / (y ε f - x₀ ε) : ℝ) : ℂ))
    (hun : u ∈ negligible) (hlogu : (fun ε => Complex.log (u ε)) ∈ tempered)
    (hvn : v ∈ negligible) (hlogv : (fun ε => Complex.log (v ε)) ∈ tempered) :
    AsympEq (StrandChord.ChordAlgebra.degreePart ℂ (Fin F.c))
      (slabHol (fun q => c • chordLetter F.c q) (fun q ε => (F.pic ε).form q) a b)
      fun ε => expS (∑ g ∈ In, StrandChord.ChordAlgebra.chordPart ℂ c g e) (Complex.log (u ε)) *
        kzPhi (StrandChord.ChordAlgebra.chordPart ℂ c e f)
          (∑ g ∈ In, StrandChord.ChordAlgebra.chordPart ℂ c g e) *
        expS (StrandChord.ChordAlgebra.chordPart ℂ c e f) (-Complex.log (v ε)) := by
  rw [← smul_chordLetter_add_smul_chordLetter_swap c hef,
    ← sum_smul_chordLetter_add_smul_chordLetter_swap c heIn]
  exact asympEq_slabHol_of_isSlideOn_down F (fun q => c • chordLetter F.c q) hef heIn hfIn h hab
    hmono hd hin hin' hout hout' hu hv hun hlogu hvn hlogv

end Slide

end Plat

end Kontsevich

end
