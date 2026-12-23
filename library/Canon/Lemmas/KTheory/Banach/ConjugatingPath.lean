/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-!
# Paths of invertible elements that conjugate a line of idempotents to its limit

In a complete normed ring let `p t` be idempotents that depend continuously on a real parameter
and tend to one idempotent `e` at both ends.  Products of the connecting elements of close
idempotents give a continuous path `u t` of units with `u t * p t = e * u t` that starts at `1`
and ends at a unit that commutes with `e`.  The path lies in every subring that contains the
idempotents, and a homomorphism that is constant on them takes it to `1`.

## Main results

* `KTheory.connecting`: the connecting element of two idempotents.
* `KTheory.exists_conjugatingPath`: the path.
-/

open Filter Set
open scoped Topology

namespace KTheory

variable {T : Type*} [NormedRing T]

/-- The connecting element `a b + (1 - a) (1 - b)` of two idempotents. -/
def connecting (a b : T) : T := a * b + (1 - a) * (1 - b)

/-- The connecting element takes the second idempotent to the first. -/
theorem connecting_mul {a b : T} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    connecting a b * b = a * connecting a b := by
  rw [connecting, add_mul, mul_assoc a b b, hb.eq, mul_assoc (1 - a), hb.one_sub_mul_self,
    mul_zero, add_zero, mul_add, ← mul_assoc a a b, ha.eq, ← mul_assoc, ha.mul_one_sub_self,
    zero_mul, add_zero]

/-- The connecting element of an idempotent with itself is `1`. -/
theorem connecting_self {a : T} (ha : IsIdempotentElem a) : connecting a a = 1 := by
  rw [connecting, ha.eq, ha.one_sub.eq, add_sub_cancel]

/-- The connecting element of close idempotents is invertible. -/
theorem isUnit_connecting [CompleteSpace T] {a b : T} (ha : IsIdempotentElem a)
    (h : ‖2 * a - 1‖ * ‖b - a‖ < 1) : IsUnit (connecting a b) := by
  have he : connecting a b = 1 - -((2 * a - 1) * (b - a)) := by
    simp only [connecting, two_mul, sub_mul, add_mul, mul_sub, one_mul, mul_one, ha.eq]
    abel
  rw [he]
  refine (Units.oneSub _ ?_).isUnit
  rw [norm_neg]
  exact (norm_mul_le _ _).trans_lt h

variable [CompleteSpace T]

/-- A continuous line of idempotents with the same limit at both ends is conjugate to the limit
by a continuous path of units from `1` to a unit that commutes with the limit. -/
theorem exists_conjugatingPath {p : ℝ → T} {e : T} (hp : Continuous p)
    (hi : ∀ t, IsIdempotentElem (p t)) (he : IsIdempotentElem e)
    (hbot : Tendsto p atBot (𝓝 e)) (htop : Tendsto p atTop (𝓝 e)) (S : Subring T)
    (hS : ∀ t, p t ∈ S) (heS : e ∈ S) {T' : Type*} [Ring T'] (χ : T →+* T')
    (hχ : ∀ t, χ (p t) = χ e) :
    ∃ (u : ℝ → T) (g : T), Continuous u ∧ (∀ t, IsUnit (u t)) ∧ IsUnit g ∧
      (∀ t, u t * p t = e * u t) ∧ g * e = e * g ∧ Tendsto u atBot (𝓝 1) ∧
      Tendsto u atTop (𝓝 g) ∧ (∀ t, u t ∈ S) ∧ g ∈ S ∧ (∀ t, χ (u t) = 1) ∧ χ g = 1 := by
  have hcon : Continuous fun q : T × T => connecting q.1 q.2 := by
    unfold connecting
    fun_prop
  have hmem : ∀ {a b : T}, a ∈ S → b ∈ S → connecting a b ∈ S := fun ha hb =>
    S.add_mem (S.mul_mem ha hb) (S.mul_mem (S.sub_mem S.one_mem ha) (S.sub_mem S.one_mem hb))
  have hone : ∀ {a b : T}, IsIdempotentElem a → χ a = χ b → χ (connecting a b) = 1 :=
    fun {a b} ha h => by
      rw [connecting, map_add, map_mul, map_mul, map_sub, map_sub, map_one, ← h,
        (ha.map χ).eq, (ha.map χ).one_sub.eq, add_sub_cancel]
  set P : ℝ → Prop := fun c => ∃ u : ℝ → T, Continuous u ∧ (∀ t, IsUnit (u t)) ∧
    (∀ t, u t * p (min t c) = e * u t) ∧ Tendsto u atBot (𝓝 1) ∧
    (∀ t, c ≤ t → u t = u c) ∧ (∀ t, u t ∈ S) ∧ ∀ t, χ (u t) = 1
  obtain ⟨δ, hδ, hδ₁⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x y : T, ‖x - e‖ < δ → ‖y - e‖ < δ →
      ‖2 * x - 1‖ * ‖y - x‖ < 1 := by
    have hc : Continuous fun q : T × T => ‖2 * q.1 - 1‖ * ‖q.2 - q.1‖ := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((hc.tendsto' (e, e) 0 (by simp)).eventually (gt_mem_nhds one_pos))
    refine ⟨δ, hδ, fun x y hx hy => hball (show (x, y) ∈ Metric.ball (e, e) δ from ?_)⟩
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt hx hy
  have hee : ‖e - e‖ < δ := by simpa using hδ
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hbot.eventually (Metric.ball_mem_nhds e hδ))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (htop.eventually (Metric.ball_mem_nhds e hδ))
  simp only [dist_eq_norm] at ha hb
  have hP : P a := by
    refine ⟨fun t => connecting e (p (min t a)),
      hcon.comp (continuous_const.prodMk (hp.comp (continuous_id.min continuous_const))),
      fun t => isUnit_connecting he (hδ₁ _ _ hee (ha _ (min_le_right _ _))),
      fun t => connecting_mul he (hi _), ?_, fun t ht => by simp [min_eq_right ht],
      fun t => hmem heS (hS _), fun t => hone he (hχ _).symm⟩
    have h := (hcon.tendsto (e, e)).comp ((tendsto_const_nhds (x := e)).prodMk_nhds hbot)
    rw [connecting_self he] at h
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot a] with t ht
    simp [min_eq_left ht]
  have hstep : ∀ c c' : ℝ, c ≤ c' → (∀ x ∈ Icc c c', ∀ y ∈ Icc c c',
      ‖2 * p x - 1‖ * ‖p y - p x‖ < 1) → P c → P c' := by
    rintro c c' hcc hsmall ⟨u, hu, huu, hconj, hlim, hfix, huS, huχ⟩
    refine ⟨fun t => u t * connecting (p (min t c)) (p (min t c')),
      hu.mul (hcon.comp ((hp.comp (continuous_id.min continuous_const)).prodMk
        (hp.comp (continuous_id.min continuous_const)))),
      fun t => (huu t).mul ?_, fun t => ?_, ?_, fun t ht => ?_,
      fun t => S.mul_mem (huS t) (hmem (hS _) (hS _)),
      fun t => by rw [map_mul, huχ, hone (hi _) ((hχ _).trans (hχ _).symm), one_mul]⟩
    · rcases le_or_gt t c with ht | ht
      · rw [min_eq_left ht, min_eq_left (ht.trans hcc), connecting_self (hi _)]
        exact isUnit_one
      · rw [min_eq_right ht.le]
        exact isUnit_connecting (hi _) (hsmall _ (left_mem_Icc.2 hcc) _
          ⟨le_min ht.le hcc, min_le_right _ _⟩)
    · rw [mul_assoc, connecting_mul (hi _) (hi _), ← mul_assoc, hconj, mul_assoc]
    · refine hlim.congr' ?_
      filter_upwards [eventually_le_atBot c] with t ht
      rw [min_eq_left ht, min_eq_left (ht.trans hcc), connecting_self (hi _), mul_one]
    · simp only [min_eq_right ht, min_self, min_eq_right (hcc.trans ht), min_eq_right hcc]
      rw [hfix t (hcc.trans ht), hfix c' hcc]
  have hPb : P (max a b) := by
    set b' := max a b
    have hab : a ≤ b' := le_max_left a b
    obtain ⟨η, hη, hunif⟩ : ∃ η > 0, ∀ x ∈ Icc a b', ∀ y ∈ Icc a b', |y - x| ≤ η →
        ‖2 * p x - 1‖ * ‖p y - p x‖ < 1 := by
      have hc : Continuous fun q : ℝ × ℝ => ‖2 * p q.1 - 1‖ * ‖p q.2 - p q.1‖ := by fun_prop
      obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          (s := Icc a b' ×ˢ Icc a b') hc.continuousOn) 1 one_pos
      refine ⟨η / 2, half_pos hη, fun x hx y hy hxy => ?_⟩
      have := h (x, y) ⟨hx, hy⟩ (x, x) ⟨hx, hx⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_lt hη (hxy.trans_lt (half_lt_self hη)))
      simp only [sub_self, norm_zero, mul_zero, dist_zero_right, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans_lt this
    have hn : ∀ n : ℕ, P (min (a + n * η) b') := by
      intro n
      induction n with
      | zero => simpa [min_eq_left hab] using hP
      | succ n ih =>
        refine hstep _ _ ?_ (fun x hx y hy => ?_) ih
        · gcongr
          linarith
        · have hlo : a ≤ min (a + n * η) b' :=
            le_min (le_add_of_nonneg_right (by positivity)) hab
          refine hunif x ⟨hlo.trans hx.1, hx.2.trans (min_le_right _ _)⟩ y
            ⟨hlo.trans hy.1, hy.2.trans (min_le_right _ _)⟩ (abs_sub_le_iff.2 ⟨?_, ?_⟩)
          all_goals
            rcases le_total (a + n * η) b' with h | h
            · rw [min_eq_left h] at hx hy
              have h1 := hx.2.trans (min_le_left _ _)
              have h2 := hy.2.trans (min_le_left _ _)
              push_cast at h1 h2
              linarith [hx.1, hy.1]
            · rw [min_eq_right h] at hx hy
              have h1 := hx.2.trans (min_le_right _ _)
              have h2 := hy.2.trans (min_le_right _ _)
              linarith [hx.1, hy.1]
    obtain ⟨n, hn'⟩ := exists_nat_ge ((b' - a) / η)
    have := hn n
    rwa [min_eq_right (by rw [div_le_iff₀ hη] at hn'; linarith)] at this
  obtain ⟨u, hu, huu, hconj, hlim, hfix, huS, huχ⟩ := hPb
  set c := max a b
  have hc : ‖p c - e‖ < δ := hb c (le_max_right a b)
  refine ⟨fun t => u t * connecting (p (min t c)) (p t), u c * connecting (p c) e,
    hu.mul (hcon.comp ((hp.comp (continuous_id.min continuous_const)).prodMk hp)),
    fun t => (huu t).mul ?_, (huu c).mul (isUnit_connecting (hi c) (hδ₁ _ _ hc hee)), fun t => ?_,
    ?_, ?_, ?_, fun t => S.mul_mem (huS t) (hmem (hS _) (hS _)),
    S.mul_mem (huS c) (hmem (hS _) heS), fun t => ?_, ?_⟩
  · rcases le_total t c with ht | ht
    · rw [min_eq_left ht, connecting_self (hi _)]
      exact isUnit_one
    · rw [min_eq_right ht]
      exact isUnit_connecting (hi _) (hδ₁ _ _ hc (hb t ((le_max_right a b).trans ht)))
  · rw [mul_assoc, connecting_mul (hi _) (hi _), ← mul_assoc, hconj, mul_assoc]
  · have h := hconj c
    rw [min_self] at h
    rw [mul_assoc, connecting_mul (hi c) he, ← mul_assoc, h, mul_assoc]
  · refine hlim.congr' ?_
    filter_upwards [eventually_le_atBot c] with t ht
    rw [min_eq_left ht, connecting_self (hi _), mul_one]
  · refine ((((hcon.tendsto (p c, e)).comp
      ((tendsto_const_nhds (x := p c)).prodMk_nhds htop))).const_mul (u c)).congr' ?_
    filter_upwards [eventually_ge_atTop c] with t ht
    rw [min_eq_right ht, hfix t ht]
    rfl
  · rw [map_mul, huχ, hone (hi _) ((hχ _).trans (hχ _).symm), one_mul]
  · rw [map_mul, huχ, hone (hi _) (hχ _), one_mul]

end KTheory
