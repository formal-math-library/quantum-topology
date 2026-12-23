/-
The first move at a cusp of the shadow.
-/
import Canon.Lemmas.GaussDiagram.Long.StableFamily
import Canon.Lemmas.Reidemeister.Smooth.LocalCusp

/-!
# The first move at a cusp

At a nondegenerate cusp of the shadow the crossings of a nearby time are the continued crossings,
possibly with one more crossing, both parameters of which are in a small window round the cusp.
So its based Gauss diagram is that of the continued crossings or one first move from it.

## Main definitions

* `LongLine.IsCuspEvent`: a time with one nondegenerate cusp.

## Main results

* `LongLine.IsCuspEvent.sameCode`.
-/

open Set Filter Topology
open scoped ContDiff
open Diagram (planeDet)

noncomputable section

namespace LongLine

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e t₀ : ℝ}

/-- At the time `e` the shadow has a nondegenerate cusp at `t₀` and is regular otherwise. -/
structure IsCuspEvent (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b e t₀ : ℝ) : Prop extends
    IsProperTime F a b e where
  /-- The cusp is in the interval. -/
  mem : t₀ ∈ Icc a b
  /-- The velocity vanishes at the cusp. -/
  deriv_eq_zero : deriv (shadow F e) t₀ = 0
  /-- The time derivative of the velocity and the acceleration are independent. -/
  planeDet_time : planeDet (deriv (fun u => deriv (shadow F u) t₀) e)
    (iteratedDeriv 2 (shadow F e) t₀) ≠ 0
  /-- The acceleration and the third derivative are independent. -/
  planeDet_cusp : planeDet (iteratedDeriv 2 (shadow F e) t₀)
    (iteratedDeriv 3 (shadow F e) t₀) ≠ 0
  /-- There is no other zero of the velocity. -/
  eq_of_deriv : ∀ t ∈ Icc a b, deriv (shadow F e) t = 0 → t = t₀
  /-- Double points are transversal. -/
  transversal : ∀ s t, crossAt F a b e s t →
    planeDet (deriv (shadow F e) s) (deriv (shadow F e) t) ≠ 0
  /-- There are no triple points. -/
  no_triple : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, shadow F e s = shadow F e t →
    shadow F e t = shadow F e r → s = t ∨ t = r ∨ s = r

/-- Sets of crossings of a time without triple points have pairwise different ends. -/
theorem injective_endPos
    (hnt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, shadow F e s = shadow F e t →
      shadow F e t = shadow F e r → s = t ∨ t = r ∨ s = r)
    {X : Set (ℝ × ℝ)} (hX : ∀ z ∈ X, crossAt F a b e z.1 z.2) :
    Function.Injective (endPos X) := by
  obtain ⟨h1, h2, h3⟩ := eq_of_crossAt_of_common hnt
  rintro ⟨⟨⟨p, q⟩, hk⟩, β⟩ ⟨⟨⟨p', q'⟩, hk'⟩, β'⟩ heq
  cases β <;> cases β' <;> simp only [endPos, Bool.false_eq_true, if_false, if_true] at heq
  · subst heq
    obtain rfl := h1 p q q' (hX (p, q) hk) (hX (p, q') hk')
    rfl
  · exact absurd heq (h3 p q (hX _ hk) p' q' (hX _ hk'))
  · exact absurd heq.symm (h3 p' q' (hX _ hk') p q (hX _ hk))
  · subst heq
    obtain rfl := h2 p p' q (hX (p, q) hk) (hX (p', q) hk')
    rfl

/-- **Passing a cusp is a first move.** -/
theorem IsCuspEvent.sameCode (h : IsCuspEvent F a b e t₀)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) : SameCode F a b e := by
  classical
  have hsm : ContDiff ℝ ∞ (Function.uncurry (shadow F)) := contDiff_shadow hF
  have hloc := Reidemeister.Smooth.exists_local_cusp hsm h.deriv_eq_zero h.planeDet_time
    h.planeDet_cusp
  let X : Set (ℝ × ℝ) := {z | crossAt F a b e z.1 z.2}
  have hzeros : ∀ z ∈ Icc a b ×ˢ Icc a b, dslope (shadow F e) z.1 z.2 = 0 →
      z ∈ X ∪ Prod.swap '' X ∪ {(t₀, t₀)} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ h0
    by_cases hst : s = t
    · subst hst
      rw [dslope_same] at h0
      rw [h.eq_of_deriv s hs h0]
      exact Or.inr rfl
    · rcases h.toIsProperTime.crossAt_or hs ht hst ((dslope_eq_zero_iff_of_ne hst).1 h0)
        with hc | hc
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr ⟨(t, s), hc, rfl⟩)
  obtain ⟨ρ₁, hρ₁, -, δ₁, hδ₁, σ₁, hσ₁, -, hinjσ, -⟩ := hloc 1 one_pos
  have hX : X.Finite := by
    refine (finite_of_forall_eventually_eq (isCompact_dslope_zeros hF a b e) ?_).subset
      fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.dslope_eq_zero⟩
    rintro z ⟨hz, h0⟩
    rcases hzeros z hz h0 with (hc | ⟨z', hc, rfl⟩) | rfl
    · filter_upwards [eventually_eq_of_transversal hF hc.ne hc.2.2.1 (h.transversal _ _ hc)]
        with z' hz' hmem using hz' hmem.2
    · have htr : planeDet (deriv (shadow F e) z'.2) (deriv (shadow F e) z'.1) ≠ 0 := by
        have := h.transversal _ _ hc
        simp only [planeDet] at this ⊢
        contrapose! this
        linarith
      filter_upwards [eventually_eq_of_transversal hF (z := z'.swap) hc.ne.symm hc.2.2.1.symm htr]
        with y hy hmem using hy hmem.2
    · have hinj : InjOn (shadow F e) (Icc (t₀ - ρ₁) (t₀ + ρ₁)) :=
        hinjσ e (by simp) (by simpa using hδ₁)
      filter_upwards [Metric.ball_mem_nhds (t₀, t₀) hρ₁] with y hy hmem
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt,
        abs_lt] at hy
      by_cases heq : y.1 = y.2
      · have h0' := hmem.2
        rw [← heq, dslope_same] at h0'
        have := h.eq_of_deriv _ hmem.1.1 h0'
        exact Prod.ext this (heq ▸ this)
      · exact absurd (hinj ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
          ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
          ((dslope_eq_zero_iff_of_ne heq).1 hmem.2)) heq
  have := hX.to_subtype
  obtain ⟨D₀, w, hwt, hgood, δ, hδ, huniq⟩ := exists_stable_family hF h.toIsProperTime hX
    (fun z hz => hz) (fun z hz => h.transversal _ _ hz)
    (injective_endPos h.no_triple fun z hz => hz)
  have hne0 : ∀ x, endPos X x ≠ t₀ := by
    rintro ⟨⟨⟨p, q⟩, hk⟩, β⟩ heq
    have := h.transversal p q hk
    cases β <;> simp only [endPos, Bool.false_eq_true, if_false, if_true] at heq <;>
      subst heq <;> rw [h.deriv_eq_zero] at this <;> exact this (by simp [planeDet])
  obtain ⟨η, hη, hfar⟩ := exists_pos_forall_dist_le hne0
  obtain ⟨ρ, hρ, hρη, δc, hδc, σ, hσ, -, hinjW, honeW⟩ := hloc (η / 3) (by positivity)
  refine sameCode_of_eventually (D₀ := D₀) (Eventually.filter_mono nhdsWithin_le_nhds ?_)
  filter_upwards [hgood, huniq, eventually_forall_dist_lt hwt (η := η / 3) (by positivity),
    eventually_crossAt_near hF hzeros (δ := min δ ρ) (lt_min hδ hρ),
    Metric.ball_mem_nhds e hδc]
    with u hg hu hdist hnear hue
  rw [Metric.mem_ball, Real.dist_eq] at hue
  -- where the crossings of the time `u` are
  have hwhere : ∀ p q, crossAt F a b u p q →
      (∃ k : X, p = w u (k, false) ∧ q = w u (k, true)) ∨ (|p - t₀| < ρ ∧ |q - t₀| < ρ) := by
    intro p q hpq
    obtain ⟨z, (hz | ⟨z', hz', rfl⟩) | rfl, hd1, hd2⟩ := hnear p q hpq
    · exact Or.inl ⟨⟨z, hz⟩, (hu p q hpq ⟨z, hz⟩).1 (hd1.trans_le (min_le_left _ _))
        (hd2.trans_le (min_le_left _ _))⟩
    · exact ((hu p q hpq ⟨z', hz'⟩).2 (hd1.trans_le (min_le_left _ _))
        (hd2.trans_le (min_le_left _ _))).elim
    · exact Or.inr ⟨hd1.trans_le (min_le_right _ _), hd2.trans_le (min_le_right _ _)⟩
  by_cases hin : ∃ p q, crossAt F a b u p q ∧ |p - t₀| < ρ ∧ |q - t₀| < ρ
  swap
  · push Not at hin
    refine ⟨D₀, hg.1.hasCode ⟨hg.1.injective, fun k => (hg.2 k).1, fun k => (hg.2 k).2,
      fun p q hpq => ?_⟩, Or.inl rfl⟩
    rcases hwhere p q hpq with ⟨k, h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, h1.symm, h2.symm⟩
    · exact absurd h2 (not_lt.2 (hin p q hpq h1))
  obtain ⟨p₀, q₀, hc₀, hp₀, hq₀⟩ := hin
  have hmemW : ∀ {x}, |x - t₀| < ρ → x ∈ Icc (t₀ - ρ) (t₀ + ρ) := fun {x} hx =>
    ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩
  -- the window holds at most this one crossing
  have honly : ∀ p q, crossAt F a b u p q → |p - t₀| < ρ → |q - t₀| < ρ → p = p₀ ∧ q = q₀ := by
    intro p q hpq hp hq
    rcases le_or_gt (σ * (u - e)) 0 with hside | hside
    · refine absurd (hinjW u ?_ ?_ (hmemW hp₀) (hmemW hq₀) hc₀.2.2.1) hc₀.ne
      · linarith
      · rcases hσ with rfl | rfl <;> [linarith [neg_abs_le (u - e)];
          linarith [le_abs_self (u - e)]]
    · obtain ⟨x, y, -, -, -, -, -, huniqW⟩ := honeW u hside (by
        rcases hσ with rfl | rfl <;> [linarith [le_abs_self (u - e)];
          linarith [neg_abs_le (u - e)]])
      have key : ∀ {p q}, crossAt F a b u p q → |p - t₀| < ρ → |q - t₀| < ρ →
          (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
        intro p q hpq hp hq
        rcases lt_or_gt_of_ne hpq.ne with hlt | hlt
        · exact Or.inl (huniqW p (hmemW hp) q (hmemW hq) hlt hpq.2.2.1)
        · exact Or.inr (huniqW q (hmemW hq) p (hmemW hp) hlt hpq.2.2.1.symm).symm
      rcases key hpq hp hq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rcases key hc₀ hp₀ hq₀ with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩
      · rw [e1, e2] at hpq
        rw [e3, e4] at hc₀
        exact absurd hpq.2.2.2 (not_lt.2 hc₀.2.2.2.le)
      · rw [e1, e2] at hpq
        rw [e3, e4] at hc₀
        exact absurd hpq.2.2.2 (not_lt.2 hc₀.2.2.2.le)
      · exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩
  -- the continued ends are outside the window
  have hout : ∀ x, ρ ≤ |w u x - t₀| := by
    intro x
    have h1 := hdist x
    have h2 := hfar x
    have h3 := abs_sub_le (endPos X x) (w u x) t₀
    rw [abs_sub_comm (endPos X x) (w u x)] at h3
    linarith
  let w' : Option X × Bool → ℝ := fun x => x.1.elim (if x.2 then q₀ else p₀) fun k => w u (k, x.2)
  let ε' : Option X → ℤˣ := fun k => k.elim (if posAt F u p₀ q₀ then 1 else -1) (crossSign F e)
  have hp0out : ∀ x, w u x ≠ p₀ := fun x hx => absurd (hout x) (by rw [hx]; exact not_le.2 hp₀)
  have hq0out : ∀ x, w u x ≠ q₀ := fun x hx => absurd (hout x) (by rw [hx]; exact not_le.2 hq₀)
  have hrec : BasedGaussDiagram.Records (crossAt F a b u) (posAt F u) w' ε' := by
    refine ⟨?_, ?_, ?_, fun p q hpq => ?_⟩
    · rintro ⟨_ | k, β⟩ ⟨_ | k', β'⟩ heq <;> simp only [w', Option.elim] at heq
      · cases β <;> cases β' <;> simp only [Bool.false_eq_true, if_false, if_true] at heq
        · rfl
        · exact absurd heq hc₀.ne
        · exact absurd heq.symm hc₀.ne
        · rfl
      · cases β <;> simp only [Bool.false_eq_true, if_false, if_true] at heq
        · exact absurd heq.symm (hp0out _)
        · exact absurd heq.symm (hq0out _)
      · cases β' <;> simp only [Bool.false_eq_true, if_false, if_true] at heq
        · exact absurd heq (hp0out _)
        · exact absurd heq (hq0out _)
      · have := hg.1.injective heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        rfl
    · rintro (_ | k)
      · exact hc₀
      · exact (hg.2 k).1
    · rintro (_ | k)
      · simp only [w', ε', Option.elim, Bool.false_eq_true, if_false, if_true]
        split_ifs with hpos
        · exact iff_of_true rfl hpos
        · exact iff_of_false (by decide) hpos
      · exact (hg.2 k).2
    · rcases hwhere p q hpq with ⟨k, h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨some k, h1.symm, h2.symm⟩
      · obtain ⟨rfl, rfl⟩ := honly p q hpq h1 h2
        exact ⟨none, rfl, rfl⟩
  obtain ⟨D, hD⟩ := BasedGaussDiagram.exists_isCodeOf hrec.injective ε'
  refine ⟨D, hD.hasCode hrec, Or.inr (Or.inl (BasedGaussDiagram.isOmega1_of_family hD
    (k₀ := none) (ι := some) (Option.some_injective _) (fun x => ?_) (fun z h1 h2 => ?_) hg.1))⟩
  · cases x with
    | none => simp
    | some k => simp
  · obtain ⟨_ | k, β⟩ := z <;> simp only [w', Option.elim, Bool.false_eq_true, if_false,
      if_true] at h1 h2
    · cases β <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 h2
      · rcases min_lt_iff.1 h1 with hh | hh
        · exact lt_irrefl _ hh
        · rw [max_eq_left hh.le] at h2
          exact lt_irrefl _ h2
      · rcases min_lt_iff.1 h1 with hh | hh
        · rw [max_eq_right hh.le] at h2
          exact lt_irrefl _ h2
        · exact lt_irrefl _ hh
    · have hp' := abs_lt.1 hp₀
      have hq' := abs_lt.1 hq₀
      refine absurd (hout (k, β)) (not_le.2 (abs_lt.2 ⟨?_, ?_⟩))
      · have : t₀ - ρ < min p₀ q₀ := lt_min (by linarith [hp'.1]) (by linarith [hq'.1])
        linarith
      · have : max p₀ q₀ < t₀ + ρ := max_lt (by linarith [hp'.2]) (by linarith [hq'.2])
        linarith

end LongLine

end
