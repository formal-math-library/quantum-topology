/-
The resolutions of a closed curve of the torus at a double point, with their classes.
-/
import Canon.Lemmas.FurtherNotions.LoopClass.Surgery

/-!
# Surgery on the torus

A generic closed curve of the torus with a double point runs along a simple closed curve between
two passages through a suitable double point.  There it is resolved into this simple closed curve,
of a class `a`, and a closed curve of the class `v - a`, and into one closed curve of the class
`v - 2 a`, if `v` is the class of the given curve.

* `FurtherNotions.TorusBracket.HasClass c T v`: the closed curve `c` of period `T` has the class `v`.
* `FurtherNotions.TorusBracket.exists_surgery`: the resolutions and their classes.
-/

open Set Topology MarkedSurface Complex FurtherNotions.LoopClass
open scoped Real

namespace FurtherNotions.TorusBracket

section Winding

variable {S : Type*} [TopologicalSpace S] {c : ℝ → S} {T s t η : ℝ}
  {e : OpenPartialHomeomorph S ℂ} {ρ : S → ℂ}

/-- Rounding off a corner in a small chart moves no value of a function across the negative real
axis. -/
theorem bend_div_mem_slitPlane {p x : S} {ε₁ ε₂ : ℝ}
    (hsq : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target) (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1)
    (hp : e.source ⊆ ρ ⁻¹' Metric.ball (ρ p) (‖ρ p‖ / 3)) (hx : ρ x ≠ 0) :
    ρ (bend e ε₁ ε₂ x) / ρ x ∈ slitPlane := by
  by_cases h : x ∈ closedSquare e
  · exact div_mem_slitPlane_of_mem_ball (hp h.1) (hp (apply_bend hsq h₁ h₂ h).1.1)
  · rw [bend_of_notMem h, div_self hx]
    exact one_mem_slitPlane

/-- A function without zeros runs along the three resolutions of a closed curve `m`, `w - m` and
`w - 2 m` times around the origin, if it does so `w` times along the curve. -/
theorem exists_hasWinding [T2Space S] (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η)
    (hρ : Continuous ρ) (hb : e.source ⊆ ρ ⁻¹' Metric.ball (ρ (c s)) (‖ρ (c s)‖ / 3)) {w : ℤ}
    (hw : HasWinding (fun u => ρ (c u)) T w) : ∃ m : ℤ,
      HasWinding (fun u => ρ (bend e 1 1 (c (toIcoMod (he.isPart h).pos s u)))) (t - s) m ∧
      HasWinding (fun u => ρ (bend e (-1) (-1) (c (toIcoMod (he.isPart' h).pos t u))))
        (s + T - t) (w - m) ∧
      HasWinding (fun u => ρ (bend e (reversalSign s t (toIcoMod h.pos ((s + t - T) / 2) u))
        (-reversalSign s t (toIcoMod h.pos ((s + t - T) / 2) u))
        (reversal c s t (toIcoMod h.pos ((s + t - T) / 2) u)))) T (w - 2 * m) := by
  obtain ⟨F, hF, hFc', hFT⟩ := hw
  have hFc : ∀ u, exp (F u) = ρ (c u) := hFc'
  have hc0 : ∀ u, ρ (c u) ≠ 0 := fun u => hFc u ▸ exp_ne_zero _
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (show exp (F t) = exp (F s) by
    rw [hFc, hFc, he.double])
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have hα := h.subloop he (he.isPart h)
  have hβ := h.subloop he (he.isPart' h)
  have hγ := h.reversed he
  have hη := he.pos
  have hl := he.lt_left
  have hr := he.lt_right
  refine ⟨m, ?_, ?_, ?_⟩
  · have h1 := hasWinding_wrap (w := m) hF (he.isPart h).pos (a := s) (by rw [add_sub_cancel, hm])
    simp only [hFc] at h1
    exact h1.of_div_mem_slitPlane (hρ.comp hα.continuous) (hα.periodic.comp ρ) fun u =>
      bend_div_mem_slitPlane he.square abs_one abs_one hb (hc0 _)
  · have h1 := hasWinding_wrap (w := w - m) hF (he.isPart' h).pos (a := t) (by
      rw [add_sub_cancel, hm, hFT]
      push_cast
      ring)
    simp only [hFc] at h1
    exact h1.of_div_mem_slitPlane (hρ.comp hβ.continuous) (hβ.periodic.comp ρ) fun u =>
      bend_div_mem_slitPlane he.square h1' h1' hb (hc0 _)
  · have h1 := hasWinding_reversal (m := m) hF (a := (s + t - T) / 2) h.pos hFT hm (by linarith)
      (by linarith) (by linarith)
    simp only [hFc] at h1
    have h2 : ∀ v, reversal (fun u => ρ (c u)) s t v = ρ (reversal c s t v) := fun v => by
      unfold reversal
      split_ifs <;> rfl
    simp only [h2] at h1
    refine h1.of_div_mem_slitPlane (hρ.comp hγ.continuous) (hγ.periodic.comp ρ) fun u =>
      bend_div_mem_slitPlane he.square (abs_reversalSign _ _ _)
        ((abs_neg _).trans (abs_reversalSign _ _ _)) hb ?_
    unfold reversal
    split_ifs
    exacts [hc0 _, hc0 _]

/-- The part of a closed curve between two passages through a double point is a simple closed curve
if the curve passes there through no other point twice. -/
theorem congruent_of_bend_eq (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η)
    (hi : InjOn c (Ico s t)) {u v : ℝ} (huv : bend e 1 1 (c (toIcoMod (he.isPart h).pos s u)) =
      bend e 1 1 (c (toIcoMod (he.isPart h).pos s v))) : Congruent (t - s) u v := by
  have hp := he.isPart h
  have hmod : ∀ u, toIcoMod hp.pos s u ∈ Ico s t := fun u =>
    ⟨(toIcoMod_mem_Ico hp.pos s u).1, by linarith [(toIcoMod_mem_Ico hp.pos s u).2]⟩
  have hin : ∀ x, bend e 1 1 x ∈ closedSquare e ↔ x ∈ closedSquare e := fun x => by
    refine ⟨fun hx => ?_, fun hx => (apply_bend he.square abs_one abs_one hx).1⟩
    by_contra hcon
    exact hcon (by rwa [bend_of_notMem hcon] at hx)
  have key : c (toIcoMod hp.pos s u) = c (toIcoMod hp.pos s v) := by
    by_cases hu : c (toIcoMod hp.pos s u) ∈ closedSquare e
    · have hv := (hin _).1 (huv ▸ (hin _).2 hu)
      refine e.injOn hu.1 hv.1 (eq_of_bendPlane_eq abs_one abs_one (hp.mem_corner _ (hmod u) hu.1)
        (hp.mem_corner _ (hmod v) hv.1) ?_)
      rw [← (apply_bend he.square abs_one abs_one hu).2,
        ← (apply_bend he.square abs_one abs_one hv).2, huv]
    · have hv : c (toIcoMod hp.pos s v) ∉ closedSquare e := fun hv =>
        hu ((hin _).1 (huv ▸ (hin _).2 hv))
      rwa [bend_of_notMem hu, bend_of_notMem hv] at huv
  have h1 := congruent_toIcoMod hp.pos s u
  rw [hi (hmod u) (hmod v) key] at h1
  exact h1.trans (congruent_toIcoMod hp.pos s v).symm

/-- A generic closed curve with a double point runs along a simple closed curve between two passages
through a suitable double point. -/
theorem exists_injOn_Ico (h : IsGenericLoop c T) (hd : ∃ s t, c s = c t ∧ ¬ Congruent T s t) :
    ∃ s t, s < t ∧ t < s + T ∧ c s = c t ∧ InjOn c (Ico s t) := by
  obtain ⟨s, t₀, hst₀, hn⟩ := hd
  obtain ⟨t, ht, htt₀⟩ := Congruent.exists_mem_Ico h.pos s t₀
  have hc : c s = c t := hst₀.trans (h.apply_eq htt₀.symm)
  have hst : s < t := lt_of_le_of_ne ht.1 fun h1 => hn (h1 ▸ htt₀)
  have hfin : ∀ s t, t < s + T → {p | ∃ a ∈ Ico s t, ∃ b ∈ Ico s t, a ≠ b ∧ c a = p ∧
      c b = p}.Finite := fun s t hst => h.finite.subset fun p ⟨a, ha, b, hb, hab, hap, hbp⟩ =>
    ⟨a, b, hap, hbp, fun h1 => hab (h1.eq_of_abs_sub_lt h.pos (abs_lt.2
      ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩))⟩
  replace ht := ht.2
  clear hn hst₀ htt₀
  induction hN : {p | ∃ a ∈ Ico s t, ∃ b ∈ Ico s t, a ≠ b ∧ c a = p ∧ c b = p}.ncard
    using Nat.strong_induction_on generalizing s t with
  | _ N ih =>
  by_cases hi : InjOn c (Ico s t)
  · exact ⟨s, t, hst, ht, hc, hi⟩
  obtain ⟨a, ha, b, hb, hab, hne⟩ : ∃ a ∈ Ico s t, ∃ b ∈ Ico s t, c a = c b ∧ a < b := by
    simp only [InjOn, not_forall] at hi
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hi
    rcases lt_or_gt_of_ne hne with h1 | h1
    exacts [⟨a, ha, b, hb, hab, h1⟩, ⟨b, hb, a, ha, hab.symm, h1⟩]
  have hbT : b < a + T := by linarith [ha.1, hb.2]
  have hcab : ¬ Congruent T a b := fun h1 => hne.ne (h1.eq_of_abs_sub_lt h.pos (abs_lt.2
    ⟨by linarith, by linarith [h.pos]⟩))
  refine ih _ ?_ a b hab hne hbT rfl
  rw [← hN]
  refine ncard_lt_ncard ⟨?_, fun h1 => ?_⟩ (hfin s t ht)
  · rintro p ⟨x, hx, y, hy, hxy, hxp, hyp⟩
    exact ⟨x, ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩, y, ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩, hxy, hxp,
      hyp⟩
  · obtain ⟨x, hx, y, hy, hxy, hxp, hyp⟩ := h1 ⟨a, ha, b, hb, hne.ne, rfl, hab.symm⟩
    have key : ∀ x ∈ Ico a b, c x = c a → x = a := fun x hx hxa => by
      rcases (h.double a b hab hcab).1 x hxa with h2 | h2
      · exact h2.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith [hx.1, h.pos], by linarith [hx.2]⟩)
      · exact absurd (h2.eq_of_abs_sub_lt h.pos (abs_lt.2
          ⟨by linarith [hx.1], by linarith [hx.2, h.pos]⟩)) hx.2.ne
    exact hxy ((key x hx hxp).trans (key y hy hyp).symm)

end Winding

/-- The closed curve `c` of period `T` on the torus has the class `v`: it runs `v.1` times around
the first and `v.2` times around the second factor. -/
def HasClass (c : ℝ → Circle × Circle) (T : ℝ) (v : ℤ × ℤ) : Prop :=
  HasWinding (fun u => ((c u).1 : ℂ)) T v.1 ∧ HasWinding (fun u => ((c u).2 : ℂ)) T v.2

/-- **Surgery at a double point.** A generic closed curve `c` on the torus with a double point is
resolved at a suitable double point into two closed curves `α`, `β` that meet transversally, of
which `α` is simple, and into a closed curve `γ`, all of them generic. -/
theorem exists_surgery {c : ℝ → Circle × Circle} {T : ℝ} {v : ℤ × ℤ} (h : IsGenericLoop c T)
    (hv : HasClass c T v) (hd : ∃ s t, c s = c t ∧ ¬ Congruent T s t) :
    ∃ (α β γ : ℝ → Circle × Circle) (T₁ T₂ : ℝ) (a : ℤ × ℤ) (p : Circle × Circle),
      (∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t) ∧
      (IsGenericLoop α T₁ ∧ HasClass α T₁ a ∧ ∀ u u', α u = α u' → Congruent T₁ u u') ∧
      (IsGenericLoop β T₂ ∧ HasClass β T₂ (v - a)) ∧
      (IsGenericLoop γ T ∧ HasClass γ T (v - 2 • a)) ∧
      Transverse ∅ (range α) (range β) ∧
      IsResolution ∅ (range c) p (range α ∪ range β) (range γ) := by
  obtain ⟨s, t, hst, htT, hc, hi⟩ := exists_injOn_Ico h hd
  have h₁ : Continuous fun x : Circle × Circle => (x.1 : ℂ) := by fun_prop
  have h₂ : Continuous fun x : Circle × Circle => (x.2 : ℂ) := by fun_prop
  have hball : ∀ z : Circle, (z : ℂ) ∈ Metric.ball (z : ℂ) (‖(z : ℂ)‖ / 3) := fun z =>
    Metric.mem_ball_self (by simp)
  obtain ⟨e, η, he, heW⟩ := h.exists_isCornerChart hst htT hc
    ((Metric.isOpen_ball.preimage h₁).inter (Metric.isOpen_ball.preimage h₂))
    ⟨hball (c s).1, hball (c s).2⟩
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := exists_hasWinding h he h₁ (heW.trans inter_subset_left) hv.1
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := exists_hasWinding h he h₂ (heW.trans inter_subset_right) hv.2
  exact ⟨_, _, _, _, _, (m, n), c s, ⟨s, t, rfl, hc.symm, fun h1 => hst.ne
      (h1.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith, by linarith [h.pos]⟩))⟩,
    ⟨h.subloop he (he.isPart h), ⟨hm₁, hn₁⟩, fun _ _ => congruent_of_bend_eq h he hi⟩,
    ⟨h.subloop he (he.isPart' h), hm₂, hn₂⟩,
    ⟨h.reversed he, by simpa using hm₃, by simpa using hn₃⟩,
    he.transverse h fun _ => notMem_empty _, he.isResolution h (disjoint_empty _)⟩

end FurtherNotions.TorusBracket
