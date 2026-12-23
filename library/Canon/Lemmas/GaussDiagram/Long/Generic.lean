/-
At every time of a generic moving curve on an interval there is at most one event.
-/
import Canon.Lemmas.GaussDiagram.Long.Cusp
import Canon.Lemmas.GaussDiagram.Long.Tangency
import Canon.Lemmas.GaussDiagram.Long.Triple
import Canon.Lemmas.Reidemeister.Smooth.Generic

/-!
# One event at a time

A family of space curves on an interval shorter than a period, whose shadow has generic jets, is at
every time in general position, or at a cusp event, a tangency event or a triple point event.  So
the based Gauss diagrams of nearby times are joined by moves.

The exclusions of two simultaneous events of `Canon/Lemmas/Reidemeister/Smooth/Generic.lean` ask
for periodic curves in order to identify equal points of a circle; on a short interval equal points
of the circle are equal parameters, and they are derived here without periodicity.

## Main results

* `LongLine.sameCode_of_genericJets`.
-/

open Set Filter Topology
open scoped ContDiff
open Diagram (planeDet)
open Reidemeister.Smooth (GenericJets SamePt)

noncomputable section

namespace LongLine

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {U : Set ℝ} {a b e s t : ℝ}

/-- Different parameters of an interval shorter than a period are different points of the
circle. -/
theorem not_samePt (hab : b - a < 2 * Real.pi) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hne : s ≠ t) : ¬ SamePt ((0 : Fin 1), s) (0, t) := by
  rintro ⟨-, m, hm⟩
  simp only at hm
  refine hne (sub_eq_zero.1 ?_)
  have hle : |s - t| ≤ b - a := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using hm
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hle
    nlinarith [Real.two_pi_pos]

/-- Three different parameters of one image include one which differs from two given ones. -/
theorem exists_ne_of_three {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p q : ℝ) :
    ∃ w, (w = x ∨ w = y ∨ w = z) ∧ w ≠ p ∧ w ≠ q := by
  by_contra hcon
  push Not at hcon
  have hx := hcon x (Or.inl rfl)
  have hy := hcon y (Or.inr (Or.inl rfl))
  have hz := hcon z (Or.inr (Or.inr rfl))
  by_cases h1 : x = p
  · by_cases h2 : y = p
    · exact hxy (h1.trans h2.symm)
    · by_cases h3 : z = p
      · exact hxz (h1.trans h3.symm)
      · exact hyz ((hy h2).trans (hz h3).symm)
  · by_cases h2 : y = p
    · by_cases h3 : z = p
      · exact hyz (h2.trans h3.symm)
      · exact hxz ((hx h1).trans (hz h3).symm)
    · exact hxy ((hx h1).trans (hy h2).symm)

section Generic

variable (hg : GenericJets (fun u (_ : Fin 1) t => shadow F u t) U) (hab : b - a < 2 * Real.pi)
  (he : e ∈ U) (hp : IsProperTime F a b e)
include hg hab he

/-- A point where the velocity vanishes is alone with its image. -/
theorem eq_of_deriv_eq_zero {t₀ : ℝ} (h₀ : t₀ ∈ Icc a b) (h0 : deriv (shadow F e) t₀ = 0)
    (hs : s ∈ Icc a b) (heq : shadow F e t₀ = shadow F e s) : t₀ = s :=
  not_not.1 fun hne => hg.ne_of_deriv_eq_zero he (not_samePt hab h₀ hs hne) h0 heq

/-- The velocity does not vanish at a double point. -/
theorem deriv_ne_zero_of_crossAt (hc : crossAt F a b e s t) :
    deriv (shadow F e) s ≠ 0 :=
  fun h0 => hc.ne (eq_of_deriv_eq_zero hg hab he hc.1 h0 hc.2.1 hc.2.2.1)

/-- The velocities at two of three different parameters of one image are independent. -/
theorem planeDet_ne_zero_of_three {r : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hr : r ∈ Icc a b) (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r)
    (h1 : shadow F e s = shadow F e t) (h2 : shadow F e t = shadow F e r) :
    planeDet (deriv (shadow F e) s) (deriv (shadow F e) t) ≠ 0 :=
  hg.transversal_of_triple he (not_samePt hab hs ht hst) (not_samePt hab hs hr hsr)
    (not_samePt hab ht hr htr) h1 h2

include hp

/-- At the time of a vanishing velocity there is a cusp event. -/
theorem isCuspEvent (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {t₀ : ℝ}
    (h₀ : t₀ ∈ Icc a b) (h0 : deriv (shadow F e) t₀ = 0) : IsCuspEvent F a b e t₀ where
  toIsProperTime := hp
  mem := h₀
  deriv_eq_zero := h0
  planeDet_time := hg.planeDet_time_ne_zero (i := 0) (fun _ => contDiff_shadow hF) he h0
  planeDet_cusp := hg.planeDet_cusp_ne_zero (i := 0) he h0
  eq_of_deriv t ht htd := not_not.1 fun hne =>
    hg.deriv_ne_zero_of_deriv_eq_zero he (not_samePt hab h₀ ht (Ne.symm hne)) h0 htd
  transversal s t hc := by
    have hs : t₀ ≠ s := fun h => hc.ne (h ▸ eq_of_deriv_eq_zero hg hab he h₀ h0 hc.2.1
      (h ▸ hc.2.2.1))
    have ht : t₀ ≠ t := fun h => hc.ne (h ▸ eq_of_deriv_eq_zero hg hab he h₀ h0 hc.1
      (h ▸ hc.2.2.1.symm)).symm
    exact hg.planeDet_ne_zero_of_deriv_eq_zero he (not_samePt hab h₀ hc.1 hs)
      (not_samePt hab h₀ hc.2.1 ht) (not_samePt hab hc.1 hc.2.1 hc.ne) h0 hc.2.2.1
      (Or.inl (deriv_ne_zero_of_crossAt hg hab he hc))
  no_triple s hs t ht r hr h1 h2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hst, htr, hsr⟩ := hcon
    have hne : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x ≠ y →
        shadow F e x = shadow F e y → t₀ ≠ x := fun hx hy hxy hxeq h =>
      hxy (h ▸ eq_of_deriv_eq_zero hg hab he h₀ h0 hy (h ▸ hxeq))
    exact hg.ne_of_deriv_eq_zero_of_eq he (not_samePt hab h₀ hs (hne hs ht hst h1))
      (not_samePt hab h₀ ht (hne ht hr htr h2))
      (not_samePt hab h₀ hr (hne hr ht htr.symm h2.symm)) (not_samePt hab hs ht hst)
      (not_samePt hab hs hr hsr) (not_samePt hab ht hr htr) h0 h1 h2

/-- At the time of a double point with dependent velocities there is a tangency event. -/
theorem isTangencyEvent (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (himm : ∀ t ∈ Icc a b, deriv (shadow F e) t ≠ 0) {t₁ t₂ : ℝ}
    (hc : crossAt F a b e t₁ t₂)
    (hdet : planeDet (deriv (shadow F e) t₁) (deriv (shadow F e) t₂) = 0) :
    IsTangencyEvent F a b e t₁ t₂ := by
  -- no further parameter has the image of the tangency
  have hthird : ∀ w ∈ Icc a b, shadow F e w = shadow F e t₁ → w = t₁ ∨ w = t₂ := fun w hw hweq =>
    by_contra fun hcon => by
      push Not at hcon
      exact planeDet_ne_zero_of_three hg hab he hc.1 hc.2.1 hw hc.ne hcon.1.symm hcon.2.symm
        hc.2.2.1 (hc.2.2.1.symm.trans hweq.symm) hdet
  refine ⟨hp, hc, hdet, hg.injective_fderiv_tangency (i := 0) (j := 0)
    (fun _ => contDiff_shadow hF) he (not_samePt hab hc.1 hc.2.1 hc.ne) hc.2.2.1
    (Or.inl (himm _ hc.1)) hdet, himm, fun s t hst hdet' => ?_, fun s hs t ht r hr h1 h2 => ?_⟩
  · by_cases hsame : shadow F e s = shadow F e t₁
    · rcases hthird s hst.1 hsame with rfl | rfl <;>
        rcases hthird t hst.2.1 (hst.2.2.1.symm.trans hsame) with rfl | rfl
      · exact absurd rfl hst.ne
      · exact ⟨rfl, rfl⟩
      · exact absurd hst.2.2.2 (not_lt.2 hc.2.2.2.le)
      · exact absurd rfl hst.ne
    · have hne : ∀ {x y : ℝ}, (x = s ∨ x = t) → (y = t₁ ∨ y = t₂) → y ≠ x := by
        rintro x y hx hy rfl
        refine hsame ?_
        have e1 : shadow F e y = shadow F e s := by
          rcases hx with rfl | rfl
          exacts [rfl, hst.2.2.1.symm]
        rcases hy with rfl | rfl
        exacts [e1.symm, e1.symm.trans hc.2.2.1.symm]
      exact absurd hdet' (hg.planeDet_ne_zero_of_planeDet_eq_zero he
        (not_samePt hab hc.1 hc.2.1 hc.ne) (not_samePt hab hst.1 hst.2.1 hst.ne)
        (not_samePt hab hc.1 hst.1 (hne (.inl rfl) (.inl rfl)))
        (not_samePt hab hc.1 hst.2.1 (hne (.inr rfl) (.inl rfl)))
        (not_samePt hab hc.2.1 hst.1 (hne (.inl rfl) (.inr rfl)))
        (not_samePt hab hc.2.1 hst.2.1 (hne (.inr rfl) (.inr rfl)))
        hc.2.2.1 (Or.inl (himm _ hc.1)) hdet hst.2.2.1 (Or.inl (himm _ hst.1)))
  · by_contra hcon
    push Not at hcon
    obtain ⟨hst, htr, hsr⟩ := hcon
    by_cases hsame : shadow F e s = shadow F e t₁
    · obtain ⟨w, hw, hw1, hw2⟩ := exists_ne_of_three hst hsr htr t₁ t₂
      rcases hw with rfl | rfl | rfl
      · exact (hthird _ hs hsame).elim hw1 hw2
      · exact (hthird _ ht (h1.symm.trans hsame)).elim hw1 hw2
      · exact (hthird _ hr ((h1.trans h2).symm.trans hsame)).elim hw1 hw2
    · have hne : ∀ {x y : ℝ}, shadow F e x = shadow F e s → (y = t₁ ∨ y = t₂) → y ≠ x := by
        rintro x y hx hy rfl
        refine hsame (hx.symm.trans ?_)
        rcases hy with rfl | rfl
        exacts [rfl, hc.2.2.1.symm]
      have et := h1.symm
      have er := (h1.trans h2).symm
      exact hg.ne_of_planeDet_eq_zero he
        (not_samePt hab hc.1 hc.2.1 hc.ne) (not_samePt hab hs ht hst)
        (not_samePt hab hs hr hsr) (not_samePt hab ht hr htr)
        (not_samePt hab hc.1 hs (hne rfl (.inl rfl)))
        (not_samePt hab hc.1 ht (hne et (.inl rfl)))
        (not_samePt hab hc.1 hr (hne er (.inl rfl)))
        (not_samePt hab hc.2.1 hs (hne rfl (.inr rfl)))
        (not_samePt hab hc.2.1 ht (hne et (.inr rfl)))
        (not_samePt hab hc.2.1 hr (hne er (.inr rfl)))
        hc.2.2.1 (Or.inl (himm _ hc.1)) hdet h1 h2

/-- At the time of three different parameters of one image there is a triple point event. -/
theorem exists_isTripleEvent (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (himm : ∀ t ∈ Icc a b, deriv (shadow F e) t ≠ 0)
    (htrans : ∀ s t, crossAt F a b e s t →
      planeDet (deriv (shadow F e) s) (deriv (shadow F e) t) ≠ 0)
    {r : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hst : s ≠ t) (htr : t ≠ r)
    (hsr : s ≠ r) (h1 : shadow F e s = shadow F e t) (h2 : shadow F e t = shadow F e r) :
    ∃ t₁ t₂ t₃, IsTripleEvent F a b e t₁ t₂ t₃ := by
  obtain ⟨t₁, t₂, t₃, h₁₂, h₂₃⟩ :
      ∃ t₁ t₂ t₃, crossAt F a b e t₁ t₂ ∧ crossAt F a b e t₂ t₃ := by
    rcases hp.crossAt_or hs ht hst h1 with a₁ | a₁ <;>
      rcases hp.crossAt_or ht hr htr h2 with a₂ | a₂
    · exact ⟨s, t, r, a₁, a₂⟩
    · rcases hp.crossAt_or hs hr hsr (h1.trans h2) with a₃ | a₃
      · exact ⟨s, r, t, a₃, a₂⟩
      · exact ⟨r, s, t, a₃, a₁⟩
    · rcases hp.crossAt_or hs hr hsr (h1.trans h2) with a₃ | a₃
      · exact ⟨t, s, r, a₁, a₃⟩
      · exact ⟨t, r, s, a₂, a₃⟩
    · exact ⟨r, t, s, a₂, a₁⟩
  have h₁₃ : t₁ ≠ t₃ := fun h => by
    have := h₂₃.2.2.2.trans h₁₂.2.2.2
    rw [h] at this
    exact lt_irrefl _ this
  have hn12 := not_samePt hab h₁₂.1 h₁₂.2.1 h₁₂.ne
  have hn13 := not_samePt hab h₁₂.1 h₂₃.2.1 h₁₃
  have hn23 := not_samePt hab h₂₃.1 h₂₃.2.1 h₂₃.ne
  have hfour : ∀ x ∈ Icc a b, shadow F e x = shadow F e t₁ → x = t₁ ∨ x = t₂ ∨ x = t₃ := by
    intro x hx hxeq
    by_contra hcon
    push Not at hcon
    exact hg.ne_of_triple he hn12 hn13 (not_samePt hab h₁₂.1 hx hcon.1.symm) hn23
      (not_samePt hab h₂₃.1 hx hcon.2.1.symm) (not_samePt hab h₂₃.2.1 hx hcon.2.2.symm)
      h₁₂.2.2.1 h₂₃.2.2.1 ((h₁₂.2.2.1.trans h₂₃.2.2.1).symm.trans hxeq.symm)
  refine ⟨t₁, t₂, t₃, hp, h₁₂, h₂₃, hg.injective_fderiv_triple (i := 0) (j := 0) (k := 0)
    (fun _ => contDiff_shadow hF) he hn12 hn13 hn23 h₁₂.2.2.1 h₂₃.2.2.1, himm, htrans, hfour,
    fun x hx y hy z hz e1 e2 hxy hyz hxz => by_contra fun hne => ?_⟩
  have hd : ∀ {w v : ℝ}, shadow F e w = shadow F e x → (v = t₁ ∨ v = t₂ ∨ v = t₃) → v ≠ w := by
    rintro w v hw hv rfl
    refine hne (hw.symm.trans ?_)
    rcases hv with rfl | rfl | rfl
    exacts [rfl, h₁₂.2.2.1.symm, (h₁₂.2.2.1.trans h₂₃.2.2.1).symm]
  have ey := e1.symm
  have ez := (e1.trans e2).symm
  exact hg.ne_of_two_triples he hn12 hn13 hn23 (not_samePt hab hx hy hxy)
    (not_samePt hab hx hz hxz) (not_samePt hab hy hz hyz)
    (not_samePt hab h₁₂.1 hx (hd rfl (.inl rfl)))
    (not_samePt hab h₁₂.1 hy (hd ey (.inl rfl)))
    (not_samePt hab h₁₂.1 hz (hd ez (.inl rfl)))
    (not_samePt hab h₂₃.1 hx (hd rfl (.inr (.inl rfl))))
    (not_samePt hab h₂₃.1 hy (hd ey (.inr (.inl rfl))))
    (not_samePt hab h₂₃.1 hz (hd ez (.inr (.inl rfl))))
    (not_samePt hab h₂₃.2.1 hx (hd rfl (.inr (.inr rfl))))
    (not_samePt hab h₂₃.2.1 hy (hd ey (.inr (.inr rfl))))
    (not_samePt hab h₂₃.2.1 hz (hd ez (.inr (.inr rfl))))
    h₁₂.2.2.1 h₂₃.2.2.1 e1 e2

/-- **One event at a time.**  Near a time of a generic family the based Gauss diagrams are joined
by moves. -/
theorem sameCode_of_genericJets (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) :
    SameCode F a b e := by
  by_cases hcusp : ∃ t₀ ∈ Icc a b, deriv (shadow F e) t₀ = 0
  · obtain ⟨t₀, h₀, h0⟩ := hcusp
    exact (isCuspEvent hg hab he hp hF h₀ h0).sameCode hF
  push Not at hcusp
  by_cases htan : ∃ t₁ t₂, crossAt F a b e t₁ t₂ ∧
      planeDet (deriv (shadow F e) t₁) (deriv (shadow F e) t₂) = 0
  · obtain ⟨t₁, t₂, hc, hdet⟩ := htan
    exact (isTangencyEvent hg hab he hp hF hcusp hc hdet).sameCode hF
  push Not at htan
  by_cases htri : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, ∃ r ∈ Icc a b, s ≠ t ∧ t ≠ r ∧ s ≠ r ∧
      shadow F e s = shadow F e t ∧ shadow F e t = shadow F e r
  · obtain ⟨s, hs, t, ht, r, hr, hst, htr, hsr, h1, h2⟩ := htri
    obtain ⟨t₁, t₂, t₃, h⟩ :=
      exists_isTripleEvent hg hab he hp hF hcusp htan hs ht hr hst htr hsr h1 h2
    exact h.sameCode hF
  push Not at htri
  refine IsRegularTime.sameCode ⟨hp, hcusp, htan, fun s hs t ht r hr h1 h2 => ?_⟩ hF
  by_contra hcon
  push Not at hcon
  exact htri s hs t ht r hr hcon.1 hcon.2.1 hcon.2.2 h1 h2

end Generic

end LongLine

end
