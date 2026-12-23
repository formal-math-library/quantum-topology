/-
The number of critical points on the two sides of a birth.
-/
import Canon.Lemmas.Kontsevich.Invariance.MorseStep
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots
import Canon.Lemmas.Kontsevich.Invariance.Window
import Canon.Lemmas.Kontsevich.Invariance.WindowCount

/-!
# The number of critical points at a birth

Knots joined by steps have the same number of critical points of the height
(`Kontsevich.Invariance.MorseJoined.numCritical_eq`).  At a birth, a knot that is joined by steps
to the knot `F u` on the side of the new pair, coincides with `F u` on the inner half of the
window and with the knot `F v` of the other side outside the window, and has no critical point on
the collar, shows that `F u` has two more critical points than `F v`
(`Kontsevich.Invariance.numCritical_eq_add_two_of_hybrid`).
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- Knots joined by steps have the same number of critical points of the height. -/
theorem MorseJoined.numCritical_eq {K K' : Knot3} (h : MorseJoined K K') :
    numCritical K 0 = numCritical K' 0 :=
  MorseJoined.eq_of_forall (fun K => numCritical K 0)
    (fun _ hF _ _ hab hM _ _ => numCritical_eq_of_isMorse_family hF hab hM) h

/-- The count at a birth.  Let `u` be a time on the side of the pair and `v` a time on the other
side, both in the range of a window of the birth, and let the knot `K₁` be joined by steps to
`F u`, coincide with `F u` on the inner half of the window and with the Morse knot `F v` outside
the inner part of the window, and have no critical point of the height on the collar.  Then `F u`
has two more critical points than `F v`. -/
theorem numCritical_eq_add_two_of_hybrid {F : ℝ → Knot3} {e s₀ r ρ ν₀ ν₁ d c η : ℝ}
    (hW : IsFoldWindow F e s₀ r ρ ν₀ ν₁ d c η) {u v : ℝ} (hu : |u - e| ≤ ρ) (hv : |v - e| ≤ ρ)
    (hsu : (u - e) * birthSign F e s₀ < 0) (hsv : 0 < (v - e) * birthSign F e s₀)
    (hMv : (F v).IsMorse) {K₁ : Knot3} (hstep : MorseJoined (F u) K₁) {μ₀ μ₁ κ c₀ η' : ℝ}
    (hmod : IsWindowModif (F v) K₁ s₀ r μ₀ μ₁ κ c₀ η')
    (hin : ∀ s, |s - s₀| ≤ r / 2 → K₁ 0 s = F u 0 s)
    (hcol : ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
      0 < iteratedDeriv 3 ((F e).height 0) s₀ * deriv (K₁.height 0) s) :
    numCritical (F u) 0 = numCritical (F v) 0 + 2 := by
  obtain ⟨x₁, x₂, hx1, hx12, hx2, hc1, hc2, hl, hm, hr'⟩ := hW.pair u hu hsu
  have hcolu := hW.collar u hu
  have hcpos := hW.c_pos
  have hx₁r : |x₁ - s₀| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
  have hx₂r : |x₂ - s₀| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
  have hx₁in : |x₁ - s₀| < r / 2 := by
    by_contra hge
    push Not at hge
    have := hcolu x₁ hge hx₁r
    rw [hc1, mul_zero] at this
    linarith
  have hx₂in : |x₂ - s₀| < r / 2 := by
    by_contra hge
    push Not at hge
    have := hcolu x₂ hge hx₂r
    rw [hc2, mul_zero] at this
    linarith
  have hderiv : ∀ s, |s - s₀| < r / 2 →
      deriv (K₁.height 0) s = deriv ((F u).height 0) s := fun s hs => by
    refine Filter.EventuallyEq.deriv_eq ?_
    have hopen : IsOpen {t : ℝ | |t - s₀| < r / 2} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hs] with t ht
    change K₁ 0 t 2 = F u 0 t 2
    rw [hin t (le_of_lt ht)]
  rw [hstep.numCritical_eq]
  refine numCritical_eq_add_two_of_window hMv hW.r_pos hW.r_lt hmod.eq_out (fun s hs h0 => ?_)
    hx12.ne hx₁r hx₂r fun s hs => ?_
  · have := hW.nopair v hv hsv s hs
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  · by_cases hs2 : |s - s₀| < r / 2
    · rw [hderiv s hs2]
      refine ⟨fun h0 => ?_, ?_⟩
      · by_contra hne
        push Not at hne
        rcases lt_trichotomy s x₁ with h1 | h1 | h1
        · have := hl s (by linarith [(abs_le.1 hs).1]) h1
          rw [h0, mul_zero] at this
          exact lt_irrefl _ this
        · exact hne.1 h1
        · rcases lt_trichotomy s x₂ with h2 | h2 | h2
          · have := hm s h1 h2
            rw [h0, mul_zero] at this
            exact lt_irrefl _ this
          · exact hne.2 h2
          · have := hr' s h2 (by linarith [(abs_le.1 hs).2])
            rw [h0, mul_zero] at this
            exact lt_irrefl _ this
      · rintro (rfl | rfl)
        · exact hc1
        · exact hc2
    · push Not at hs2
      have hpos := hcol s hs2 hs
      refine ⟨fun h0 => ?_, ?_⟩
      · rw [h0, mul_zero] at hpos
        exact absurd hpos (lt_irrefl _)
      · rintro (rfl | rfl)
        · exact absurd hx₁in (not_lt.2 hs2)
        · exact absurd hx₂in (not_lt.2 hs2)

end Invariance

end Kontsevich

end
