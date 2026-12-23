/-
Iterated integrals of words of functions that depend smoothly on a parameter.
-/
import Canon.Lemmas.Analysis.Hadamard

/-!
# Iterated integrals of words

For functions `g q` of a real variable indexed by letters `q`, the iterated integral of a word
`q₀ q₁ ⋯` from `b` to `a` is the integral over `s` from `b` to `a` of `g q₀ s` times the iterated
integral of the rest of the word from `b` to `s` (`Kontsevich.Invariance.iterInt`).

If the functions depend jointly smoothly on a parameter and the lower limit moves smoothly with
the parameter, the iterated integrals are jointly smooth in the parameter and the upper limit
(`Kontsevich.Invariance.contDiffOn_iterInt`): the integral from `b` to `t` is `t - b` times an
integral over `[0, 1]`, which depends smoothly on parameters.  The derivative in the upper limit
is given by the fundamental theorem of calculus
(`Kontsevich.Invariance.hasDerivAt_iterInt_cons`).
-/

open scoped ContDiff
open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

section Iter

variable {Q : Type*}

/-- The iterated integral from `b` to `a` of a word `q₀ q₁ ⋯` in letters `q` with functions
`g q`: the integral over `s` from `b` to `a` of `g q₀ s` times the iterated integral of the rest
of the word from `b` to `s`; it is `1` for the empty word. -/
def iterInt (g : Q → ℝ → ℂ) : List Q → ℝ → ℝ → ℂ
  | [], _, _ => 1
  | q :: w, a, b => ∫ s in b..a, g q s * iterInt g w s b

/-- The iterated integral of the empty word is `1`. -/
theorem iterInt_nil (g : Q → ℝ → ℂ) (a b : ℝ) : iterInt g [] a b = 1 := rfl

/-- The iterated integral of a word with a first letter, as an integral over the variable of
that letter. -/
theorem iterInt_cons (g : Q → ℝ → ℂ) (q : Q) (w : List Q) (a b : ℝ) :
    iterInt g (q :: w) a b = ∫ s in b..a, g q s * iterInt g w s b := rfl

/-- The iterated integral of a nonempty word over an interval of length zero vanishes. -/
theorem iterInt_cons_self (g : Q → ℝ → ℂ) (q : Q) (w : List Q) (b : ℝ) :
    iterInt g (q :: w) b b = 0 := by
  rw [iterInt_cons, intervalIntegral.integral_same]

/-- For functions that are continuous on an open interval containing the lower limit, the
iterated integrals are continuous in the upper limit on the interval, and the iterated integral
of a word with a first letter has the derivative given by the fundamental theorem of
calculus. -/
theorem continuousOn_iterInt_and_hasDerivAt {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {g : Q → ℝ → ℂ} (hg : ∀ q, ContinuousOn (g q) I) {b : ℝ} (hb : b ∈ I) (w : List Q) :
    ContinuousOn (fun s => iterInt g w s b) I ∧ ∀ (q : Q) (t : ℝ), t ∈ I →
      HasDerivAt (fun s => iterInt g (q :: w) s b) (g q t * iterInt g w t b) t := by
  have step : ∀ w : List Q, ContinuousOn (fun s => iterInt g w s b) I → ∀ (q : Q) (t : ℝ),
      t ∈ I → HasDerivAt (fun s => iterInt g (q :: w) s b) (g q t * iterInt g w t b) t := by
    intro w hc q t ht
    have hh : ContinuousOn (fun s => g q s * iterInt g w s b) I := (hg q).mul hc
    exact intervalIntegral.integral_hasDerivAt_right
      (hh.mono (hIc.ordConnected.uIcc_subset hb ht)).intervalIntegrable
      (hh.stronglyMeasurableAtFilter hI t ht) (hh.continuousAt (hI.mem_nhds ht))
  have hcont : ∀ w : List Q, ContinuousOn (fun s => iterInt g w s b) I := by
    intro w
    induction w with
    | nil => exact continuousOn_const
    | cons q w ih => exact fun t ht => (step w ih q t ht).continuousAt.continuousWithinAt
  exact ⟨hcont w, step w (hcont w)⟩

/-- The iterated integrals of jointly smooth functions, from a smoothly moving lower limit, are
jointly smooth in the parameter and the upper limit. -/
theorem contDiffOn_iterInt {Λ I : Set ℝ} (hΛ : IsOpen Λ) (hI : IsOpen I) (hΛc : Convex ℝ Λ)
    (hIc : Convex ℝ I) {φ : Q → ℝ → ℝ → ℂ}
    (hφ : ∀ q, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ q p.1 p.2) (Λ ×ˢ I)) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ ∞ b Λ) (hbI : ∀ ξ ∈ Λ, b ξ ∈ I) (w : List Q) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => iterInt (fun q => φ q p.1) w p.2 (b p.1)) (Λ ×ˢ I) := by
  induction w with
  | nil => exact contDiffOn_const
  | cons q w ih =>
    have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
        φ q p.1 p.2 * iterInt (fun q => φ q p.1) w p.2 (b p.1)) (Λ ×ˢ I) := (hφ q).mul ih
    have h1 : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => z.1.1) ((Λ ×ˢ I) ×ˢ Icc (0 : ℝ) 1) :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => b z.1.1) ((Λ ×ˢ I) ×ˢ Icc (0 : ℝ) 1) :=
      hb.comp h1 fun z hz => hz.1.1
    have h3 : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => z.1.2) ((Λ ×ˢ I) ×ˢ Icc (0 : ℝ) 1) :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    have h4 : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => z.2) ((Λ ×ˢ I) ×ˢ Icc (0 : ℝ) 1) :=
      contDiff_snd.contDiffOn
    have hm : ContDiffOn ℝ ∞
        (fun z : (ℝ × ℝ) × ℝ => (z.1.1, b z.1.1 + (z.1.2 - b z.1.1) * z.2))
        ((Λ ×ˢ I) ×ˢ Icc (0 : ℝ) 1) := h1.prodMk (h2.add ((h3.sub h2).mul h4))
    have hmaps : MapsTo (fun z : (ℝ × ℝ) × ℝ => (z.1.1, b z.1.1 + (z.1.2 - b z.1.1) * z.2))
        ((Λ ×ˢ I) ×ˢ Icc (0 : ℝ) 1) (Λ ×ˢ I) := by
      rintro ⟨⟨ξ, t⟩, u⟩ ⟨⟨hξ, ht⟩, hu⟩
      refine ⟨hξ, ?_⟩
      have e : b ξ + (t - b ξ) * u = (1 - u) • b ξ + u • t := by
        simp only [smul_eq_mul]
        ring
      change b ξ + (t - b ξ) * u ∈ I
      rw [e]
      exact hIc (hbI ξ hξ) ht (sub_nonneg.2 hu.2) hu.1 (by ring)
    have hψ : ContDiffOn ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) =>
        φ q p.1 (b p.1 + (p.2 - b p.1) * u) *
          iterInt (fun q => φ q p.1) w (b p.1 + (p.2 - b p.1) * u) (b p.1))
        ((Λ ×ˢ I) ×ˢ Icc (0 : ℝ) 1) := hG.comp hm hmaps
    have hint := contDiffOn_intervalIntegral_of_convex (hΛc.prod hIc) (hΛ.prod hI).uniqueDiffOn hψ
    have hfac : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.2 - b p.1) (Λ ×ˢ I) :=
      contDiff_snd.contDiffOn.sub (hb.comp contDiff_fst.contDiffOn fun p hp => hp.1)
    refine (hfac.smul hint).congr fun p _ => ?_
    have e := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun s => φ q p.1 s * iterInt (fun q => φ q p.1) w s (b p.1)) (p.2 - b p.1) (b p.1)
    rw [mul_zero, add_zero, mul_one, add_sub_cancel] at e
    rw [iterInt_cons]
    exact e.symm

/-- The derivative of an iterated integral in its upper limit. -/
theorem hasDerivAt_iterInt_cons {Λ I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {φ : Q → ℝ → ℝ → ℂ} (hφ : ∀ q, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ q p.1 p.2) (Λ ×ˢ I))
    (q : Q) (w : List Q) {ξ t b : ℝ} (hξ : ξ ∈ Λ) (ht : t ∈ I) (hb : b ∈ I) :
    HasDerivAt (fun s => iterInt (fun q => φ q ξ) (q :: w) s b)
      (φ q ξ t * iterInt (fun q => φ q ξ) w t b) t := by
  have hg : ∀ q, ContinuousOn (φ q ξ) I := fun q =>
    (hφ q).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hξ, hs⟩
  exact (continuousOn_iterInt_and_hasDerivAt hI hIc hg hb w).2 q t ht

end Iter

end Invariance

end Kontsevich
