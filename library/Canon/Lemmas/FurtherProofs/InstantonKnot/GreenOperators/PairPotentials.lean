/-
Signs of pairs of operators over a line, seen from complex signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths

/-!
# The potentials of pairs

Two operators over a line stand beside each other, and then they become complex linear.  Their
coherent signs are complex signs, up to a number for each pair of limits.  Where the limits jump,
the coherent signs are products of two of these numbers.

## Main result

* `FurtherProofs.InstantonKnot.AreLinearSigns.exists_potential`: **the potentials of pairs.**
-/

open Filter MeasureTheory Set Topology
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R : PathOperator H}
  {R' : PathOperator H'} {J C r : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {σ : ℝ}
  {hσ : σ * σ = 1} {𝓛 𝓜 : Type*} {p : 𝓛 → unitInterval → H →L[ℝ] H}
  {q : 𝓜 → unitInterval → H' →L[ℝ] H'} {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 →
    BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
  {f : (unitInterval → WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')) →
    BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}

/-- **The potentials of pairs.**  The signs of the operators from the label `o` to the pairs
`(s, i)`, beside the signs `f` which agree with complex ones, are numbers `F s i`.  Between two
pairs, and between two limits with one partner, the ratio of coherent signs and complex ones is the
product of their numbers. -/
theorem AreLinearSigns.exists_potential (hf : AreLinearSigns hσ (greenSum R R') J C r f)
    (hτ₀ : IsGreenLine hσ R (fun s => p s 0) τ₀) (hτ' : IsGreenLine hσ R' (fun i => q i 0) τ')
    (hτ : IsGreenLine hσ (greenSum R R') (fun s : 𝓛 × 𝓜 => termSum (p s.1 0) (q s.2 0)) τ)
    (h : ∀ {s t k l m n} {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
      {T : SquarePaths H' × (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)}, Even (k + l) →
        Even (m + n) → corner S ∈ greenHull σ R (p s.1 0) (p t.1 0) →
          corner T ∈ greenHull σ R' (q s.2 0) (q t.2 0) → S.IsInvertible → T.IsInvertible →
            τ s t (greenTogether S T) = τ₀ s.1 t.1 S * τ' s.2 t.2 T)
    (hJ : IsComplexFor (greenSum R R') J C) {o : 𝓛 × 𝓜}
    (ho : termSum (p o.1 0) (q o.2 0) = r) :
    ∃ F : 𝓛 → 𝓜 → ℤ, (∀ s i, F s i * F s i = 1) ∧
      (∀ {s i}, ArePartnerPaths R R' J C (p s) (q i) →
        IsMultiple (F s i) (greenHull σ (greenSum R R') r (termSum (p s 0) (q i 0))) (τ o (s, i))
          (f (besidePath J C (p s) (q i)))) ∧
      (∀ {s t i j}, ArePartnerPaths R R' J C (p s) (q i) → ArePartnerPaths R R' J C (p t) (q j) →
        IsPathRatio σ (greenSum R R') J C (besidePath J C (p s) (q i)) (besidePath J C (p t) (q j))
          (τ (s, i) (t, j)) (F s i * F t j)) ∧
      ∀ {s t i}, ArePartnerPaths R R' J C (p s) (q i) → ArePartnerPaths R R' J C (p t) (q i) →
        IsRatioBeside σ R R' J C (p s) (p t) (q i 1) (τ₀ s t) (F s i * F t i) := by
  classical
  obtain ⟨E, -, h1, h2⟩ := hτ₀.exists_isRatioBeside hτ' hτ h hJ
  have hp {s i} (hs : ArePartnerPaths R R' J C (p s) (q i)) :
      IsLinearPath (greenSum R R') J C (besidePath J C (p s) (q i)) :=
    ⟨continuous_besidePath hs.continuous_fst hs.continuous_snd, hs.isInvertible hJ, by
      rw [besidePath_one]
      exact hJ.conjugateTerm_linearTerm _⟩
  have h3 (s i) : ∃ c : ℤ, c * c = 1 ∧ (ArePartnerPaths R R' J C (p s) (q i) →
      IsMultiple c (greenHull σ (greenSum R R') r (termSum (p s 0) (q i 0))) (τ o (s, i))
        (f (besidePath J C (p s) (q i)))) := by
    by_cases hs : ArePartnerPaths R R' J C (p s) (q i)
    · have h4 := hτ.isSignedLine.orients o (s, i)
      have h5 := hf.orients (hp hs)
      obtain ⟨a, h6⟩ := (hτ.isSignedLine.isGlueing o (s, i) (s, i)).exists
      have h6 := h6.first
      simp only [ho] at h4 h6
      rw [besidePath_zero] at h5
      exact (h4.exists_isMultiple h5 h6).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨1, one_mul 1, fun h => absurd h hs⟩
  choose F hF hF' using h3
  have h4 {s t i j} (hs : ArePartnerPaths R R' J C (p s) (q i))
      (ht : ArePartnerPaths R R' J C (p t) (q j)) : E s i * E t j = F s i * F t j := by
    have h5 {s i} : ∃ (m n : ℕ) (T : SquarePaths (WithLp 2 (H × H')) × (Fin m → ℝ) →L[ℝ]
        SquarePaths (WithLp 2 (H × H')) × (Fin n → ℝ)),
        corner T ∈ greenHull σ (greenSum R R') r (termSum (p s 0) (q i 0)) ∧ T.IsInvertible := by
      obtain ⟨a, h6⟩ := (hτ.isSignedLine.isGlueing o (s, i) (s, i)).exists
      have h6 := h6.first.exists_isInvertible
      simp only [ho] at h6
      exact h6
    obtain ⟨m, n, T, hT, hTi⟩ := h5 (s := s) (i := i)
    obtain ⟨m', n', T', hT', hTi'⟩ := h5 (s := t) (i := j)
    have h6 := hf.mul_eq hτ (k := o) (i := (s, i)) (j := (t, j)) ho (hp hs) (hp ht)
      (besidePath_zero _ _).symm (besidePath_zero _ _).symm (by rwa [besidePath_zero]) hTi
      (by rwa [besidePath_zero]) hTi' (h1 hs ht)
    have h7 := hτ.isSignedLine.orients o (s, i)
    have h8 := hτ.isSignedLine.orients o (t, j)
    simp only [ho] at h7 h8
    rw [← h6, hF' s i hs T hT hTi, hF' t j ht T' hT' hTi']
    linear_combination F s i * F t j * (τ o (t, j) T' * τ o (t, j) T' * h7.mul_self hT hTi +
      h8.mul_self hT' hTi')
  exact ⟨F, hF, fun {s i} => hF' s i, fun hs ht => h4 hs ht ▸ h1 hs ht,
    fun hs ht => h4 hs ht ▸ h2 hs ht⟩

end FurtherProofs.InstantonKnot
