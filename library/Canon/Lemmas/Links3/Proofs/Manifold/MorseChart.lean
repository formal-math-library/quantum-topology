import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.MorseBox
import Canon.Published2.Morse.GradientLike

/-!
# Boxes around critical points and Morse charts

In the proofs a box around a critical point of a function on a strip is a coordinate system of the
Morse lemma with further conditions on its size.  The two squares may come in any order, and in the
official charts the negative ones come first.

## Main definitions

* `Published3.Links.MorseChart.orderedCoord σ τ`: the coordinates, with a negative one first.
* `Published3.Links.MorseChart.morseIndex σ τ`: the number of negative signs.

## Main results

* `Published3.Links.MorseChart.isMorseBox_iff`: a box is an official chart of a certain size.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.MorseChart

/-- The two coordinates, exchanged when the sign `τ` of the second square is less than the sign `σ`
of the first. -/
noncomputable def orderedCoord (σ τ : ℝ) : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (if τ < σ then ContinuousLinearEquiv.prodComm ℝ ℝ ℝ else .refl ℝ (ℝ × ℝ)).trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

/-- The number of the negative signs among `σ` and `τ`. -/
noncomputable def morseIndex (σ τ : ℝ) : ℕ :=
  (if σ < 0 then 1 else 0) + if τ < 0 then 1 else 0

variable {g : ℝ × ℝ → ℝ} {t₀ t₁ σ τ d : ℝ} {z₀ : ℝ × ℝ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- The normal form of the Morse lemma in the ordered coordinates. -/
private theorem normalForm (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (q : ℝ × ℝ) (c : ℝ) :
    (c + ∑ i : Fin 2, if (i : ℕ) < morseIndex σ τ then -orderedCoord σ τ q i ^ 2
      else orderedCoord σ τ q i ^ 2) = c + σ * q.1 ^ 2 + τ * q.2 ^ 2 := by
  have h₁ : ¬(1 : ℝ) < 0 := by norm_num
  have h₂ : ¬(1 : ℝ) < -1 := by norm_num
  have h₃ : (-1 : ℝ) < 1 := by norm_num
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
    simp [morseIndex, orderedCoord, Fin.sum_univ_two, h₁, h₂, h₃] <;> ring

/-- **Boxes around critical points.**  A box of the proofs is an official Morse chart at the point,
in which the coordinates of the negative squares come first, with conditions on its size: it lies in
a given band of a strip, apart from its translates, and holds a disc of a given radius. -/
theorem isMorseBox_iff : Manifold3.SeifertIsotopy.Thin.IsMorseBox g t₀ t₁ z₀ e σ τ d ↔
    (Published2.Morse.IsMorseChart 𝓘(ℝ, ℝ × ℝ) g z₀ (morseIndex σ τ)
      (e.transHomeomorph (orderedCoord σ τ).toHomeomorph) ∧
        (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1)) ∧
      (∀ z ∈ e.source, |z.1| < 1 ∧ |z.2 - z₀.2| < 1 / 4 ∧ g z ∈ Ioo t₀ t₁) ∧
        0 < d ∧ ∀ q, Manifold3.SeifertIsotopy.Thin.sqRadius q ≤ 4 * d ^ 2 → q ∈ e.target := by
  constructor
  · rintro ⟨hd, hz, h0, hs, hs', hσ, hτ, hh, hi, hn, hb, hdisc⟩
    refine ⟨⟨⟨⟨?_, ?_, hz, ?_⟩, ?_, fun y hy => ?_⟩, hσ, hτ⟩,
      fun z h => ⟨hi z h, hn z h, hb z h⟩, hd, hdisc⟩
    · exact contMDiffOn_iff_contDiffOn.2 ((orderedCoord σ τ).contDiff.comp_contDiffOn hs)
    · exact contMDiffOn_iff_contDiffOn.2
        (hs'.comp (orderedCoord σ τ).symm.contDiff.contDiffOn fun _ h => h)
    · exact (congrArg (orderedCoord σ τ) h0).trans (map_zero _)
    · unfold morseIndex
      split_ifs <;> omega
    · exact (hh y hy).trans (normalForm hσ hτ _ _).symm
  · rintro ⟨⟨hc, hσ, hτ⟩, hi, hd, hdisc⟩
    have hs := (orderedCoord σ τ).symm.contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 hc.contMDiffOn)
    have hs' := (contMDiffOn_iff_contDiffOn.1 hc.contMDiffOn_symm).comp
      (orderedCoord σ τ).contDiff.contDiffOn (s := e.target) fun q hq => by
        change (orderedCoord σ τ).symm (orderedCoord σ τ q) ∈ e.target
        rwa [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hd, hc.mem_source, (orderedCoord σ τ).map_eq_zero_iff.1 hc.apply_eq_zero,
      hs.congr fun z _ => ((orderedCoord σ τ).symm_apply_apply (e z)).symm,
      hs'.congr fun q _ => congrArg e.symm ((orderedCoord σ τ).symm_apply_apply q).symm, hσ, hτ,
      fun z hz => (hc.apply_eq z hz).trans (normalForm hσ hτ _ _), fun z hz => (hi z hz).1,
      fun z hz => (hi z hz).2.1, fun z hz => (hi z hz).2.2, hdisc⟩

end Published3.Links.MorseChart
