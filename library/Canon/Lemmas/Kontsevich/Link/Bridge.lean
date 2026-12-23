/-
The Kontsevich integral of a Morse link is the integral of a link picture that presents it.
-/
import Canon.Lemmas.Kontsevich.Link.PairingSum
import Canon.Lemmas.Kontsevich.Link.RegularLevels
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# The Kontsevich integral of a link and of its link picture

For a link picture that presents a Morse link, the pairings of the Kontsevich integral at
decreasing regular levels are the words of pairs of edges of the picture.  Summing over the
words with a given chord diagram and integrating, the coefficient of a chord diagram without
isolated chord is a sum of iterated integrals of words, and the part of each degree of the
Kontsevich integral of the link is that of the picture.  The convergence of the iterated
integrals of the words without isolated chord enters as a hypothesis.

## Main results

* `LinkPicture.PresentsBy.integrableOn_integrand`: the integrand of the coefficient of a chord
  diagram without isolated chord is integrable.
* `LinkPicture.PresentsBy.coefficient_eq_sum`: the coefficient as a sum over words.
* `LinkPicture.PresentsBy.integral_term_eq`: the parts of the Kontsevich integrals of the link
  and of the link picture are the same.
-/

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPicture.PresentsBy

variable {L : Link3 k} {M : LinkPicture k} {P : Fin k → Picture}
  {φ : (Σ i, Fin (P i).c) ≃ Fin M.c} {s : ∀ i, Fin ((P i).c + 1) → ℝ}

/-- A word with a given chord diagram without isolated chord contributes an integrable function
to the sum over the words, if the integrands of such words are integrable. -/
theorem integrableOn_ite_wordIntegrand {m : ℕ}
    (hB : ∀ w : Fin m → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) →
      ¬ (wordDiagram M.up M.comp M.rank w).HasIsolatedChord →
        IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume) (D : OnCircles k)
    (hD : ¬ D.HasIsolatedChord) (w : Fin m → Fin M.c × Fin M.c) :
    IntegrableOn (fun τ =>
      if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up M.comp M.rank w = D then
        (wordSign M.up w : ℂ) * M.wordIntegrand w τ
      else 0) (integral.levels L m) := by
  by_cases hw : (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up M.comp M.rank w = D
  · simp only [if_pos hw]
    exact ((hB w hw.1 (hw.2 ▸ hD)).mono_set fun τ hτ => hτ.1).const_mul _
  · simp only [if_neg hw]
    exact integrable_zero _ _ _

/-- The integrand of the coefficient of a chord diagram without isolated chord is integrable
over the decreasing sequences of regular levels, if the integrands of the words without isolated
chord are integrable. -/
theorem integrableOn_integrand (hP : M.PresentsBy L P φ s) {m : ℕ}
    (hB : ∀ w : Fin m → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) →
      ¬ (wordDiagram M.up M.comp M.rank w).HasIsolatedChord →
        IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume) (D : OnCircles k)
    (hD : ¬ D.HasIsolatedChord) :
    IntegrableOn (integral.integrand L m D) (integral.levels L m) := by
  have h : IntegrableOn (fun τ => ∑ w : Fin m → Fin M.c × Fin M.c,
      if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up M.comp M.rank w = D then
        (wordSign M.up w : ℂ) * M.wordIntegrand w τ
      else 0) (integral.levels L m) :=
    integrable_finsetSum _ fun w _ => integrableOn_ite_wordIntegrand hB D hD w
  exact h.congr_fun (fun τ hτ => (hP.integrand_eq_sum hτ.1 hτ.2 D).symm)
    (hP.measurableSet_regular m)

/-- The coefficient of a chord diagram without isolated chord in the Kontsevich integral of the
link is the sum over the words with that diagram of their signed iterated integrals, if the
integrands of the words without isolated chord are integrable. -/
theorem coefficient_eq_sum (hP : M.PresentsBy L P φ s) {m : ℕ}
    (hB : ∀ w : Fin m → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) →
      ¬ (wordDiagram M.up M.comp M.rank w).HasIsolatedChord →
        IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume) (D : OnCircles k)
    (hD : ¬ D.HasIsolatedChord) :
    integral.coefficient L m D = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∑ w : Fin m → Fin M.c × Fin M.c,
        if (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up M.comp M.rank w = D then
          (wordSign M.up w : ℂ) * M.wordIntegral w
        else 0 := by
  have hS : MeasurableSet (integral.levels L m) := hP.measurableSet_regular m
  rw [integral.coefficient_eq]
  congr 1
  rw [setIntegral_congr_fun hS fun τ hτ => hP.integrand_eq_sum hτ.1 hτ.2 D,
    integral_finsetSum _ fun w _ => integrableOn_ite_wordIntegrand hB D hD w]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : (∀ j, (w j).1 < (w j).2) ∧ wordDiagram M.up M.comp M.rank w = D
  · simp only [if_pos hw]
    rw [integral_const_mul]
    congr 1
    exact hP.setIntegral_regular_wordIntegrand w
  · simp only [if_neg hw, integral_zero]

/-- The part of degree `m` of the Kontsevich integral of a link is that of a link picture that
presents it, if the integrands of the words of `m` chords without isolated chord are
integrable. -/
theorem integral_term_eq (hP : M.PresentsBy L P φ s) {m : ℕ}
    (hB : ∀ w : Fin m → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) →
      ¬ (wordDiagram M.up M.comp M.rank w).HasIsolatedChord →
        IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume) :
    integral.term L m = M.term m := by
  classical
  set c : ℂ := ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m with hc
  set a : (Fin m → Fin M.c × Fin M.c) → ℂ :=
    fun w => (wordSign M.up w : ℂ) * M.wordIntegral w with ha
  set W : Finset (Fin m → Fin M.c × Fin M.c) :=
    Finset.univ.filter fun w => ∀ j, (w j).1 < (w j).2 with hW
  set T : Finset (OnCircles k) := W.image (wordDiagram M.up M.comp M.rank) with hT
  -- the term of a diagram
  have h1 : ∀ D : OnCircles k, integral.coefficient L m D • ReducedSpace.of ℂ D =
      (c * ∑ w ∈ W, if wordDiagram M.up M.comp M.rank w = D then a w else 0) •
        ReducedSpace.of ℂ D := by
    intro D
    by_cases hD : D.HasIsolatedChord
    · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, smul_zero, smul_zero]
    · rw [hP.coefficient_eq_sum hB D hD, hW, Finset.sum_filter]
      congr 2
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : ∀ j, (w j).1 < (w j).2
      · rw [if_pos h]
        by_cases hd : wordDiagram M.up M.comp M.rank w = D
        · rw [if_pos ⟨h, hd⟩, if_pos hd]
        · rw [if_neg fun hh => hd hh.2, if_neg hd]
      · rw [if_neg h, if_neg fun hh => h hh.1]
  -- the diagrams of the words
  have h2 : ∀ D : OnCircles k,
      (∑ᶠ (_ : D.order = m), integral.coefficient L m D • ReducedSpace.of ℂ D) =
        if D ∈ T then
          (c * ∑ w ∈ W, if wordDiagram M.up M.comp M.rank w = D then a w else 0) •
            ReducedSpace.of ℂ D
        else 0 := by
    intro D
    by_cases hD : D ∈ T
    · have ho : D.order = m := by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hD
        exact order_ofEndpoints _
      rw [if_pos hD, finsum_eq_if, if_pos ho, h1]
    · rw [if_neg hD, finsum_eq_if]
      split_ifs
      · rw [h1,
          Finset.sum_eq_zero fun w hw => if_neg fun h => hD (Finset.mem_image.2 ⟨w, hw, h⟩),
          mul_zero, zero_smul]
      · rfl
  have h3 : ∀ w ∈ W, ∑ D ∈ T, (if wordDiagram M.up M.comp M.rank w = D then a w else 0) •
      ReducedSpace.of ℂ D = a w • ReducedSpace.of ℂ (wordDiagram M.up M.comp M.rank w) := by
    intro w hw
    rw [Finset.sum_eq_single (wordDiagram M.up M.comp M.rank w)]
    · rw [if_pos rfl]
    · intro D _ hne
      rw [if_neg (Ne.symm hne), zero_smul]
    · intro h
      exact absurd (Finset.mem_image_of_mem _ hw) h
  unfold integral.term
  rw [finsum_congr h2, finsum_eq_sum_of_support_subset _ (s := T) (fun D hD => by
    by_contra h
    exact hD (if_neg h)), Finset.sum_congr rfl fun D hD => if_pos hD]
  simp only [mul_smul, Finset.sum_smul]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl h3]
  unfold LinkPicture.term
  rw [hW, Finset.sum_filter]

end LinkPicture.PresentsBy

end LinkInvariance

end Kontsevich

end
