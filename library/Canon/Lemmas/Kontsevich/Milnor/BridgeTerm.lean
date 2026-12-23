/-
The Kontsevich integral of a tangle made of strings, without its framing, as a sum over the words
of a string picture that presents it.
-/
import Canon.Lemmas.Kontsevich.Milnor.Bridge

/-!
# The unframed Kontsevich integral of a tangle and the words of a string picture

Let the string picture `M` present the tangle `T`, the edges being numbered string after string
and every string having an edge.  The coefficient of a chord diagram on the strings in the
Kontsevich integral of `T` is the sum of the signed iterated integrals of the words of pairs of
edges with that diagram.  Summing over the diagrams, the part of each degree of the integral of
`T` without its framing is the sum, over the words of pairs of edges, of the signed iterated
integral of the word times the deframing of its chord diagram.  Only the convergence of the
iterated integrals of the words whose diagram has a nonzero deframing enters, as a hypothesis.

## Main results

* `StringPicture.PresentsBy.unframedTerm_eq_sum`, `StringPicture.Presents.unframedTerm_eq_sum`:
  the part of degree `d` of the integral of the tangle without its framing as a sum over words.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

variable {m : ℕ}

namespace StringPicture

variable {M : StringPicture m} {T : TangleB m 0}

/-- The part of degree `d` of the Kontsevich integral of a tangle without its framing is the
sum, over the words of `d` pairs `e < f` of edges of a string picture that presents the tangle,
of the signed iterated integral of the word times the deframing of its chord diagram on the
strings, divided by `(2πi) ^ d`, if the integrands of the words whose diagram has a nonzero
deframing are integrable. -/
theorem PresentsBy.unframedTerm_eq_sum {a b : Fin M.c → ℝ} (hP : M.PresentsBy T a b)
    (hmono : Monotone M.strand) (hsurj : Function.Surjective M.strand) (d : ℕ)
    (hB : ∀ w : Fin d → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) →
      stringLinkIntegral.deframed (M.wordFeet w) ≠ 0 →
        IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume) :
    stringLinkIntegral.unframedTerm T d = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d •
      ∑ w : Fin d → Fin M.c × Fin M.c,
        if ∀ j, (w j).1 < (w j).2 then
          (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) •
            stringLinkIntegral.deframed (M.wordFeet w)
        else 0 := by
  classical
  set c : ℂ := ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d with hc
  set α : (Fin d → Fin M.c × Fin M.c) → ℂ :=
    fun w => (wordSign M.up w : ℂ) * M.wordIntegral w with hα
  set S : Finset (Fin d → Fin M.c × Fin M.c) :=
    Finset.univ.filter fun w => ∀ j, (w j).1 < (w j).2 with hS
  set I : Finset (Fin m → List (Fin d × Bool)) := S.image M.wordFeet with hI
  -- the term of a diagram
  have h1 : ∀ W : Fin m → List (Fin d × Bool),
      stringLinkIntegral.coefficient T d W • stringLinkIntegral.deframed W =
        (c * ∑ w ∈ S, if M.wordFeet w = W then α w else 0) • stringLinkIntegral.deframed W := by
    intro W
    by_cases hW : stringLinkIntegral.deframed W = 0
    · rw [hW, smul_zero, smul_zero]
    · rw [hP.coefficient_eq_sum hmono hsurj W fun w hw hwW => hB w hw (hwW ▸ hW), hS,
        Finset.sum_filter]
      congr 2
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : ∀ j, (w j).1 < (w j).2
      · rw [if_pos h]
        by_cases hd : M.wordFeet w = W
        · rw [if_pos ⟨h, hd⟩, if_pos hd]
        · rw [if_neg fun hh => hd hh.2, if_neg hd]
      · rw [if_neg h, if_neg fun hh => h hh.1]
  -- the diagram of a word
  have h3 : ∀ w ∈ S, ∑ W ∈ I, (if M.wordFeet w = W then α w else 0) •
      stringLinkIntegral.deframed W = α w • stringLinkIntegral.deframed (M.wordFeet w) := by
    intro w hw
    rw [Finset.sum_eq_single (M.wordFeet w)]
    · rw [if_pos rfl]
    · intro W _ hne
      rw [if_neg (Ne.symm hne), zero_smul]
    · intro h
      exact absurd (Finset.mem_image_of_mem _ hw) h
  -- the diagrams of the words
  have h2 : ∀ W : Fin m → List (Fin d × Bool), W ∉ I →
      (c * ∑ w ∈ S, if M.wordFeet w = W then α w else 0) • stringLinkIntegral.deframed W = 0 := by
    intro W hW
    rw [Finset.sum_eq_zero fun w hw => if_neg fun hh => hW (Finset.mem_image.2 ⟨w, hw, hh⟩),
      mul_zero, zero_smul]
  have h4 : ∑ W ∈ I, (c * ∑ w ∈ S, if M.wordFeet w = W then α w else 0) •
      stringLinkIntegral.deframed W =
      c • ∑ w ∈ S, α w • stringLinkIntegral.deframed (M.wordFeet w) := by
    simp only [mul_smul, Finset.sum_smul]
    rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl h3]
  unfold stringLinkIntegral.unframedTerm
  rw [finsum_congr h1, finsum_eq_sum_of_support_subset _ (s := I) (fun W hW => by
    by_contra h
    exact hW (h2 W h)), h4, hS, Finset.sum_filter]

/-- The part of degree `d` of the Kontsevich integral without framing of a tangle that a string
picture presents, as a sum over the words of pairs of edges of the picture. -/
theorem Presents.unframedTerm_eq_sum (hMT : M.Presents T) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (d : ℕ)
    (hB : ∀ w : Fin d → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) →
      stringLinkIntegral.deframed (M.wordFeet w) ≠ 0 →
        IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume) :
    stringLinkIntegral.unframedTerm T d = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d •
      ∑ w : Fin d → Fin M.c × Fin M.c,
        if ∀ j, (w j).1 < (w j).2 then
          (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) •
            stringLinkIntegral.deframed (M.wordFeet w)
        else 0 := by
  obtain ⟨a, b, hP⟩ := StringPicture.presents_iff.1 hMT
  exact hP.unframedTerm_eq_sum hmono hsurj d hB

end StringPicture

end Milnor

end Kontsevich

end
