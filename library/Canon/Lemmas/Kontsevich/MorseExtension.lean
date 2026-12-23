/-
The passage from Morse links to all links in the normalisations of the Kontsevich integral.
-/
import Canon.Kontsevich.Normalized
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.MorsePosition

/-!
# The value of a function of Morse links on an arbitrary link

The final and the normalised Kontsevich integral are quotients formed on Morse links, and a link
that is not a Morse link gets the value of the quotient on the Morse links isotopic to it
(`Kontsevich.finalIntegral.extend`). This file holds the elementary facts on this passage: it
changes nothing on Morse links, the value it picks is the only possible one, because every link
is isotopic to a Morse link, and it turns a function that is constant on the isotopic Morse links
into an isotopy invariant of all links.

## Main results

* `Kontsevich.finalIntegral.extend_of_isMorse`: on a Morse link nothing changes.
* `Kontsevich.finalIntegral.extend_eq_of_forall`: the value is the common value on the Morse links
  of the isotopy class, whenever there is one.
* `Kontsevich.finalIntegral.extend_eq_zero_of_ne`: a link that is not Morse gets zero when two
  Morse links isotopic to it have different values.
* `Kontsevich.finalIntegral.extend_eq_of_isotopic`: a function that agrees on isotopic Morse links
  extends to an isotopy invariant.
-/

open scoped Manifold

namespace Kontsevich

open ChordDiagram

variable {n : ℕ}

namespace finalIntegral

/-- On a Morse link the extension of a function of Morse links is the function itself. -/
theorem extend_of_isMorse
    (f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → Completed ℂ n)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) : extend f L = f L :=
  if_pos hL

/-- If the function `f` takes the value `x` on every Morse link isotopic to `L`, then its
extension takes the value `x` at `L`. The link `L` may be Morse or not; the value picked by the
extension is `x` because some Morse link is isotopic to `L`. -/
theorem extend_eq_of_forall
    {f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → Completed ℂ n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {x : Completed ℂ n}
    (h : ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' → L'.IsMorse → f L' = x) :
    extend f L = x := by
  unfold extend
  split_ifs with hL hex
  · exact h L (Knot.Link.IsotopicB.refl L) hL
  · obtain ⟨L', hiso, hM⟩ := L.exists_isotopic_isMorse
    exact (hex.choose_spec L' hiso hM).symm.trans (h L' hiso hM)
  · exact absurd ⟨x, h⟩ hex

/-- A link that is not a Morse link gets the value zero when the function takes different values
on two Morse links isotopic to it. -/
theorem extend_eq_zero_of_ne
    {f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → Completed ℂ n}
    {L L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ¬ L.IsMorse) (h₁ : L.IsotopicB L₁) (hM₁ : L₁.IsMorse) (h₂ : L.IsotopicB L₂)
    (hM₂ : L₂.IsMorse) (hne : f L₁ ≠ f L₂) : extend f L = 0 := by
  unfold extend
  rw [if_neg hL, dif_neg]
  rintro ⟨x, hx⟩
  exact hne ((hx L₁ h₁ hM₁).trans (hx L₂ h₂ hM₂).symm)

/-- A function that takes the same value on any two isotopic Morse links extends to an isotopy
invariant of all links. -/
theorem extend_eq_of_isotopic
    {f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → Completed ℂ n}
    (hf : ∀ L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L₁.IsMorse → L₂.IsMorse → L₁.IsotopicB L₂ → f L₁ = f L₂)
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : extend f L = extend f L' := by
  obtain ⟨M, hiso, hM⟩ := L'.exists_isotopic_isMorse
  have key : ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsotopicB M → extend f K = f M := fun K hK =>
    extend_eq_of_forall fun K' hK' hM' => hf K' M hM' hM (hK'.symm.trans hK)
  rw [key L (h.trans hiso), key L' hiso]

end finalIntegral

/-- On a Morse link the final Kontsevich integral is the quotient formed on the link itself. -/
theorem finalIntegral_of_isMorse
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) : finalIntegral L = finalIntegral.ofMorse L :=
  finalIntegral.extend_of_isMorse _ hL

/-- On a Morse link the normalised Kontsevich integral is the quotient formed on the link
itself. -/
theorem normalizedIntegral_of_isMorse
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) : normalizedIntegral L = normalizedIntegral.ofMorse L :=
  finalIntegral.extend_of_isMorse _ hL

end Kontsevich
