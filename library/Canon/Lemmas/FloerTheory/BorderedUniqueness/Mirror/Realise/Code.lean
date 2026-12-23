/-
Codes that a closed surface with a planar base region realises.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic

/-!
# Realisable codes

A loop code whose curves are one cycle each, whose two families have connected complements as
seen by the code, and whose count of faces is that of a closed surface of genus `g + 1` in which
the faces at the base point are the boundary circles of one planar region, is the code of a
bordered diagram.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsRealisableCode`: these codes.

## Main results

* `FloerTheory.BorderedUniqueness.IsRealisableCode.face_induction`: every corner is joined to the
  base point through sides of the β-circles.
-/

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.CodeGluing HeegaardFloer

variable {m g : ℕ}

/-- The code is a loop code of connected curves with connected complements and of genus
`g + 1`, the region of the base point being planar. -/
structure IsRealisableCode (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (P : Finset (Fin m × ZMod 4)) : Prop extends IsLoopCode p₀ edge low P where
  /-- An arc of a β-curve has both ends on one circle. -/
  up_edge : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1
  /-- Going straight along an α-curve reaches each of its crossings. -/
  alpha_circle : ∀ d e, IsAlphaEnd p₀ d → IsAlphaEnd p₀ e →
    alphaLabel p₀ low e = alphaLabel p₀ low d →
      ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = e.1
  /-- Going straight along a β-circle reaches each of its crossings. -/
  beta_circle : ∀ d e, ¬IsAlphaEnd p₀ d → ¬IsAlphaEnd p₀ e → up e.1 = up d.1 →
      ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = e.1
  /-- Every α-circle has a crossing. -/
  exists_low : ∀ i, ∃ p, p ≠ p₀ ∧ low p = Sum.inl i
  /-- Every β-circle has a crossing. -/
  exists_up : ∀ j, ∃ p, p ≠ p₀ ∧ up p = j
  /-- The complement of the α-curves is connected. -/
  alpha_complement : ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P, R d) →
    (∀ d, R (faceNext edge d) ↔ R d) → (∀ d, ¬IsAlphaEnd p₀ d → (R (edge d) ↔ R d)) → ∀ d, R d
  /-- The complement of the β-circles is connected. -/
  beta_complement : ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P, R d) →
    (∀ d, R (faceNext edge d) ↔ R d) → (∀ d, IsAlphaEnd p₀ d → (R (edge d) ↔ R d)) → ∀ d, R d
  /-- The Euler characteristic of genus `g + 1` with a planar base region. -/
  genus_eq : (faces edge P).card + 2 * g + 2 = m + (P.image (faceOf edge)).card

/-- A property of corners that holds at the base point and passes along faces and across all
arcs holds everywhere. -/
theorem IsRealisableCode.face_induction {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    (h : IsRealisableCode p₀ edge low up P) (R : Fin m × ZMod 4 → Prop) (hP : ∀ d ∈ P, R d)
    (hface : ∀ d, R (faceNext edge d) ↔ R d) (hedge : ∀ d, R (edge d) ↔ R d) : ∀ d, R d :=
  h.alpha_complement R hP hface fun d _ => hedge d

end FloerTheory.BorderedUniqueness
