/-
Linking numbers are invariants of isotopy of Kirby diagrams up to sign.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Linking numbers and isotopy of Kirby diagrams

* `HandleCalculus.KirbyDiagram.IsIsotopic.exists_natAbs_sphereLinkingNumber_eq`: matched
  components of isotopic diagrams have the same linking numbers up to sign.
* `HandleCalculus.KirbyDiagram.not_isIsotopic_of_sphereLinkingNumber`: a diagram with two linked
  components is not isotopic to one without.
-/

open scoped Manifold
open Metric

namespace HandleCalculus.KirbyDiagram

variable {D D' : KirbyDiagram}

/-- Matched components of isotopic diagrams have the same linking numbers up to sign. -/
theorem IsIsotopic.exists_natAbs_sphereLinkingNumber_eq (h : D.IsIsotopic D') :
    ∃ e : Fin D'.numComponents ≃ Fin D.numComponents, ∀ i j,
      (D'.link.toLink.sphereLinkingNumber i j).natAbs =
        (D.link.toLink.sphereLinkingNumber (e i) (e j)).natAbs := by
  obtain ⟨e, ε, hiso, -⟩ := h
  refine ⟨e, fun i j => ?_⟩
  rw [← hiso.sphereLinkingNumber_eq i j, Knot.Link.sphereLinkingNumber_reorient,
    Knot.Link.sphereLinkingNumber_sublink]
  cases ε i <;> cases ε j <;> simp

/-- A diagram with two linked components is not isotopic to a diagram without such components. -/
theorem not_isIsotopic_of_sphereLinkingNumber {i j : Fin D.numComponents}
    (h : D.link.toLink.sphereLinkingNumber i j ≠ 0)
    (h' : ∀ a b, D'.link.toLink.sphereLinkingNumber a b = 0) : ¬ D.IsIsotopic D' := fun hD => by
  obtain ⟨e, he⟩ := hD.exists_natAbs_sphereLinkingNumber_eq
  have h2 := he (e.symm i) (e.symm j)
  simp only [h', Equiv.apply_symm_apply, Int.natAbs_zero] at h2
  exact h (Int.natAbs_eq_zero.1 h2.symm)

end HandleCalculus.KirbyDiagram
