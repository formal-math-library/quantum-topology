/-
Capping and cocapping operators of the chords of a link are caps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappingExists

/-!
# Capping operators are caps

An operator with the end of a cap is a cap: its problem lies over the cap, so it has an index,
which is the number of its equations.  Every chord has a capping and a cocapping operator that are
caps, and all others have their ends.

## Main results

* `KnotContact.IsCapping.isCap`
* `KnotContact.IsCocapping.isCap`
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {C C₀ : EndOperator}

/-- An operator with the end of a cap is a cap. -/
theorem EndOperator.IsCap.of_isStaticBeyond {r : Vec} {U : ℂ → Phase}
    {right left : (Fin 3 → ℝ) →L[ℝ] Vec} {R R₀ : ℝ} (h : C₀.IsCap r)
    (h₀ : C₀.IsStaticBeyond J U right left R₀) (hR : C.IsStaticBeyond J U right left R)
    (hC : C.IsFramed r) : C.IsCap r where
  isFramed := hC
  exists_isStatic := ⟨R, hR.isStatic⟩
  hasIndex := by
    have hE : C.toProblem.IsOver C₀ := ⟨hC.1, hC.2.1, hC.2.2.1, _, hR.eq_of_le h₀⟩
    obtain ⟨k, hk, -⟩ := h.exists_hasIndex hE fun j => j.elim0
    exact hk.eq_of_isFramedBy (Q := C.forms) hC.2.2.2 ▸ hk

/-- **Capping operators are caps.** -/
theorem IsCapping.isCap (h : HasMorseLinkChords K p) {c : LinkChord K p}
    (hC : IsCapping J c C) : C.IsCap (c.radial J) := by
  obtain ⟨-, ⟨hJ, R, hR⟩, hf⟩ := hC
  obtain ⟨C₀, ⟨-, ⟨-, R₀, h₀⟩, -⟩, h'⟩ := c.exists_isCapping_isCap hJ h
  exact h'.of_isStaticBeyond h₀ hR hf

/-- **Cocapping operators are caps.** -/
theorem IsCocapping.isCap (h : HasMorseLinkChords K p) {c : LinkChord K p}
    (hC : IsCocapping J c C) : C.IsCap (c.radial J) := by
  obtain ⟨-, -, ⟨hJ, R, hR⟩, hf, -⟩ := hC
  obtain ⟨C₀, ⟨-, -, ⟨-, R₀, h₀⟩, -, -⟩, h'⟩ := c.exists_isCocapping_isCap hJ h
  exact h'.of_isStaticBeyond h₀ hR hf

end KnotContact

end
