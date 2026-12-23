/-
Relative 2-handlebodies built from isotopic framed tangles are 2-equivalent.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Realises
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.SameBox
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardBoxes
import Canon.Lemmas.Tangle.FramedEndSets

/-!
# Standard forms of isotopic framed tangles

The relative 2-handlebodies built from the framed tangles that one undotted tangle draws are
2-equivalent.  So a normal form of Kirby tangles is realised in one way up to 2-equivalence.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.twoEquivalent`
* `FurtherNotions.KirbyHandles.NormalForm.Realises.twoEquivalent`
-/

open FurtherNotions.KirbyHandles

noncomputable section

namespace FurtherNotions

open RelativeHandlebody

variable {s t m a c a' c' : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a c} {S' : FramedTangleB a' c'}
  {W W' : Handlebody s t}

/-- **The framed tangles which one undotted tangle draws build 2-equivalent relative
2-handlebodies.** -/
theorem RelativeHandlebody.Handlebody.IsBuiltFrom.twoEquivalent {A B : Undotted} {T : A ⟶ B}
    (hW : W.IsBuiltFrom m k S) (hW' : W'.IsBuiltFrom m k S') (hT : Undotted.Draws T S)
    (hT' : Undotted.Draws T S') : W.TwoEquivalent W' := by
  obtain ⟨rfl, rfl⟩ := hT.components hT'
  obtain ⟨S₁, W₁, i₁, w₁, g₁, e₁, b₁⟩ := hW.exists_larger (le_max_left S.width S'.width)
    (le_max_left S.height S'.height)
  obtain ⟨S₂, W₂, i₂, w₂, g₂, e₂, b₂⟩ := hW'.exists_larger (le_max_right S.width S'.width)
    (le_max_right S.height S'.height)
  obtain ⟨σ, τ, h⟩ := (hT.of_freeEndIsotopic i₁).exists_reverse (hT'.of_freeEndIsotopic i₂)
  obtain ⟨W₃, e₃, b₃⟩ := b₁.exists_reverse σ τ
  have hg : (S₁.reverse σ τ).height = S₂.height := g₁.trans g₂.symm
  have hS := h.fixedEndIsotopic_of_endPoints_eq (w₁.trans w₂.symm) hg
    ((b₃.isPlaced.range_endPoint (by rw [hg])).symm.trans (b₂.isPlaced.range_endPoint rfl))
  exact .trans _ _ _ e₁ (.trans _ _ _ e₃ (.trans _ _ _ (b₃.twoEquivalent_of_fixedEndIsotopic b₂ hS)
    (.symm _ _ e₂)))

/-- **A normal form is realised in one way up to 2-equivalence.** -/
theorem KirbyHandles.NormalForm.Realises.twoEquivalent {x : NormalForm (2 * s) (2 * t)}
    (h : x.Realises W) (h' : x.Realises W') : W.TwoEquivalent W' := by
  obtain ⟨_, _, _, hS, hW⟩ := h
  obtain ⟨_, _, _, hS', hW'⟩ := h'
  exact hW.twoEquivalent hW' hS hS'

end FurtherNotions

end
