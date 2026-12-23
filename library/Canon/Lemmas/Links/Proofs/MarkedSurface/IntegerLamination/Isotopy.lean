import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.HomotopicArcs
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Loop

/-!
# Continuous and smooth isotopy of simple curves

Two irreducible diagrams with one curve are isotopic through smooth diagrams as soon as an isotopy
of the surface by homeomorphisms which fix the marked points carries one to the other.

## Main statements

* `Published.Links.IntegerLamination.isIsotopic_of_ambientIsotopic`
-/

open Set
open scoped Manifold

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface

variable {M : Canon.MarkedSurface} {D D' : CurveDiagram M}

/-- **Irreducible simple curves which an isotopy of the surface carries to each other are isotopic
through smooth diagrams.** -/
theorem isIsotopic_of_ambientIsotopic (h1 : D.numCurves = 1) (h1' : D'.numCurves = 1)
    (hD : D.IsIrreducible) (hD' : D'.IsIrreducible)
    (h : _root_.MarkedSurface.AmbientIsotopic (M.marked : Set M.carrier) D.image D'.image) :
    D.IsIsotopic D' := by
  have hone : ∀ j, j = (⟨0, by omega⟩ : Fin D.numCurves) := fun j ↦ Fin.ext (by simp; omega)
  have hone' : ∀ j, j = (⟨0, by omega⟩ : Fin D'.numCurves) := fun j ↦ Fin.ext (by simp; omega)
  generalize (⟨0, by omega⟩ : Fin D.numCurves) = i at hone
  generalize (⟨0, by omega⟩ : Fin D'.numCurves) = i' at hone'
  -- arcs go to arcs
  have harc : D.isArc i = D'.isArc i' := by
    have hmem : ∀ {E : CurveDiagram M} {j : Fin E.numCurves}, (∀ k, k = j) →
        (E.isArc j = true ↔ ∃ x ∈ E.image, x ∈ M.marked) := fun {E j} hj ↦ by
      refine ⟨fun h ↦ ⟨_, E.apply_mem_image j (by rw [h]; exact endParam_mem_paramDomain false),
        E.isTransverse.end_mem_marked h false⟩, fun ⟨x, hx, hxM⟩ ↦ ?_⟩
      obtain ⟨k, t, ht, rfl⟩ := CurveDiagram.mem_image.1 hx
      exact hj k ▸ ((E.isTransverse.mem_marked_iff ht).1 hxM).1
    obtain ⟨g, -, -, hgM, himg⟩ := h
    refine Bool.eq_iff_iff.2 ((hmem hone).trans (Iff.trans ?_ (hmem hone').symm))
    rw [← himg]
    constructor
    · rintro ⟨x, hx, hM⟩
      exact ⟨_, mem_image_of_mem _ hx, (hgM 1 x hM).symm ▸ hM⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hM⟩
      exact ⟨x, hx, (g 1).injective (hgM 1 _ hM) ▸ hM⟩
  rcases hi : D.isArc i with _ | _
  · exact isIsotopic_of_loop hD hD' hone hone' hi (harc ▸ hi) h
  · exact isIsotopic_of_isSingleArc ⟨hone, hi, hD⟩ ⟨hone', harc ▸ hi, hD'⟩ h

end Published.Links.IntegerLamination
