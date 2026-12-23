/-
Elementary discs are curvilinear triangles and quadrilaterals.
-/
import Canon.Lemmas.Checks.NormalSurface.DiscBoundary
import Canon.Lemmas.FurtherNotions.NormalSurface.ElementaryDiscs

/-!
# Elementary discs by their boundary

The elementary discs of a tetrahedron are given by homeomorphisms that preserve its faces.  The
types `0` to `3` are the properly embedded discs bounded by three normal arcs, the types `4` to `6`
those bounded by four; a normal arc joins inner points of different edges of a face.

## Main results

* `FurtherNotions.ElementaryDiscs.exists_isElementaryDisc_triangle_iff`: triangles.
* `FurtherNotions.ElementaryDiscs.exists_isElementaryDisc_quadrilateral_iff`: quadrilaterals.
-/

open NormalSurface Checks.NormalDisc

namespace FurtherNotions.ElementaryDiscs

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {δ : Set X}

/-- **Curvilinear triangles.** The elementary discs of the first four types are the properly
embedded discs whose boundary is three normal arcs. -/
theorem exists_isElementaryDisc_triangle_iff :
    (∃ k < 4, T.IsElementaryDisc s k δ) ↔
      ∃ D, IsProperDisc D ∧ HasNormalArcs 3 D ∧ tetrahedronMap T s '' D = δ := by
  have h : ∀ v : Fin 4, ∃ k < (4 : Fin 7),
      (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) = {v} := by decide
  have h' : ∀ k < (4 : Fin 7), ∃ v : Fin 4,
      (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) = {v} := by decide
  simp_rw [isElementaryDisc_iff, ← and_assoc, ← isTriangle_iff]
  constructor
  · rintro ⟨k, hk, D, hD, rfl⟩
    obtain ⟨v, hv⟩ := h' k hk
    exact ⟨D, ⟨v, hv ▸ hD⟩, rfl⟩
  · rintro ⟨D, ⟨v, hD⟩, rfl⟩
    obtain ⟨k, hk, hv⟩ := h v
    exact ⟨k, hk, D, hv.symm ▸ hD, rfl⟩

/-- **Curvilinear quadrilaterals.** The elementary discs of the last three types are the properly
embedded discs whose boundary is four normal arcs. -/
theorem exists_isElementaryDisc_quadrilateral_iff :
    (∃ k ≥ 4, T.IsElementaryDisc s k δ) ↔
      ∃ D, IsProperDisc D ∧ HasNormalArcs 4 D ∧ tetrahedronMap T s '' D = δ := by
  have h : ∀ v w : Fin 4, v ≠ w → ∃ k ≥ (4 : Fin 7),
      (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) = {v, w} ∨
        (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) = {v, w}ᶜ := by decide
  have h' : ∀ k ≥ (4 : Fin 7), ∃ v w : Fin 4, v ≠ w ∧
      (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) = {v, w} := by decide
  simp_rw [isElementaryDisc_iff, ← and_assoc, ← isSquare_iff]
  constructor
  · rintro ⟨k, hk, D, hD, rfl⟩
    obtain ⟨v, w, hvw, hv⟩ := h' k hk
    exact ⟨D, ⟨v, w, hvw, hv ▸ hD⟩, rfl⟩
  · rintro ⟨D, ⟨v, w, hvw, hD⟩, rfl⟩
    obtain ⟨k, hk, hv | hv⟩ := h v w hvw
    · exact ⟨k, hk, D, hv.symm ▸ hD, rfl⟩
    · exact ⟨k, hk, D, hv.symm ▸ hD.compl, rfl⟩

end FurtherNotions.ElementaryDiscs
