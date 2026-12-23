import Canon.Lemmas.FloerAnalysis.INV.FamilyDiagrams
import Canon.Lemmas.FloerAnalysis.INV.RoundCircles
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams

/-!
# Families of circles and pointed Heegaard diagrams

The proofs move two families of circles on the surface of a fixed pointed Heegaard diagram `D` and
ask whether they are the circles of an admissible diagram. Here these questions are compared with
the official notions.

## Main results

* `Published2.Links.CircleFamily.isGoodPair_iff`: a good pair is the same as the two families of an
  admissible diagram on the surface of `D` with its basepoints.
* `Published2.Links.CircleFamily.isAdmissiblePair_iff`: the two families of a diagram are an
  admissible pair exactly when the diagram is admissible.
* `Published2.Links.CircleFamily.isSmoothCircleIsotopy_one_iff`: the isotopies of single circles.
-/

open Set
open scoped Manifold ContDiff
open FloerAnalysis

namespace Published2.Links.CircleFamily

/-- The pointed Heegaard diagram `E` has the surface and the basepoints of `D`, the lower circles
`a` and the upper circles `b`. -/
def IsDiagramOn (D : PointedDiagram) (a b : Fin D.d → Circle → D.Surface) (E : PointedDiagram) :
    Prop :=
  ∃ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, E =
    { D with
      lower := a
      upper := b
      lower_isSmoothEmbedding := h₁
      upper_isSmoothEmbedding := h₂
      lower_disjoint := h₃
      upper_disjoint := h₄
      transverse := h₅
      w_notMem := h₆
      lower_component := h₇
      upper_component := h₈ }

variable {D : PointedDiagram} {a b : Fin D.d → Circle → D.Surface}

/-- Two families of circles on the surface of `D` are a good pair exactly when they are the lower
and the upper circles of an admissible pointed Heegaard diagram on this surface with the basepoints
of `D`. -/
theorem isGoodPair_iff : INV.IsGoodPair D a b ↔ ∃ E, IsDiagramOn D a b E ∧ E.IsAdmissible := by
  refine ⟨fun h => ⟨h.diagram, ⟨_, _, _, _, _, _, _, _, rfl⟩, h.isAdmissible⟩, ?_⟩
  rintro ⟨_, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, rfl⟩, h⟩
  exact ⟨⟨h₁, h₃, fun m hm => h₆ m (Or.inl hm), h₇⟩, ⟨h₂, h₄, fun m hm => h₆ m (Or.inr hm), h₈⟩,
    h₅, h⟩

/-- The lower and the upper circles of a pointed Heegaard diagram on the surface of `D`, with the
basepoints of `D`, are an admissible pair exactly when that diagram is admissible. -/
theorem isAdmissiblePair_iff {E : PointedDiagram} (h : IsDiagramOn D a b E) :
    MOV.IsAdmissiblePair D a b ↔ E.IsAdmissible := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  exact Iff.rfl

/-- A smooth isotopy of a family of one circle that avoids a set is the same as a move of this
circle inside the complement of the set. -/
theorem isSmoothCircleIsotopy_one_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {avoid : Set S} {γ γ' : Fin 1 → Circle → S} :
    IsSmoothCircleIsotopy avoid γ γ' ↔ INV.IsCircleMove avoidᶜ (γ 0) (γ' 0) := by
  rw [INV.IsCircleMove, compl_compl, show (fun _ => γ 0) = γ from funext fun i => by
    rw [Subsingleton.elim i 0], show (fun _ => γ' 0) = γ' from funext fun i => by
    rw [Subsingleton.elim i 0]]

end Published2.Links.CircleFamily
