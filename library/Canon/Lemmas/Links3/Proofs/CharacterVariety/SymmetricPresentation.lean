import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Hom

/-!
# The surface group with opposite sides glued

The group `GarsideBaxter.HigherTeichmuller.CellGroup r` has `2 r + 4` generators and the relation
`x₁ ⋯ x_(2r+4) x₁⁻¹ ⋯ x_(2r+4)⁻¹ = 1`, which glues the opposite sides of a polygon. It is the
surface group of genus `r + 2` with its standard presentation, so these groups are exactly the
surface groups in the sense of `IsSurfaceGroup`.
-/

open GarsideBaxter.HigherTeichmuller

namespace Published3.Links.SymmetricPresentation

/-- **The presentation that glues opposite sides gives the surface group of genus `r + 2`.** -/
theorem nonempty_cellGroup_mulEquiv (r : ℕ) : Nonempty (CellGroup r ≃* SurfaceGroup (r + 2)) :=
  nonempty_presentedGroup_symmetricWord_mulEquiv (r + 2)

/-- **The surface groups are the groups with such a presentation.** -/
theorem isSurfaceGroup_iff_cellGroup (π : Type*) [Group π] :
    IsSurfaceGroup π ↔ ∃ r, Nonempty (π ≃* CellGroup r) := by
  constructor
  · rintro ⟨g, hg, ⟨e⟩⟩
    obtain ⟨r, rfl⟩ : ∃ r, g = r + 2 := ⟨g - 2, by omega⟩
    exact ⟨r, (nonempty_cellGroup_mulEquiv r).map fun f => e.trans f.symm⟩
  · rintro ⟨r, ⟨e⟩⟩
    exact ⟨r + 2, Nat.le_add_left 2 r, (nonempty_cellGroup_mulEquiv r).map e.trans⟩

end Published3.Links.SymmetricPresentation
