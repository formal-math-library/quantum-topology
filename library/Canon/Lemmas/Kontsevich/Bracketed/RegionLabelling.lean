import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram

/-!
# Labels of the regions of a q-tangle diagram

The gaps of a cut with `n` points are numbered from `0`, on the left of all points, to `n`.  A
labelling of the gaps by elements of a group is one of the regions of the picture when a gap keeps
its label from cut to cut, and it is one of Dehn's kind when at a crossing the strand in front keeps
its meridian, the label on its left times the inverse of the label on its right.

## Main definitions

* `FiniteTypeFoundations.IsRegionStep`: the labels above and below a level.
* `FiniteTypeFoundations.QTangleDecomposition.IsRegionLabelling`: the labels of a diagram.
-/

namespace FiniteTypeFoundations

open Kontsevich

variable {G H : Type*} [Group G] [Group H] {X : Type} {D : QTangleDecomposition X}

/-- The labels `g` of the gaps above a level and `g'` of those below it: the regions keep their
labels, and at a crossing the strand in front keeps its meridian. -/
def IsRegionStep : Level.Shape → (ℕ → G) → (ℕ → G) → Prop
  | .crossing pos _ i, g, g' => (∀ k, k ≠ i + 1 → g' k = g k) ∧
      if pos then g' i * (g' (i + 1))⁻¹ = g (i + 1) * (g (i + 2))⁻¹
      else g' (i + 1) * (g' (i + 2))⁻¹ = g i * (g (i + 1))⁻¹
  | .cap _ i, g, g' => (∀ k ≤ i, g' k = g k) ∧ ∀ k, g' (i + 2 + k) = g (i + k)
  | .cup _ i, g, g' => (∀ k ≤ i, g' k = g k) ∧ ∀ k, g' (i + k) = g (i + 2 + k)
  | .move .., g, g' => ∀ k, g' k = g k

/-- Labels `g j i` of the gap `i` of the cut `j` of a q-tangle diagram, trivial on the left of the
picture, the same for all gaps in a region, and such that at a crossing the strand in front keeps
its meridian. -/
structure QTangleDecomposition.IsRegionLabelling (D : QTangleDecomposition X) (g : ℕ → ℕ → G) :
    Prop where
  /-- The region on the left of the picture has the trivial label. -/
  zero : ∀ j ≤ D.levels.length, g j 0 = 1
  /-- The labels above and below every level. -/
  step : ∀ j : Fin D.levels.length, IsRegionStep D.levels[j].shape (g j) (g (j + 1))

theorem IsRegionStep.map {l : Level.Shape} {g g' : ℕ → G} (h : IsRegionStep l g g') (φ : G →* H) :
    IsRegionStep l (fun k => φ (g k)) fun k => φ (g' k) := by
  cases l with
  | crossing pos t i =>
    refine ⟨fun k hk => congrArg φ (h.1 k hk), ?_⟩
    have h2 := h.2
    split_ifs at h2 ⊢ <;> simpa only [map_mul, map_inv] using congrArg φ h2
  | cap t i => exact ⟨fun k hk => congrArg φ (h.1 k hk), fun k => congrArg φ (h.2 k)⟩
  | cup t i => exact ⟨fun k hk => congrArg φ (h.1 k hk), fun k => congrArg φ (h.2 k)⟩
  | move => exact fun k => congrArg φ (h k)

/-- A homomorphism carries labels of the regions to labels of the regions. -/
theorem QTangleDecomposition.IsRegionLabelling.map {g : ℕ → ℕ → G} (h : D.IsRegionLabelling g)
    (φ : G →* H) : D.IsRegionLabelling fun j i => φ (g j i) :=
  ⟨fun j hj => (congrArg φ (h.zero j hj)).trans φ.map_one, fun j => (h.step j).map φ⟩

end FiniteTypeFoundations
