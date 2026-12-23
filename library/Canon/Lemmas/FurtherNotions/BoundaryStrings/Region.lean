/-
The region that a lattice fills.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.SolidTorusCount

/-!
# The region that a lattice fills

## Main results

* `FurtherNotions.BoundaryStrings.flagCell_change`: flags that differ in another entry have the same
  three-cell.
* `FurtherNotions.BoundaryStrings.toCellulatedSpace_mem_region_iff`: which points of a tetrahedron are
  in the region.
* `FurtherNotions.BoundaryStrings.exists_latticeIn_region`: a lattice in a manifold is one in the region
  that it fills.
-/

open LatticeConjectures

namespace FurtherNotions.BoundaryStrings

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- The piece of a flag does not change with its vertex, its edge or its two-cell. -/
theorem flagCell_change {i : Fin 4} (hi : i ≠ 3) (f : L.Flag) :
    flagCell L (L.change i f) = flagCell L f := by
  have h : ∀ f : L.Flag, flagCell L f = Quot.mk _ (L.sidedGap (f.1.1, f.2)) := by
    rintro ⟨f, _ | _⟩ <;> rfl
  rw [h, h, FurtherTheorems.WalkerWang.piece_change L hi]

/-- A point of a tetrahedron is in the region if its three-cell is, or if the point is on the facet
of the two-cell. -/
theorem toCellulatedSpace_mem_region_iff (outside : Set (Quot L.AreAdjacent)) (f : L.Flag)
    (t : stdSimplex ℝ (Fin 4)) : L.toCellulatedSpace f t ∈ region L outside ↔
      (flagCell L f ∈ outside → t.1 3 = 0) :=
  FurtherTheorems.WalkerWang.mk_mem_keptPart_iff (c := L.change) (O := {f | flagCell L f ∈ outside})
    (fun _ hi f => iff_of_eq (congrArg (· ∈ outside) (flagCell_change L hi f))) f t

/-- A lattice in a manifold is one in the region that it fills. -/
theorem exists_latticeIn_region {L : PlaquetteCurves Γ P} {X : Type*} [TopologicalSpace X]
    (S : LatticeIn L X) : ∃ S' : LatticeIn L (region L S.outside), S'.outside = S.outside := by
  obtain ⟨e⟩ := S.fills
  obtain ⟨h⟩ := S.isManifold
  exact ⟨{
    outside := S.outside
    isManifold := ⟨{
      atlas := Set.range fun x =>
        e.symm.toOpenPartialHomeomorph.trans (chartAt (EuclideanHalfSpace 3) x)
      chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm y))
      mem_chart_source := fun y => by simp
      chart_mem_atlas := fun y => ⟨_, rfl⟩ }⟩
    fills := ⟨Homeomorph.refl _⟩
    hasPassage := S.hasPassage
    once := S.once }, rfl⟩

end FurtherNotions.BoundaryStrings
