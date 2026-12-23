/-
Cellulations of closed manifolds as lattices.
-/
import Canon.Lemmas.Checks.CellulationManifold
import Canon.Lemmas.Manifold.ClosedTopBetti
import Canon.FurtherNotions.BoundaryStrings.Region

/-!
# Lattices in closed manifolds

A cellulation of a closed three-manifold whose two-cells run along no edge twice is a lattice with
smooth boundary in this manifold, and the boundary is empty.

## Main results

* `FurtherTheorems.WalkerWang.exists_latticeIn`
* `FurtherTheorems.WalkerWang.nonempty_latticeIn`
-/

open LatticeConjectures FurtherNotions.BoundaryStrings Set

namespace FurtherTheorems.WalkerWang

variable {D : Type*} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} (hL : L.IsCellulation)
  (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
    Γ.edge x.1 = Γ.edge y.1 → x = y)
include hL once

/-- **A cellulation of a closed manifold is a lattice in it** if no two-cell runs along an edge
twice. No piece faces the outside. -/
theorem exists_latticeIn : ∃ S : LatticeIn L L.cellulatedSpace, S.outside = ∅ := by
  obtain ⟨j, hj⟩ := Manifold.exists_isOpenEmbedding_halfSpace 2
  choose b hb hy using
    (Checks.CellulationManifold.isCellulation_iff_forall_exists_chart L hL.1).1 hL
  have hall : region L ∅ = univ := eq_univ_of_forall fun y => by
    obtain ⟨⟨f, t⟩, rfl⟩ := Quot.exists_rep y
    exact ⟨f, t, rfl, False.elim⟩
  exact ⟨{
    outside := ∅
    isManifold := ⟨{
      atlas := range fun y => (hb y).toOpenPartialHomeomorph.symm.trans hj.toOpenPartialHomeomorph
      chartAt := fun y => (hb y).toOpenPartialHomeomorph.symm.trans hj.toOpenPartialHomeomorph
      mem_chart_source := fun y => by simpa using hy y
      chart_mem_atlas := mem_range_self }⟩
    fills := ⟨(Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hall.symm)⟩
    hasPassage := hL.1
    once := once }, rfl⟩

/-- There is a lattice of this kind. -/
theorem nonempty_latticeIn : Nonempty (LatticeIn L L.cellulatedSpace) :=
  (exists_latticeIn hL once).nonempty

end FurtherTheorems.WalkerWang
