/-
Multi-diagrams with the basepoint moved to another region.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMultiDiagram

/-!
# The basepoint moved to another region

Discs, triangles and data of a multi-diagram with one basepoint do not change when the basepoint is
moved to a marked point of another region.  So the index of a class is known from its boundary and
its multiplicity in any region.

## Main definitions

* `FurtherProofs.NeckTriangles.moveBasepoint`: the multi-diagram with the basepoint moved.
* `FurtherProofs.NeckTriangles.moveData`: its data.
-/

open Set FloerAnalysis

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {n : ℕ} (D : MultiDiagram n) (hk : D.k = 1) {z : D.Surface} (hz : z ∉ circleUnion D)

/-- **The multi-diagram with its basepoint moved** to a point off the circles. -/
abbrev moveBasepoint : MultiDiagram n :=
  { D with
    w := fun _ => z
    w_injective := fun m m' _ => (Fin.subsingleton_iff_le_one.2 hk.le).elim m m'
    w_notMem := fun _ i h => hz (mem_iUnion.2 ⟨i, h⟩)
    component := fun i p hp => by
      have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk.le
      have hzi : z ∉ ⋃ m, range (D.curve i m) := fun h => hz (mem_iUnion.2 ⟨i, h⟩)
      obtain ⟨m, hm, -⟩ := D.component i p hp
      obtain ⟨m', hm', -⟩ := D.component i z hzi
      obtain rfl := Subsingleton.elim m m'
      exact ⟨m, connectedComponentIn_eq hm ▸ connectedComponentIn_eq hm' ▸
        mem_connectedComponentIn hzi, fun _ _ => Subsingleton.elim _ _⟩ }

variable {D}

/-- The data of a multi-diagram, with the basepoint moved to a marked point. -/
abbrev moveData (Δ : MultiAnalyticData D) (hzm : z ∈ Δ.marked) :
    MultiAnalyticData (moveBasepoint D hk hz) where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric
  meetsEveryRegion := Δ.meetsEveryRegion
  w_mem _ := hzm
  disjoint_closure := Δ.disjoint_closure

end FurtherProofs.NeckTriangles

end
