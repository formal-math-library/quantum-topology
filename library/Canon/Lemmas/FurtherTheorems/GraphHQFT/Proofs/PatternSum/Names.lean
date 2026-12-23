/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change

/-!
# Other names of the triangles of a region

The triangles of a region cover the same set under other names, and the region stays regular.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsRegular.rename`: the region with other names is regular.
-/

open Set
open FieldTheoryResults.DeltaSurface (IsClosedPattern)

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {I : Type} (e : I ≃ P.Index)

/-- Triangles with other names cover the same set. -/
theorem rim_rename : (P.withTriangles fun i => P.face (e i)).rim = P.rim :=
  e.surjective.iUnion_comp fun i => range (P.face i)

/-- **A region is regular under other names of its triangles.** -/
theorem IsRegular.rename (hP : P.IsRegular) : (P.withTriangles fun i => P.face (e i)).IsRegular where
  nonempty_model := hP.nonempty_model.map fun D => ⟨D.cob, D.isEmpty_out, D.place,
    D.injective_place, D.range_place, D.image_boundary.trans (rim_rename e).symm,
    D.isLocalCycleAt_iff⟩
  isClosedPattern := by
    obtain ⟨n, f, positive, mate, h⟩ := hP.isClosedPattern
    refine ⟨n, f.trans e.symm, positive, mate, ?_⟩
    have h' := h.comp_homeomorph (Homeomorph.setCongr (rim_rename e).symm)
    refine (congrArg (IsClosedPattern · positive mate) (funext fun i => ContinuousMap.ext fun q =>
      Subtype.ext ?_)).mpr h'
    exact congrArg (fun j => P.face j q) (e.apply_symm_apply (f i))
  inner_subset := (rim_rename e).symm ▸ hP.inner_subset
  isOpen_inner := (rim_rename e).symm ▸ hP.isOpen_inner
  graph_inter_subset := (rim_rename e).symm ▸ hP.graph_inter_subset
  vertex_notMem i := hP.vertex_notMem (e i)

end FurtherTheorems.GraphHQFT.Region

end
