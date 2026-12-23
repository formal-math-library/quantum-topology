import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The complement of a family of arcs over the plane is free

Let `arc i` be a finite family of arcs of the plane with end points in a finite set `P`
(`FurtherProofs.DInvariant.Knot.IsArcFamily`), lifted to the height `ε ≥ 0`, where `ε` vanishes
exactly on `P`, and let `D` be a closed set of space below the horizontal plane that is closed under
moving down and meets the horizontal plane in `P`. The complement of `D` and of the lifted arcs is
open and path connected, and its fundamental group is free on the arcs
(`FurtherProofs.DInvariant.Knot.IsArcFamily.nonempty_mulEquiv_freeGroup`). The mirror statement,
for the arcs at the height `-ε` and a set `D` above the horizontal plane, is
`FurtherProofs.DInvariant.Knot.IsArcFamily.nonempty_mulEquiv_freeGroup_neg`.

The proof covers the complement by the region above the arcs
(`FurtherProofs.DInvariant.Knot.upperRegion`), which deforms to a point by moving up, and by one
region around each arc (`FurtherProofs.DInvariant.Knot.lensRegion`), made of the points over a
thin neighbourhood of the open arc (`FurtherProofs.DInvariant.Knot.arcLens`) that are not on the
lifted arc; it deforms to a point of the arc at height `0`. The regions around two different arcs
are disjoint, and the region around an arc meets the region above the arcs in two path connected
pieces (`FurtherProofs.DInvariant.Knot.lensSide`), one on each side of the arc. The statement then
follows from `FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets`. -/

open Set Metric

section Deformation

variable {X : Type*} [TopologicalSpace X]

namespace FurtherProofs.DInvariant

/-- A continuous formula on the ambient space that keeps a subset `S` invariant for the times
in `[0, 1]` gives a homotopy between its restrictions to `S` at the times `0` and `1`. -/
theorem ContinuousMap.exists_homotopic_of_forall_mem {S : Set X} {F : X × ℝ → X}
    (hF : Continuous F) (hS : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, F (x, t) ∈ S) :
    ∃ g₀ g₁ : C(S, S), (∀ x : S, (g₀ x : X) = F (x, 0)) ∧ (∀ x : S, (g₁ x : X) = F (x, 1)) ∧
      g₀.Homotopic g₁ := by
  refine ⟨⟨fun x => ⟨F (x, 0), hS x x.2 0 ⟨le_rfl, zero_le_one⟩⟩, ?_⟩,
    ⟨fun x => ⟨F (x, 1), hS x x.2 1 ⟨zero_le_one, le_rfl⟩⟩, ?_⟩, fun _ => rfl, fun _ => rfl,
    ⟨?_⟩⟩
  · exact (hF.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  · exact (hF.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  · exact
      { toFun := fun p => ⟨F (p.2, p.1), hS p.2 p.2.2 p.1 p.1.2⟩
        continuous_toFun := (hF.comp ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))).subtype_mk _
        map_zero_left := fun x => rfl
        map_one_left := fun x => rfl }

/-- A subset whose identity map is homotopic to a constant map is simply connected. -/
theorem IsSimplyConnected.of_id_homotopic_const {S : Set X} {x₀ : S}
    (h : (ContinuousMap.id S).Homotopic (ContinuousMap.const S x₀)) : IsSimplyConnected S := by
  have : ContractibleSpace S := (contractible_iff_id_nullhomotopic S).2 ⟨x₀, h⟩
  exact SimplyConnectedSpace.ofContractible S

end FurtherProofs.DInvariant

end Deformation
