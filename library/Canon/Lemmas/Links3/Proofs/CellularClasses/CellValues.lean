import Canon.Lemmas.Burnside.RealizationEdgeConnecting
import Canon.Lemmas.Burnside.RealizationSkeleton
import Canon.Lemmas.Khovanov.CubeCommutes

/-!
# The nonzero class of a cell

A class modulo two of two consecutive stages of the realisation of a spatial refinement has only
one nonzero restriction to a given cell.
-/

open AlgebraicTopology CategoryTheory

namespace Published3.Links.CellularClasses

open Burnside Burnside.SpatialRefinement

variable {n k m : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  (R : Burnside.SpatialRefinement F k)

/-- The restriction of the classes of two consecutive stages to a cell. -/
noncomputable abbrev cellRestriction {v : Cube n} (hv : v.weight = m) (x : (F.obj ⟨v⟩).carrier) :
    relativeCohomology (ZMod 2) (R.skeleton (m + 1)) (ZMod 2)
        (Subtype.val ⁻¹' R.skeleton m) (k + m) →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) ↥(R.skeleton m ∪ R.cell v x) (ZMod 2)
        (Subtype.val ⁻¹' R.skeleton m) (k + m) :=
  relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
    ⟨Set.inclusion (R.skeleton_union_cell_subset hv x), continuous_inclusion _⟩ fun _ h => h

/-- Two nonzero restrictions to a cell are equal. -/
theorem cellRestriction_eq_of_ne_zero {v : Cube n} (hv : v.weight = m) (x : (F.obj ⟨v⟩).carrier)
    {w w₀ : relativeCohomology (ZMod 2) (R.skeleton (m + 1)) (ZMod 2)
      (Subtype.val ⁻¹' R.skeleton m) (k + m)}
    (h : cellRestriction R hv x w ≠ 0) (h₀ : cellRestriction R hv x w₀ ≠ 0) :
    cellRestriction R hv x w = cellRestriction R hv x w₀ := by
  obtain ⟨τ, hτ, -⟩ := R.exists_vertexEquiv_sphere (ZMod 2) (ZMod 2)
    KhovanovB.CubeCommutes.edgeSign
    (fun s c => by
      unfold KhovanovB.CubeCommutes.edgeSign
      rw [← mul_pow]; simp)
    fun s c c' hcc hc hc' => KhovanovB.CubeCommutes.edgeSign_antisymm s hcc hc hc'
  have hT := Cube.isCofibreTriple_below n m
  let L := CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram (Cube.isConvex_singleton v)
    hT.isConvex_right (Cube.isRestrictable_singleton_of_antichain (Cube.isAntichain_level n m)
      (Cube.mem_level.2 hv)) (k + m)
  have key : ∀ w w', relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
      (CubePlus.restrictHocolimMap R.diagram hT.isConvex hT.isConvex_right hT.isRestrictable_right)
        (R.mapsTo_levelMap m) w' = relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
          (R.skeletonMap (m + 1)) (R.mapsTo_skeletonMap m) w →
      (cellRestriction R hv x w = 0 ↔ τ m v hv (L w') x = 0) := fun w w' hw =>
    (R.vanish_on_cell_iff m w w' hw.symm v hv x).trans (hτ m v hv x _
      (fun a => by simp [SpatialRefinement.cellInclusion, SpatialRefinement.cellFamily_self])
      _).symm
  obtain ⟨w', hw'⟩ := (R.bijective_map_levelMap m (k + m)).2
    (relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (R.skeletonMap (m + 1))
      (R.mapsTo_skeletonMap m) w)
  obtain ⟨w₀', hw₀'⟩ := (R.bijective_map_levelMap m (k + m)).2
    (relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (R.skeletonMap (m + 1))
      (R.mapsTo_skeletonMap m) w₀)
  rw [← sub_eq_zero, ← map_sub, key (w - w₀) (w' - w₀') (by rw [map_sub, map_sub, hw', hw₀']),
    map_sub, map_sub, Pi.sub_apply, sub_eq_zero]
  exact zmod_two_eq_of_zero_iff (iff_of_false (mt (key w w' hw').2 h) (mt (key w₀ w₀' hw₀').2 h₀))

end Published3.Links.CellularClasses
