/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Manifold.InwardPush

/-!
# The fundamental group of the interior of a compact manifold with corners

A Hausdorff manifold with boundary or corners whose boundary is compact is pushed into its
interior by maps `φ u`, `φ 0` the identity, which keep the interior
(`Manifold.exists_inward_push`).  Hence the inclusion of the interior is a homotopy equivalence,
and the fundamental group of a compact manifold at any base point is the fundamental group of the
interior at the pushed base point.

## Main results

* `Manifold.exists_homotopyEquiv_interior_of_isCompact_boundary`: the interior of a Hausdorff
  manifold with compact boundary is homotopy equivalent to the manifold, through its inclusion.
* `Manifold.exists_homotopyEquiv_interior`: the interior of a compact Hausdorff manifold is
  homotopy equivalent to the manifold, through its inclusion.
* `Manifold.exists_interior_fundamentalGroup_mulEquiv`: the fundamental group of the manifold at
  `x` is isomorphic to the fundamental group of the interior at some point.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F] [T2Space F]

/-- **The interior is homotopy equivalent to the manifold.**  For a Hausdorff manifold `F` with
compact boundary over any model with corners there are a homotopy equivalence `e` from the
interior to `F` whose map is the inclusion, and for every point `x` a path in `F` from the image
under `e` of a point `y` of the interior to `x`. -/
theorem exists_homotopyEquiv_interior_of_isCompact_boundary (hb : IsCompact (J.boundary F)) :
    ∃ e : ContinuousMap.HomotopyEquiv (J.interior F) F, (∀ z, e z = z.1) ∧
      ∀ x : F, ∃ y : J.interior F, Nonempty (Path (e y) x) := by
  obtain ⟨φ, hφ, hφ0, hφu, hφC⟩ := exists_inward_push (I := J) hb
  have hφint : ∀ z, J.IsInteriorPoint (φ 1 z) := fun z =>
    (J.isInteriorPoint_or_isBoundaryPoint z).elim ((hφu 1).2.2 z) (hφC 1 one_pos z)
  have hc : Continuous fun p : ℝ × F => φ p.1 p.2 := hφ.continuous
  have hmem : ∀ (u : ℝ) (z : J.interior F), φ u z.1 ∈ J.interior F := fun u z =>
    (hφu u).2.2 z.1 z.2
  -- the inclusion and the push
  let ι : C(J.interior F, F) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(F, J.interior F) :=
    ⟨fun z => ⟨φ 1 z, hφint z⟩,
      (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  -- the two homotopies
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id F) (ι.comp f) :=
    { toFun := fun p => φ (p.1 : ℝ) p.2
      continuous_toFun := hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)
      map_zero_left := fun z => by
        show φ ((0 : unitInterval) : ℝ) z = z
        rw [Set.Icc.coe_zero, hφ0]
      map_one_left := fun z => by
        show φ ((1 : unitInterval) : ℝ) z = φ 1 z
        rw [Set.Icc.coe_one] }
  let H₂ : ContinuousMap.Homotopy (ContinuousMap.id (J.interior F)) (f.comp ι) :=
    { toFun := fun p => ⟨φ (p.1 : ℝ) p.2.1, hmem p.1 p.2⟩
      continuous_toFun := (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z => by
        refine Subtype.ext ?_
        show φ ((0 : unitInterval) : ℝ) z.1 = z.1
        rw [Set.Icc.coe_zero, hφ0]
      map_one_left := fun z => by
        refine Subtype.ext ?_
        show φ ((1 : unitInterval) : ℝ) z.1 = φ 1 z.1
        rw [Set.Icc.coe_one] }
  refine ⟨⟨ι, f, ⟨H₂.symm⟩, ⟨H₁.symm⟩⟩, fun z => rfl, fun x => ⟨f x, ⟨?_⟩⟩⟩
  -- the path of the base point
  exact
    { toFun := fun t => φ (1 - (t : ℝ)) x
      continuous_toFun := hc.comp (((continuous_const.sub continuous_subtype_val)).prodMk
        continuous_const)
      source' := by
        show φ (1 - ((0 : unitInterval) : ℝ)) x = φ 1 x
        rw [Set.Icc.coe_zero, sub_zero]
      target' := by
        show φ (1 - ((1 : unitInterval) : ℝ)) x = x
        rw [Set.Icc.coe_one, sub_self, hφ0] }

variable [CompactSpace F]

/-- **The interior of a compact manifold is homotopy equivalent to it.**  For a compact
Hausdorff manifold `F` over any model with corners there are a homotopy equivalence `e` from
the interior to `F` whose map is the inclusion, and for every point `x` a path in `F` from the
image under `e` of a point `y` of the interior to `x`. -/
theorem exists_homotopyEquiv_interior :
    ∃ e : ContinuousMap.HomotopyEquiv (J.interior F) F, (∀ z, e z = z.1) ∧
      ∀ x : F, ∃ y : J.interior F, Nonempty (Path (e y) x) :=
  exists_homotopyEquiv_interior_of_isCompact_boundary
    (J.isClosed_boundary (n := ∞) (by simp)).isCompact

/-- **The fundamental group of the interior.**  For a compact Hausdorff manifold `F` over any
model with corners and a base point `x`, there is a point `y` of the interior whose fundamental
group in the interior is isomorphic to the fundamental group of `F` at `x`. -/
theorem exists_interior_fundamentalGroup_mulEquiv (x : F) :
    ∃ y : J.interior F,
      Nonempty (FundamentalGroup (J.interior F) y ≃* FundamentalGroup F x) := by
  obtain ⟨e, -, he⟩ := exists_homotopyEquiv_interior (J := J) (F := F)
  obtain ⟨y, ⟨p⟩⟩ := he x
  exact ⟨y, ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e y).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p)⟩⟩

end Manifold
