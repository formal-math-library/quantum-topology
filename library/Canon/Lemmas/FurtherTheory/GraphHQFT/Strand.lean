/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns

/-!
# Cylinders over a surface with a marked point

The cylinder over a surface with a marked point contains the ribbon graph with one arc, over this
point.  Its framing is given by a framing of the point.

## Main definitions

* `FurtherTheory.GraphHQFT.upright`: the box over a disc.
* `FurtherTheory.GraphHQFT.markedStrand`: the graph with one arc over a point.
* `FurtherTheory.GraphHQFT.strandProj`: the projection off the arc onto the surface off the point.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)
open Manifold.ProdOverHalfSpace (toProd ofProd)

variable {X : Type*} [TopologicalSpace X] {x : X} {M : HQFT.XManifold.{0} X x 2}

/-- A point of a cylinder as a pair of its height and its place on the surface. -/
def pair : C(M.cylinderCobordism.W, I × M.M) :=
  ⟨fun w : InstantonFloer.OrientedCylinder.Space 2 M.M => toProd w,
    (Manifold.ModelChange.homeomorph _ _ _).symm.continuous⟩

theorem continuous_slice_uncurry :
    Continuous fun p : I × M.M => (M.slice p.1 p.2 : M.cylinderCobordism.W) :=
  (Manifold.ModelChange.homeomorph _ _ _).continuous

theorem slice_pair (w : M.cylinderCobordism.W) : M.slice (pair w).1 (pair w).2 = w := rfl

/-- The box in the cylinder over the square `i` in a surface. -/
def upright (M : HQFT.XManifold.{0} X x 2) (i : ℝ × ℝ → M.M) (p : ℝ × ℝ × ℝ) :
    M.cylinderCobordism.W :=
  M.slice (projIcc 0 1 zero_le_one p.2.1) (i (p.1, p.2.2))

/-- No component of a cylinder is closed. -/
theorem not_disjoint_boundary (w : M.cylinderCobordism.W) :
    ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W) := by
  have hc : Continuous fun t : I => (M.slice t (pair w).2 : M.cylinderCobordism.W) :=
    continuous_slice_uncurry.comp (continuous_id.prodMk continuous_const)
  refine not_disjoint_iff.2 ⟨M.slice ⊥ (pair w).2,
    (isPreconnected_range hc).subset_connectedComponent ⟨_, slice_pair w⟩ ⟨_, rfl⟩, ?_⟩
  rw [← M.cylinderCobordism.range_union]
  exact .inl ⟨_, rfl⟩

variable {i : ℝ × ℝ → M.M} (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (ha : i (1 / 2, 0) ∉ M.basepoints)

/-- The ribbon graph with one arc, over the middle of a square in the surface. -/
def markedStrand : RibbonGraph M.cylinderCobordism.toCobordism :=
  column hi fun _ => slice_notMem_boundaryPoints M ha _

theorem mem_support_markedStrand {w : M.cylinderCobordism.W} :
    w ∈ (markedStrand hi ha).support ↔ (pair w).2 = i (1 / 2, 0) := by
  constructor
  · rintro (hw | hw) <;> simp only [mem_iUnion, mem_image] at hw
    · exact hw.choose.elim0
    · obtain ⟨-, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩, rfl⟩ := hw
      rfl
  · intro hw
    refine .inr (mem_iUnion.2 ⟨(0 : Fin 1), (1 / 2, (pair w).1, 0), ⟨rfl, (pair w).1.2, rfl⟩, ?_⟩)
    show M.slice (projIcc 0 1 zero_le_one ((pair w).1 : ℝ)) (i (1 / 2, 0)) = w
    rw [projIcc_val, ← hw]
    rfl

/-- The projection of the cylinder off the arc onto the surface off the marked point. -/
def strandProj : C(↥(markedStrand hi ha).supportᶜ, {m // m ≠ i (1 / 2, 0)}) :=
  ⟨fun w => ⟨(pair w.1).2, fun h => w.2 ((mem_support_markedStrand hi ha).2 h)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The surface at the height `t` without the point of the arc. -/
def strandLevel (t : I) :
    C({m // M.slice t m ∉ (markedStrand hi ha).support}, {m // m ≠ i (1 / 2, 0)}) :=
  ⟨fun m => ⟨m.1, fun h => m.2 ((mem_support_markedStrand hi ha).2 h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The cylinder over the surface off the marked point. -/
def strandSlice : C(I × {m // m ≠ i (1 / 2, 0)}, ↥(markedStrand hi ha).supportᶜ) :=
  ⟨fun p => ⟨M.slice p.1 p.2, fun h => p.2.2 ((mem_support_markedStrand hi ha).1 h)⟩,
    (continuous_slice_uncurry.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

end FurtherTheory.GraphHQFT
