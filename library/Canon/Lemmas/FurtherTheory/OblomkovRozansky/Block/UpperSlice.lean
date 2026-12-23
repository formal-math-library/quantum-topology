/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.FullSpace
import Canon.OblomkovRozansky.KnorrerSlice

/-!
# The points of the full space with `X` upper triangular

The points `(X, g, Y₁, Y₂)` of `𝒳_2°` with `X` upper triangular project to the reduced space, and
those among them with `g` block upper triangular to the points of the reduced space with such `g`.

## Main definitions

* `FurtherTheory.upperSliceSpace`, `FurtherTheory.upperFullSpace`: the two spaces.
* `FurtherTheory.sliceProjection`, `FurtherTheory.upperFullProjection`: their projections.
* `FurtherTheory.upperFullInclusion`: the inclusion.
* `FurtherTheory.upperSlicePullback`, `FurtherTheory.upperFullPullback`: the pullbacks along the
  projections.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.GSlice (SlicePoint sliceSpace slicePotential)

namespace FurtherTheory

variable {n : ℕ}

/-- The points `(X, g, Y₁, Y₂)` of `𝒳_2°` with `X` upper triangular. -/
def upperSliceLocus (n : ℕ) : SubMulAction (EquivGroup Unit n 2) (sliceSpace n 1).Point where
  carrier := {z : SlicePoint n 1 | z.X.BlockTriangular id}
  smul_mem' u _ hz _ _ hij := (congrArg (((u.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * ·)
    ((((u.2.1 0).2.mul hz).mul ((u.2.1 0)⁻¹).2) hij)).trans (mul_zero _)

instance : Fact ((sliceSpace n 1).IsClosedLocus (upperSliceLocus n)) :=
  ⟨fun _ h i j hij => h _ (SlicePoint.X_mem i j) fun _ hy => hy hij⟩

/-- The space of these points. -/
abbrev upperSliceSpace (n : ℕ) : BorelSpace Unit unitFunctions n 2 :=
  (sliceSpace n 1).restrictSpace (upperSliceLocus n)

/-- The point `(X, g, Y₂)` of the reduced space. -/
def sliceBase (z : SlicePoint n 1) (hz : z.X.BlockTriangular id) : (reducedSpace n).Point :=
  ReducedPoint.mk (n := n) z.X (z.g 0) (z.Y 1) (fun _ _ h => hz h) (fun i j h => z.Y_strict 1 i j h)

/-- The projection to the reduced space. -/
def sliceProjection (n : ℕ) : Morphism (upperSliceSpace n) (reducedSpace n) where
  toFun z := sliceBase z.1 z.2
  copies := RelEmbedding.refl _
  regular a ha := by
    have hr : ∀ {a : SlicePoint n 1 → ℂ}, a ∈ SlicePoint.functions n 1 →
        (fun z : (upperSliceSpace n).Point => a z.1) ∈ (upperSliceSpace n).ring :=
      fun ha => ⟨_, ha, rfl⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl) | ⟨p, rfl⟩
      · exact hr (SlicePoint.X_mem _ _)
      · exact hr (SlicePoint.g_mem 0 _ _)
      · exact hr (SlicePoint.detInv_mem 0)
      · exact hr (SlicePoint.Y_mem 1 _ _)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul _ _ := rfl

/-- On these points the potential is minus the reduced potential. -/
theorem slicePotential_upper (z : (upperSliceSpace n).Point) :
    -reducedPotential n ((sliceProjection n).toFun z) = slicePotential n z.1 :=
  (potential_slicePoint ((sliceProjection n).toFun z)
    ⟨SlicePoint.Y z.1 0, SlicePoint.Y_strict z.1 0⟩).symm.trans
      ((GSlice.slicePotential_toSlice _).symm.trans (congrArg (slicePotential n) (SlicePoint.ext
        (show (1⁻¹ : GL (Fin n) ℂ).val * SlicePoint.X z.1 * (1 : GL (Fin n) ℂ).val = _ by simp)
        (funext fun k => by
          obtain rfl := Subsingleton.elim k 0
          exact (show (1 : GL (Fin n) ℂ)⁻¹ * SlicePoint.g z.1 0 = _ by simp))
        (funext fun k => by fin_cases k <;> rfl))))

/-- The pullback from the reduced space to the points with `X` upper triangular. -/
def upperSlicePullback (n : ℕ) :
    LargeHomotopyCategory (split := false) (reducedSpace n) (fun z => -reducedPotential n z) ⥤
      LargeHomotopyCategory (split := false) (upperSliceSpace n) fun z => slicePotential n z.1 :=
  (sliceProjection n).pullbackHomotopy ⋙
    EquivariantHomotopyCategory.ofPotentialEq slicePotential_upper

variable (b : Fin n → ℕ) (hb : Monotone b)

/-- The points with `X` upper triangular among those with `X` and `g` block upper triangular. -/
def upperFullLocus : SubMulAction (EquivGroup Unit n 2) (fullSpace b hb).Point where
  carrier := {z | (SlicePoint.X z.1).BlockTriangular id}
  smul_mem' u _ hz := (upperSliceLocus n).smul_mem u hz

instance : Fact ((fullSpace b hb).IsClosedLocus (upperFullLocus b hb)) :=
  ⟨fun _ h i j hij => h _ ⟨_, SlicePoint.X_mem i j, rfl⟩ fun _ hy => hy hij⟩

/-- The space of these points. -/
abbrev upperFullSpace : BorelSpace Unit unitFunctions n 2 :=
  (fullSpace b hb).restrictSpace (upperFullLocus b hb)

/-- The inclusion in the space of all points with `X` upper triangular. -/
def upperFullInclusion : Morphism (upperFullSpace b hb) (upperSliceSpace n) where
  toFun z := ⟨z.1.1, z.2⟩
  copies := RelEmbedding.refl _
  regular := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  map_smul _ _ := rfl

/-- The projection to the points of the reduced space with `g` block upper triangular. -/
def upperFullProjection : Morphism (upperFullSpace b hb) (parabolicSpace b hb) where
  toFun z := ⟨(sliceProjection n).toFun ⟨z.1.1, z.2⟩, z.1.2.2⟩
  copies := RelEmbedding.refl _
  regular := by
    rintro _ ⟨a, ha, rfl⟩
    exact (upperFullInclusion b hb).regular _ ((sliceProjection n).regular a ha)
  map_smul _ _ := rfl

variable {b}

/-- The pullback from the points of the reduced space with `g` block upper triangular. -/
def upperFullPullback :
    LargeHomotopyCategory (parabolicSpace b hb) (fun z => -reducedPotential n z.1)
        (split := false) ⥤
      LargeHomotopyCategory (upperFullSpace b hb) (fun z => slicePotential n z.1.1)
        (split := false) :=
  (upperFullProjection b hb).pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq
    fun z => slicePotential_upper ((upperFullInclusion b hb).toFun z)

end FurtherTheory
