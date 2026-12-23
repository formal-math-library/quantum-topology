/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.ThreeBlocks
import Canon.Lemmas.FurtherTheory.OblomkovSlice.Space

/-!
# Three blocks of strands on the full space

The points `(X, g, Y₁, Y₂)` of `𝒳_2°` with `X` and `g` block upper triangular project to the spaces
`𝒳_2°` of the blocks, and the potential is the sum of those of the blocks.  So factorizations for
the blocks have a product.

## Main definitions

* `FurtherTheory.fullLocus`: the points with `X` and `g` block upper triangular.
* `FurtherTheory.IsBlock.fullProjection`: the projection to a block.
* `FurtherTheory.fullProduct`: the product.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.GSlice (SlicePoint sliceSpace slicePotential)

namespace FurtherTheory

variable {n : ℕ}

section Locus

variable (b : Fin n → ℕ) (hb : Monotone b)

/-- The points `(X, g, Y₁, Y₂)` of `𝒳_2°` with `X` and `g` block upper triangular. -/
def fullLocus : SubMulAction (EquivGroup Unit n 2) (sliceSpace n 1).Point where
  carrier := {z : SlicePoint n 1 | z.X.BlockTriangular b ∧ (z.g 0).val.BlockTriangular b}
  smul_mem' u z hz := by
    have hu (v : borelSubgroup n) : (v : GL (Fin n) ℂ).val.BlockTriangular b :=
      blockTriangular_label hb v.2
    exact ⟨fun i j hij => (congrArg (((u.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * ·)
      ((((hu (u.2.1 0)).mul hz.1).mul (hu (u.2.1 0)⁻¹)) hij)).trans (mul_zero _),
        ((hu (u.2.1 0)).mul hz.2).mul (hu (u.2.1 1)⁻¹)⟩

instance : Fact ((sliceSpace n 1).IsClosedLocus (fullLocus b hb)) :=
  ⟨fun _ h => ⟨fun i j hij => h _ (SlicePoint.X_mem i j) fun _ hy => hy.1 hij,
    fun i j hij => h _ (SlicePoint.g_mem 0 i j) fun _ hy => hy.2 hij⟩⟩

/-- The space of these points. -/
abbrev fullSpace : BorelSpace Unit unitFunctions n 2 :=
  (sliceSpace n 1).restrictSpace (fullLocus b hb)

end Locus

section Block

variable {s m : ℕ} {c : Fin n → ℕ} {h : s + m ≤ n} (hc : Monotone c) (hb : IsBlock c h)

/-- The block of a point with `X` and `g` block upper triangular. -/
def IsBlock.fullPoint (z : (fullSpace c hc).Point) : SlicePoint m 1 where
  X := (SlicePoint.X z.1).submatrix (blockIndex h) (blockIndex h)
  g _ :=
    { val := (SlicePoint.g z.1 0).val.submatrix (blockIndex h) (blockIndex h)
      inv := ((SlicePoint.g z.1 0)⁻¹).val.submatrix (blockIndex h) (blockIndex h)
      val_inv := by
        rw [← hb.submatrix_mul z.2.2 (blockTriangular_inv_label z.2.2), Units.mul_inv,
          submatrix_one]
      inv_val := by
        rw [← hb.submatrix_mul (blockTriangular_inv_label z.2.2) z.2.2, Units.inv_mul,
          submatrix_one] }
  Y k := (SlicePoint.Y z.1 k).submatrix (blockIndex h) (blockIndex h)
  Y_strict k _ _ hij := SlicePoint.Y_strict z.1 k _ _ ((blockIndex h).monotone hij)

/-- The projection of these points to the space `𝒳_2°` of a block. -/
def IsBlock.fullProjection : Morphism (fullSpace c hc) (inflateSpace h (sliceSpace m 1)) where
  toFun := hb.fullPoint hc
  copies := RelEmbedding.refl _
  regular f hf := by
    have hr : ∀ {a : SlicePoint n 1 → ℂ}, a ∈ SlicePoint.functions n 1 →
        (fun z : (fullSpace c hc).Point => a z.1) ∈ (fullSpace c hc).ring :=
      fun ha => ⟨_, ha, rfl⟩
    have hg (i j : Fin n) : (fun z : SlicePoint n 1 => ((z.g 0)⁻¹).val i j) ∈
        SlicePoint.functions n 1 := by
      simpa [Matrix.coe_units_inv] using
        matrixInv_mem (SlicePoint.g_mem (n := n) (ℓ := 1) 0) (SlicePoint.detInv_mem 0) i j
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
      · exact hr (SlicePoint.X_mem _ _)
      · exact hr (SlicePoint.g_mem 0 _ _)
      · convert hr (matrixDet_mem (A := fun z : SlicePoint n 1 =>
          ((z.g 0)⁻¹).val.submatrix (blockIndex h) (blockIndex h)) fun i j => hg _ _) using 1
        funext z
        show ((hb.fullPoint hc z).g k).val.det⁻¹ = (((hb.fullPoint hc z).g k)⁻¹).val.det
        rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      · exact hr (SlicePoint.Y_mem p.1 _ _)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul u z := by
    refine SlicePoint.ext ?_ (funext fun k => Units.ext ?_) (funext fun k => ?_)
    · exact congrArg (((u.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • ·) (hb.submatrix_conj hc (u.2.1 0) (u.2.1 0)
        z.2.1)
    · obtain rfl := Subsingleton.elim k 0
      exact hb.submatrix_conj hc (u.2.1 0) (u.2.1 1) z.2.2
    · exact congrArg (((u.2.2.1 ^ 2 * u.2.2.2 ^ 2 : ℂˣ) : ℂ) • ·) (hb.submatrix_conj hc (u.2.1 k)
        (u.2.1 k) (blockTriangular_label hc fun i j hij =>
          SlicePoint.Y_strict z.1 k i j hij.le))

/-- The potential of a block is the part of the trace that belongs to it. -/
theorem IsBlock.slicePotential_fullPoint (z : (fullSpace c hc).Point) :
    slicePotential m (hb.fullPoint hc z) = ∑ i, (SlicePoint.X z.1 * (SlicePoint.Y z.1 0 -
      (SlicePoint.g z.1 0).val * SlicePoint.Y z.1 1 * ((SlicePoint.g z.1 0)⁻¹).val))
        (blockIndex h i) (blockIndex h i) := by
  have hY (k : Fin 2) : (SlicePoint.Y z.1 k).BlockTriangular c :=
    blockTriangular_label hc fun i j hij => SlicePoint.Y_strict z.1 k i j hij.le
  have hg : (SlicePoint.g z.1 0).val.BlockTriangular c := z.2.2
  have e : (hb.fullPoint hc z).X * ((hb.fullPoint hc z).Y 0 - ((hb.fullPoint hc z).g 0).val *
      (hb.fullPoint hc z).Y 1 * (((hb.fullPoint hc z).g 0)⁻¹).val) =
        (SlicePoint.X z.1 * (SlicePoint.Y z.1 0 - (SlicePoint.g z.1 0).val * SlicePoint.Y z.1 1 *
          ((SlicePoint.g z.1 0)⁻¹).val)).submatrix (blockIndex h) (blockIndex h) := by
    rw [hb.submatrix_mul z.2.1 ((hY 0).sub ((hg.mul (hY 1)).mul (blockTriangular_inv_label hg))),
      submatrix_sub, Pi.sub_apply, Pi.sub_apply,
      hb.submatrix_mul (hg.mul (hY 1)) (blockTriangular_inv_label hg), hb.submatrix_mul hg (hY 1)]
    rfl
  exact congrArg Matrix.trace e

end Block

section Three

variable {a r : ℕ} (h : a + r ≤ n)

/-- The points with `X` and `g` block upper triangular for the three blocks. -/
abbrev threeFullSpace (a r n : ℕ) : BorelSpace Unit unitFunctions n 2 :=
  fullSpace (threeBlocks a r) (monotone_threeBlocks a r)

/-- The potential is the sum of those of the blocks. -/
theorem slicePotential_three (z : (threeFullSpace a r n).Point) :
    slicePotential a ((isBlock_left h).fullPoint (monotone_threeBlocks a r) z) +
      (slicePotential r ((isBlock_middle h).fullPoint (monotone_threeBlocks a r) z) +
        slicePotential (n - (a + r)) ((isBlock_right h).fullPoint (monotone_threeBlocks a r) z)) =
      slicePotential n z.1 := by
  have hp {s m : ℕ} {h : s + m ≤ n} (hb : IsBlock (threeBlocks a r) h) :=
    hb.slicePotential_fullPoint (monotone_threeBlocks a r) z
  exact (congrArg₂ (· + ·) (hp (isBlock_left h)) (congrArg₂ (· + ·) (hp (isBlock_middle h))
    (hp (isBlock_right h)))).trans (sum_threeBlocks h fun k => (SlicePoint.X z.1 *
      (SlicePoint.Y z.1 0 - (SlicePoint.g z.1 0).val * SlicePoint.Y z.1 1 *
        ((SlicePoint.g z.1 0)⁻¹).val)) k k)

/-- The product of factorizations for the three blocks, on the points with `X` and `g` block upper
triangular. -/
def fullProduct : LargeHomotopyCategory (split := false) (sliceSpace a 1) (slicePotential a) ×
      LargeHomotopyCategory (split := false) (sliceSpace r 1) (slicePotential r) ×
        LargeHomotopyCategory (split := false) (sliceSpace (n - (a + r)) 1) (slicePotential _) ⥤
    LargeHomotopyCategory (split := false) (threeFullSpace a r n) fun z => slicePotential n z.1 :=
  productOfBlocks ((isBlock_left h).fullProjection (monotone_threeBlocks a r))
    ((isBlock_middle h).fullProjection (monotone_threeBlocks a r))
    ((isBlock_right h).fullProjection (monotone_threeBlocks a r)) (slicePotential_three h)

end Three

end FurtherTheory
