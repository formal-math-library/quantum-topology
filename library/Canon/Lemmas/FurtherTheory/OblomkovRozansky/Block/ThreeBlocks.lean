/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.PushForward

/-!
# Three blocks of strands

The points `(X, g, Y)` with `g` in the parabolic subgroup of three blocks project to the reduced
spaces of the blocks, and the potential is the sum of those of the blocks.  So factorizations for
the blocks have a product.

## Main definitions

* `FurtherTheory.IsBlock`: the block of a parabolic subgroup, with its projection.
* `FurtherTheory.threeBlocks`: the labels of the three blocks.
* `FurtherTheory.productOfBlocks`, `FurtherTheory.threeProduct`: the product.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

section Block

variable {s m n : ℕ} {c : Fin n → ℕ} {h : s + m ≤ n}

/-- The indices `s, …, s + m - 1` are those with one of the labels. -/
def IsBlock (c : Fin n → ℕ) (h : s + m ≤ n) : Prop :=
  ∀ i k, c k = c (blockIndex h i) ↔ k ∈ Set.range (blockIndex h)

section

variable (hc : Monotone c) {A B : Matrix (Fin n) (Fin n) ℂ}

include hc in
theorem blockTriangular_label (hA : A.BlockTriangular id) : A.BlockTriangular c :=
  fun _ _ hij => hA (hc.reflect_lt hij)

theorem blockTriangular_inv_label {g : GL (Fin n) ℂ} (hg : g.val.BlockTriangular c) :
    (g⁻¹).val.BlockTriangular c := by
  rw [Matrix.coe_units_inv]
  have := g.isUnit.invertible
  exact blockTriangular_inv_of_blockTriangular hg

theorem IsBlock.submatrix_mul (hb : IsBlock c h) (hA : A.BlockTriangular c)
    (hB : B.BlockTriangular c) :
    (A * B).submatrix (blockIndex h) (blockIndex h) =
      A.submatrix (blockIndex h) (blockIndex h) * B.submatrix (blockIndex h) (blockIndex h) := by
  ext i j
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective _ (blockIndex h).injective _ _ (fun k hk => ?_)
    fun _ => rfl).symm
  rcases lt_trichotomy (c k) (c (blockIndex h i)) with h' | h' | h'
  · rw [hA h', zero_mul]
  · exact absurd ((hb i k).1 h') hk
  · rw [hB (by rwa [(hb i _).2 ⟨j, rfl⟩]), mul_zero]

end

section

variable (hc : Monotone c) (hb : IsBlock c h)

/-- The block of a point `(X, g, Y)` with `g` in a parabolic subgroup. -/
def IsBlock.point (z : (parabolicSpace c hc).Point) : ReducedPoint m :=
  .mk (ReducedPoint.X z.1 |>.submatrix (blockIndex h) (blockIndex h))
    { val := (ReducedPoint.g z.1).val.submatrix (blockIndex h) (blockIndex h)
      inv := ((ReducedPoint.g z.1)⁻¹).val.submatrix (blockIndex h) (blockIndex h)
      val_inv := by
        rw [← hb.submatrix_mul z.2 (blockTriangular_inv_label z.2), Units.mul_inv, submatrix_one]
      inv_val := by
        rw [← hb.submatrix_mul (blockTriangular_inv_label z.2) z.2, Units.inv_mul, submatrix_one] }
    (ReducedPoint.Y z.1 |>.submatrix (blockIndex h) (blockIndex h))
    (fun _ _ hij => ReducedPoint.upper z.1 ((blockIndex h).strictMono hij))
    fun _ _ hij => ReducedPoint.strictlyUpper z.1 _ _ ((blockIndex h).monotone hij)

include hc hb in
theorem IsBlock.submatrix_conj (b d : borelSubgroup n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.BlockTriangular c) :
    ((b : GL (Fin n) ℂ).val * A * ((d : GL (Fin n) ℂ)⁻¹).val).submatrix (blockIndex h)
      (blockIndex h) = (blockBorel h b : GL (Fin m) ℂ).val *
        A.submatrix (blockIndex h) (blockIndex h) * ((blockBorel h d : GL (Fin m) ℂ)⁻¹).val := by
  have hu (b : borelSubgroup n) : (b : GL (Fin n) ℂ).val.BlockTriangular c :=
    blockTriangular_label hc b.2
  rw [hb.submatrix_mul ((hu b).mul hA) (blockTriangular_inv_label (hu d)),
    hb.submatrix_mul (hu b) hA]
  rfl

theorem IsBlock.comp_point_mem {f : ReducedPoint m → ℂ} (hf : f ∈ reducedRing m) :
    (fun z => f (hb.point hc z)) ∈ (parabolicSpace c hc).ring := by
  have hr : ∀ {b : ReducedPoint n → ℂ}, b ∈ reducedRing n →
      (fun z : (parabolicSpace c hc).Point => b z.1) ∈ (parabolicSpace c hc).ring :=
    fun hb => ⟨_, hb, rfl⟩
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl) | ⟨p, rfl⟩
    · exact hr (X_mem_reducedRing _ _)
    · exact hr (g_mem_reducedRing _ _)
    · convert hr (matrixDet_mem (A := fun z : ReducedPoint n =>
        (z.g⁻¹).val.submatrix (blockIndex h) (blockIndex h)) fun i j =>
          g_inv_mem_reducedRing _ _) using 1
      funext z
      show ((hb.point hc z).g.val.det)⁻¹ = ((hb.point hc z).g⁻¹).val.det
      rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    · exact hr (Y_mem_reducedRing _ _)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem IsBlock.point_smul (u : EquivGroup Unit n 2) (z : (parabolicSpace c hc).Point) :
    hb.point hc (u • z) = blockHom Unit 2 h u • hb.point hc z := by
  refine ReducedPoint.ext ?_ (Units.ext ?_) ?_
  · refine (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.submatrix (blockIndex h)
      (blockIndex h)) (ReducedPoint.smul_X u z.1)).trans ?_
    exact congrArg (((u.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • ·) (hb.submatrix_conj hc (u.2.1 0) (u.2.1 0)
      (blockTriangular_label hc (ReducedPoint.upper z.1)))
  · refine (congrArg (fun g : GL (Fin n) ℂ => g.val.submatrix (blockIndex h)
      (blockIndex h)) (ReducedPoint.smul_g u z.1)).trans ?_
    exact hb.submatrix_conj hc (u.2.1 0) (u.2.1 1) z.2
  · refine (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.submatrix (blockIndex h)
      (blockIndex h)) (ReducedPoint.smul_Y u z.1)).trans ?_
    exact congrArg (((u.2.2.1 ^ 2 * u.2.2.2 ^ 2 : ℂˣ) : ℂ) • ·) (hb.submatrix_conj hc (u.2.1 1)
      (u.2.1 1) (blockTriangular_label hc fun i j hij =>
        ReducedPoint.strictlyUpper z.1 i j hij.le))

/-- The projection of the points with `g` in a parabolic subgroup to the reduced space of a
block. -/
def IsBlock.projection : Morphism (parabolicSpace c hc) (inflateSpace h (reducedSpace m)) where
  toFun := hb.point hc
  copies := RelEmbedding.refl _
  regular _ := hb.comp_point_mem hc
  map_smul := hb.point_smul hc

/-- The potential of a block is the part of the trace that belongs to it. -/
theorem IsBlock.reducedPotential_point (z : (parabolicSpace c hc).Point) :
    reducedPotential m (hb.point hc z) = ∑ i, (ReducedPoint.X z.1 * ((ReducedPoint.g z.1).val *
      ReducedPoint.Y z.1 * ((ReducedPoint.g z.1)⁻¹).val)) (blockIndex h i) (blockIndex h i) := by
  have hX : (ReducedPoint.X z.1).BlockTriangular c :=
    blockTriangular_label hc (ReducedPoint.upper z.1)
  have hY : (ReducedPoint.Y z.1).BlockTriangular c :=
    blockTriangular_label hc fun i j hij => ReducedPoint.strictlyUpper z.1 i j hij.le
  have hg : (ReducedPoint.g z.1).val.BlockTriangular c := z.2
  have e : (hb.point hc z).X * ((hb.point hc z).g.val * (hb.point hc z).Y *
      ((hb.point hc z).g⁻¹).val) = (ReducedPoint.X z.1 * ((ReducedPoint.g z.1).val *
        ReducedPoint.Y z.1 * ((ReducedPoint.g z.1)⁻¹).val)).submatrix (blockIndex h)
          (blockIndex h) := by
    rw [hb.submatrix_mul hX ((hg.mul hY).mul (blockTriangular_inv_label hg)),
      hb.submatrix_mul (hg.mul hY) (blockTriangular_inv_label hg), hb.submatrix_mul hg hY]
    rfl
  exact congrArg Matrix.trace e

end

end Block

section Product

variable {n s₁ s₂ s₃ m₁ m₂ m₃ : ℕ} {h₁ : s₁ + m₁ ≤ n} {h₂ : s₂ + m₂ ≤ n} {h₃ : s₃ + m₃ ≤ n}
  {S₁ : BorelSpace Unit unitFunctions m₁ 2} {S₂ : BorelSpace Unit unitFunctions m₂ 2}
  {S₃ : BorelSpace Unit unitFunctions m₃ 2} {S : BorelSpace Unit unitFunctions n 2}
  (f₁ : Morphism S (inflateSpace h₁ S₁)) (f₂ : Morphism S (inflateSpace h₂ S₂))
  (f₃ : Morphism S (inflateSpace h₃ S₃)) {F₁ : S₁.Point → ℂ} {F₂ : S₂.Point → ℂ}
  {F₃ : S₃.Point → ℂ} {F : S.Point → ℂ}
  (e : ∀ z, F₁ (f₁.toFun z) + (F₂ (f₂.toFun z) + F₃ (f₃.toFun z)) = F z)

/-- The product of factorizations for three blocks of strands, on a space for all strands where the
potential is the sum of those of the blocks. -/
def productOfBlocks : LargeHomotopyCategory (split := false) S₁ F₁ ×
    LargeHomotopyCategory (split := false) S₂ F₂ × LargeHomotopyCategory (split := false) S₃ F₃ ⥤
      LargeHomotopyCategory (split := false) S F :=
  (inflateHomotopy h₁ ⋙ f₁.pullbackHomotopy).prod
      ((inflateHomotopy h₂ ⋙ f₂.pullbackHomotopy).prod (inflateHomotopy h₃ ⋙ f₃.pullbackHomotopy) ⋙
        EquivariantHomotopyCategory.tensor _ _ _) ⋙
    EquivariantHomotopyCategory.tensor _ _ _ ⋙ EquivariantHomotopyCategory.ofPotentialEq e

end Product

section Three

variable {a r n : ℕ}

/-- The labels of three blocks: the first `a` strands, the next `r`, and the others. -/
def threeBlocks (a r : ℕ) (k : Fin n) : ℕ :=
  if (k : ℕ) < a then 0 else if (k : ℕ) < a + r then 1 else 2

theorem monotone_threeBlocks (a r : ℕ) : Monotone (threeBlocks (n := n) a r) := fun k l h => by
  have : (k : ℕ) ≤ l := h
  unfold threeBlocks
  split_ifs <;> omega

theorem isBlock_threeBlocks {s m : ℕ} (h : s + m ≤ n)
    (e : s = 0 ∧ m = a ∨ s = a ∧ m = r ∨ s = a + r ∧ m = n - (a + r)) :
    IsBlock (threeBlocks a r) h := fun i k => by
  have hi := i.2
  have hk := k.2
  rw [mem_range_blockIndex]
  unfold threeBlocks
  rw [coe_blockIndex]
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> simp <;> omega

variable (h : a + r ≤ n)

include h in
theorem left_le : 0 + a ≤ n := by omega

include h in
theorem right_le : a + r + (n - (a + r)) ≤ n := by omega

theorem isBlock_left : IsBlock (threeBlocks a r) (left_le h) :=
  isBlock_threeBlocks _ (.inl ⟨rfl, rfl⟩)

theorem isBlock_middle : IsBlock (threeBlocks a r) h :=
  isBlock_threeBlocks _ (.inr (.inl ⟨rfl, rfl⟩))

theorem isBlock_right : IsBlock (threeBlocks a r) (right_le h) :=
  isBlock_threeBlocks _ (.inr (.inr ⟨rfl, rfl⟩))

/-- The points with `g` in the subgroup of the three blocks. -/
abbrev threeSpace (a r n : ℕ) : BorelSpace Unit unitFunctions n 2 :=
  parabolicSpace (threeBlocks a r) (monotone_threeBlocks a r)

/-- The projection to the first strands. -/
abbrev leftProjection : Morphism (threeSpace a r n) (inflateSpace (left_le h) (reducedSpace a)) :=
  (isBlock_left h).projection (monotone_threeBlocks a r)

/-- The projection to the strands of the block. -/
abbrev middleProjection : Morphism (threeSpace a r n) (inflateSpace h (reducedSpace r)) :=
  (isBlock_middle h).projection (monotone_threeBlocks a r)

/-- The projection to the last strands. -/
abbrev rightProjection :
    Morphism (threeSpace a r n) (inflateSpace (right_le h) (reducedSpace (n - (a + r)))) :=
  (isBlock_right h).projection (monotone_threeBlocks a r)

/-- A sum over all strands is the sum over the blocks. -/
theorem sum_threeBlocks (D : Fin n → ℂ) : ∑ i, D (blockIndex (left_le h) i) +
    (∑ i, D (blockIndex h i) + ∑ i, D (blockIndex (right_le h) i)) = ∑ k, D k := by
  let e : Fin a ⊕ Fin r ⊕ Fin (n - (a + r)) → Fin n := Sum.elim (blockIndex (left_le h))
    (Sum.elim (blockIndex h) (blockIndex (right_le h)))
  have he : Function.Bijective e := by
    refine ⟨?_, fun k => ?_⟩
    · rintro (i | i | i) (j | j | j) hij <;> have hij := congrArg Fin.val hij <;> have hi := i.2 <;>
        have hj := j.2 <;> simp [e] at hij ⊢ <;> omega
    · rcases lt_or_ge (k : ℕ) a with h₁ | h₁
      · exact ⟨.inl ⟨k, h₁⟩, Fin.ext (by simp [e])⟩
      · rcases lt_or_ge (k : ℕ) (a + r) with h₂ | h₂
        · exact ⟨.inr (.inl ⟨k - a, by omega⟩), Fin.ext (by simp [e]; omega)⟩
        · exact ⟨.inr (.inr ⟨k - (a + r), by omega⟩), Fin.ext (by simp [e]; omega)⟩
  rw [← (Equiv.ofBijective e he).sum_comp D, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

/-- The potential is the sum of those of the blocks. -/
theorem neg_reducedPotential_three (z : (threeSpace a r n).Point) :
    -reducedPotential a ((leftProjection h).toFun z) +
      (-reducedPotential r ((middleProjection h).toFun z) +
        -reducedPotential (n - (a + r)) ((rightProjection h).toFun z)) =
      -reducedPotential n z.1 := by
  have hp {s m : ℕ} {h : s + m ≤ n} (hb : IsBlock (threeBlocks a r) h) :=
    hb.reducedPotential_point (monotone_threeBlocks a r) z
  rw [← neg_add, ← neg_add]
  exact congrArg Neg.neg ((congrArg₂ (· + ·) (hp (isBlock_left h)) (congrArg₂ (· + ·)
    (hp (isBlock_middle h)) (hp (isBlock_right h)))).trans (sum_threeBlocks h fun k =>
      (ReducedPoint.X z.1 * ((ReducedPoint.g z.1).val * ReducedPoint.Y z.1 *
        ((ReducedPoint.g z.1)⁻¹).val)) k k))

/-- The product of factorizations for the three blocks, on the points with `g` in their subgroup. -/
def threeProduct : LargeHomotopyCategory (split := false) (reducedSpace a)
        (fun z => -reducedPotential a z) ×
      LargeHomotopyCategory (split := false) (reducedSpace r) (fun z => -reducedPotential r z) ×
        LargeHomotopyCategory (split := false) (reducedSpace (n - (a + r)))
          (fun z => -reducedPotential _ z) ⥤
    LargeHomotopyCategory (split := false) (threeSpace a r n) fun z => -reducedPotential n z.1 :=
  productOfBlocks (leftProjection h) (middleProjection h) (rightProjection h)
    (neg_reducedPotential_three h)

end Three

end FurtherTheory
