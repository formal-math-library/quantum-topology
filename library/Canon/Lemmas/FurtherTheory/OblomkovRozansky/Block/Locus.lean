import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Pullback
import Canon.Lemmas.OblomkovRozansky.LocusSpace
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.OblomkovRozansky.ReducedSpace

/-!
# The reduced space of a block of strands

The points `(X, g, Y)` of the reduced space where `g` is upper triangular but for a block of
consecutive strands project to the reduced space of the block.

## Main definitions

* `FurtherTheory.parabolicSpace`: the points with `g` in a parabolic subgroup.
* `FurtherTheory.blockSpace`: those where `g` is upper triangular but for a block.
* `FurtherTheory.blockProjection`: the projection.
* `FurtherTheory.blockPullback`: the pullback of factorizations along it.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

section Parabolic

variable {n : ℕ} (b : Fin n → ℕ) (hb : Monotone b)

/-- The points `(X, g, Y)` of the reduced space with `g` in the parabolic subgroup of the block
upper triangular matrices.  Two indices belong to the same block if `b` has the same value there. -/
def parabolicLocus : SubMulAction (EquivGroup Unit n 2) (reducedSpace n).Point where
  carrier := {z : ReducedPoint n | z.g.val.BlockTriangular b}
  smul_mem' h z hz := by
    have hu : ∀ u : borelSubgroup n, (u : GL (Fin n) ℂ).val.BlockTriangular b :=
      fun u _ _ hij => u.2 (hb.reflect_lt hij)
    have e : (h • z : ReducedPoint n).g = _ := ReducedPoint.smul_g h z
    show (h • z : ReducedPoint n).g.val.BlockTriangular b
    rw [e]
    exact ((hu (h.2.1 0)).mul hz).mul (hu (h.2.1 1)⁻¹)

instance : Fact ((reducedSpace n).IsClosedLocus (parabolicLocus b hb)) :=
  ⟨fun _ h i j hij => h _ (g_mem_reducedRing i j) fun _ hy => hy hij⟩

/-- The space of these points. -/
abbrev parabolicSpace : BorelSpace Unit unitFunctions n 2 :=
  (reducedSpace n).restrictSpace (parabolicLocus b hb)

/-- The inclusion of these points in the reduced space. -/
abbrev parabolicInclusion : Morphism (parabolicSpace b hb) (reducedSpace n) :=
  (reducedSpace n).inclusion (parabolicLocus b hb)

end Parabolic

variable {a r n : ℕ}

/-- The points `(X, g, Y)` of the reduced space where `g` is upper triangular but for the block of
the indices `a, …, a + r - 1`. -/
abbrev blockLocus (a r n : ℕ) : SubMulAction (EquivGroup Unit n 2) (reducedSpace n).Point :=
  parabolicLocus (blockLabel a r) (monotone_blockLabel a r)

/-- The space of these points. -/
abbrev blockSpace (a r n : ℕ) : BorelSpace Unit unitFunctions n 2 :=
  (reducedSpace n).restrictSpace (blockLocus a r n)

/-- The block of a point: the points `(X, g, Y)` of the reduced space where `g` is upper triangular
but for the block go to the blocks of `X`, `g` and `Y`. -/
def blockPoint (h : a + r ≤ n) (z : (blockSpace a r n).Point) : ReducedPoint r :=
  .mk (ReducedPoint.X z.1 |>.submatrix (blockIndex h) (blockIndex h))
    (blockUnit h (ReducedPoint.g z.1) z.2)
    (ReducedPoint.Y z.1 |>.submatrix (blockIndex h) (blockIndex h))
    (fun _ _ hij => ReducedPoint.upper z.1 ((blockIndex h).strictMono hij))
    fun _ _ hij => ReducedPoint.strictlyUpper z.1 _ _ ((blockIndex h).monotone hij)

theorem g_inv_mem_reducedRing (i j : Fin n) :
    (fun z : ReducedPoint n => (z.g⁻¹).val i j) ∈ reducedRing n := by
  simpa [Matrix.coe_units_inv] using matrixInv_mem g_mem_reducedRing detInv_mem_reducedRing i j

theorem submatrix_borel_conj (h : a + r ≤ n) (b c : borelSubgroup n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.BlockTriangular (blockLabel a r)) :
    ((b : GL (Fin n) ℂ).val * A * ((c : GL (Fin n) ℂ)⁻¹).val).submatrix (blockIndex h)
      (blockIndex h) = (blockBorel h b : GL (Fin r) ℂ).val *
        A.submatrix (blockIndex h) (blockIndex h) * ((blockBorel h c : GL (Fin r) ℂ)⁻¹).val := by
  rw [submatrix_mul_of_blockTriangular h ((blockTriangular_borel b).mul hA)
    (blockTriangular_inv (blockTriangular_borel c)),
    submatrix_mul_of_blockTriangular h (blockTriangular_borel b) hA]
  rfl

/-- The projection of the points where `g` is upper triangular but for a block to the reduced space
of the block. -/
def blockProjection (h : a + r ≤ n) :
    Morphism (blockSpace a r n) (inflateSpace h (reducedSpace r)) where
  toFun := blockPoint h
  copies := RelEmbedding.refl _
  regular f hf := by
    have hr : ∀ {b : ReducedPoint n → ℂ}, b ∈ reducedRing n →
        (fun z : (blockSpace a r n).Point => b z.1) ∈ (blockSpace a r n).ring :=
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
        show ((blockUnit h (ReducedPoint.g z.1) z.2).val.det)⁻¹ =
          ((blockUnit h (ReducedPoint.g z.1) z.2)⁻¹).val.det
        rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      · exact hr (Y_mem_reducedRing _ _)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul s z := by
    refine ReducedPoint.ext ?_ (Units.ext ?_) ?_
    · refine (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.submatrix (blockIndex h)
        (blockIndex h)) (ReducedPoint.smul_X s z.1)).trans ?_
      exact congrArg (((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • ·) (submatrix_borel_conj h (s.2.1 0) (s.2.1 0)
        (blockTriangular_of_upper (ReducedPoint.upper z.1)))
    · refine (congrArg (fun g : GL (Fin n) ℂ => g.val.submatrix (blockIndex h)
        (blockIndex h)) (ReducedPoint.smul_g s z.1)).trans ?_
      exact submatrix_borel_conj h (s.2.1 0) (s.2.1 1) z.2
    · refine (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.submatrix (blockIndex h)
        (blockIndex h)) (ReducedPoint.smul_Y s z.1)).trans ?_
      exact congrArg (((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) • ·) (submatrix_borel_conj h (s.2.1 1)
        (s.2.1 1) (blockTriangular_of_upper fun i j hij =>
          ReducedPoint.strictlyUpper z.1 i j hij.le))

/-- Outside the block the diagonal of a product is that of the factors. -/
theorem mul_apply_of_notMem {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.BlockTriangular (blockLabel a r)) (hB : B.BlockTriangular (blockLabel a r)) {k : Fin n}
    (hk : ¬(a ≤ k ∧ (k : ℕ) < a + r)) : (A * B) k k = A k k * B k k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
  have hne : (l : ℕ) ≠ k := fun e => hl (Fin.ext e)
  have hk' : blockLabel a r k = k := if_neg hk
  rcases lt_or_ge (blockLabel a r l) k with h | h
  · rw [hA (by rwa [hk']), zero_mul]
  · rw [hB (by
      rw [hk']
      refine lt_of_le_of_ne h fun e => ?_
      unfold blockLabel at e
      split_ifs at e <;> omega), mul_zero]

/-- The potential is that of the block. -/
theorem reducedPotential_blockPoint (h : a + r ≤ n) (z : (blockSpace a r n).Point) :
    reducedPotential n z.1 = reducedPotential r (blockPoint h z) := by
  have hX : (ReducedPoint.X z.1).BlockTriangular (blockLabel a r) :=
    blockTriangular_of_upper (ReducedPoint.upper z.1)
  have hY : (ReducedPoint.Y z.1).BlockTriangular (blockLabel a r) :=
    blockTriangular_of_upper fun i j hij => ReducedPoint.strictlyUpper z.1 i j hij.le
  have hg : (ReducedPoint.g z.1).val.BlockTriangular (blockLabel a r) := z.2
  show (ReducedPoint.X z.1 * ((ReducedPoint.g z.1).val * ReducedPoint.Y z.1 *
    ((ReducedPoint.g z.1)⁻¹).val)).trace = ((blockPoint h z).X * ((blockPoint h z).g.val *
      (blockPoint h z).Y * ((blockPoint h z).g⁻¹).val)).trace
  have e : (blockPoint h z).X * ((blockPoint h z).g.val * (blockPoint h z).Y *
      ((blockPoint h z).g⁻¹).val) = (ReducedPoint.X z.1 * ((ReducedPoint.g z.1).val *
        ReducedPoint.Y z.1 * ((ReducedPoint.g z.1)⁻¹).val)).submatrix (blockIndex h)
          (blockIndex h) := by
    rw [submatrix_mul_of_blockTriangular h hX ((hg.mul hY).mul (blockTriangular_inv hg)),
      submatrix_mul_of_blockTriangular h (hg.mul hY) (blockTriangular_inv hg),
      submatrix_mul_of_blockTriangular h hg hY]
    rfl
  rw [e]
  refine (Fintype.sum_of_injective _ (blockIndex h).injective _ _ (fun k hk => ?_)
    fun _ => rfl).symm
  rw [mem_range_blockIndex] at hk
  rw [diag_apply, mul_apply_of_notMem hX ((hg.mul hY).mul (blockTriangular_inv hg)) hk,
    mul_apply_of_notMem (hg.mul hY) (blockTriangular_inv hg) hk, mul_apply_of_notMem hg hY hk,
    ReducedPoint.strictlyUpper z.1 k k le_rfl]
  simp

/-- The pullback of factorizations along the projection to the reduced space of the block. -/
def blockPullback (h : a + r ≤ n) :
    LargeHomotopyCategory (reducedSpace r) (fun z => -reducedPotential r z) (split := false) ⥤
      LargeHomotopyCategory (blockSpace a r n) (fun z => -reducedPotential n z.1)
        (split := false) :=
  inflateHomotopy h ⋙ (blockProjection h).pullbackHomotopy ⋙
    EquivariantHomotopyCategory.ofPotentialEq fun z =>
      congrArg Neg.neg (reducedPotential_blockPoint h z).symm

/-- The value of the pullback. -/
def blockPullbackObj (h : a + r ≤ n)
    (X : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z) :
    MixedFactorization (blockSpace a r n) fun z => -reducedPotential n z.1 :=
  EquivariantFactorization.ofPotentialEqObj
    (fun z => congrArg Neg.neg (reducedPotential_blockPoint h z).symm)
    ((blockProjection h).pullbackObj (inflateObj h X))

end FurtherTheory
