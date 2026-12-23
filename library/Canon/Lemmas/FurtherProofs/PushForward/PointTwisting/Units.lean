/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Tensor
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Flatten

/-!
# Products with the class of an idempotent of rank one

## Main results

* `KTheory.IsLineUnits.map_eq_k0Product`: the product with the class of an idempotent that has
  matrix units with a representation.
* `KTheory.flattenHom_flattenHom`: two flattenings that compose to the identity.
-/

open Matrix
open scoped Kronecker

namespace KTheory

section Blocks

variable (ι : Type*) {D δ κ μ : Type*} [Ring D] [Fintype ι] [DecidableEq ι]

/-- The row of units, in each block. -/
def blockRow (J : δ → κ → D) : Matrix ι ((ι × δ) × κ) D :=
  Matrix.of fun i x => if i = x.1.1 then J x.1.2 x.2 else 0

/-- The column of units, in each block. -/
def blockColumn (J : δ → κ → D) : Matrix ((ι × δ) × κ) ι D :=
  Matrix.of fun x i => if x.1.1 = i then J x.1.2 x.2 else 0

variable {ι} (J : δ → κ → D)

/-- The product of the column with a matrix. -/
theorem blockColumn_mul_apply (M : Matrix ι μ D) (x : (ι × δ) × κ) (y : μ) :
    (blockColumn ι J * M) x y = J x.1.2 x.2 * M x.1.1 y := by
  simp [blockColumn, Matrix.mul_apply]

/-- The product of a matrix with the row. -/
theorem mul_blockRow_apply (M : Matrix μ ι D) (y : μ) (x : (ι × δ) × κ) :
    (M * blockRow ι J) y x = M y x.1.1 * J x.1.2 x.2 := by
  simp [blockRow, Matrix.mul_apply]

variable [Fintype δ] [Fintype κ]

/-- The product of the row with a matrix. -/
theorem blockRow_mul_apply (M : Matrix ((ι × δ) × κ) μ D) (i : ι) (y : μ) :
    (blockRow ι J * M) i y = ∑ a, ∑ n, J a n * M ((i, a), n) y := by
  simp [blockRow, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_ite_irrel]

/-- The product of a matrix with the column. -/
theorem mul_blockColumn_apply (M : Matrix μ ((ι × δ) × κ) D) (y : μ) (i : ι) :
    (M * blockColumn ι J) y i = ∑ a, ∑ n, M y ((i, a), n) * J a n := by
  simp [blockColumn, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_ite_irrel]

end Blocks

variable {G : Type*} [Group G] {S B D : Type*} [Ring S] [Algebra ℂ S] [Semiring B]
  [Algebra ℂ B] [Ring D] [Algebra ℂ D] {α : G →* (S →ₐ[ℂ] S)} {β : G →* (B →ₐ[ℂ] B)}
  {γ : G →* (D →ₐ[ℂ] D)}
  {δ κ : Type*} [Fintype δ] [DecidableEq δ] [Fintype κ] [DecidableEq κ]

/-- Elements `J a n` and `J' a n` that are matrix units between an idempotent matrix `e` and
the basis vectors of a representation `W`. -/
structure IsLineUnits (β : G →* (B →ₐ[ℂ] B)) (W : G →* Matrix δ δ ℂ) (ρ : G →* Matrix κ κ ℂ)
    (e : Matrix κ κ B) (J J' : δ → κ → B) : Prop where
  /-- The products in one order are the entries of the idempotent. -/
  mul_eq : ∀ a b n m, J' a n * J b m = if a = b then e n m else 0
  /-- The idempotent is a right unit. -/
  mul_idem : ∀ a n, ∑ m, J a m * e m n = J a n
  /-- The idempotent is a left unit. -/
  idem_mul : ∀ a n, ∑ m, e n m * J' a m = J' a n
  /-- The group acts through the representations. -/
  map_right : ∀ g a n, β g (J a n) = ∑ b, ∑ m, (W g b a * ρ g m n) • J b m
  /-- The group acts through the representations. -/
  map_left : ∀ g a n, ∑ b, ∑ m, (W g a b * ρ g n m) • β g (J' b m) = J' a n

variable {W : G →* Matrix δ δ ℂ} {ρ : G →* Matrix κ κ ℂ} {e : Matrix κ κ B} {J J' : δ → κ → B}
  {l : S →ₐ[ℂ] D} {r : B →ₐ[ℂ] D}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row of units is an intertwiner. -/
theorem IsLineUnits.intertwines_blockRow (hJ : IsLineUnits β W ρ e J J')
    (hr : ∀ g b, r (β g b) = γ g (r b)) (θ : G →* Matrix ι ι ℂ) :
    Intertwines γ θ (tensorRep (tensorRep θ W) ρ) (blockRow ι fun a n => r (J a n)) := fun g => by
  have h : (blockRow ι fun a n => r (J a n)).map (γ g) =
      blockRow ι fun a n => γ g (r (J a n)) := by
    ext i x
    simp only [blockRow, Matrix.map_apply, Matrix.of_apply]
    split <;> simp
  rw [h]
  ext i x
  rw [mul_blockRow_apply, blockRow_mul_apply, ← hr, hJ.map_right]
  simp only [Matrix.map_apply, tensorRep_apply, kroneckerMap_apply, map_sum, map_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, mul_assoc]

/-- The column of units is an intertwiner. -/
theorem IsLineUnits.intertwines_blockColumn (hJ : IsLineUnits β W ρ e J J')
    (hr : ∀ g b, r (β g b) = γ g (r b)) (θ : G →* Matrix ι ι ℂ) :
    Intertwines γ (tensorRep (tensorRep θ W) ρ) θ (blockColumn ι fun a n => r (J' a n)) :=
  fun g => by
  have h : (blockColumn ι fun a n => r (J' a n)).map (γ g) =
      blockColumn ι fun a n => γ g (r (J' a n)) := by
    ext x i
    simp only [blockColumn, Matrix.map_apply, Matrix.of_apply]
    split <;> simp
  rw [h]
  ext x i
  rw [blockColumn_mul_apply, mul_blockColumn_apply, ← hJ.map_left g]
  simp only [Matrix.map_apply, tensorRep_apply, kroneckerMap_apply, map_sum, map_smul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
  rw [← Algebra.commutes (θ g x.1.1 i), ← Algebra.smul_def, ← Algebra.smul_def, smul_smul,
    mul_assoc, hr]

variable [TopologicalSpace G] {I : Type*} [NonUnitalNormedRing I] [NormedSpace ℂ I]
  [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] {ζ : AlgAction G I}

/-- **The product with the class of a trivial line.**  A map that takes an element `c` to the sum
of its coefficients times the units takes a class of rank zero to the product of the flattened
class and the class of the idempotent. -/
theorem IsLineUnits.map_eq_k0Product (hJ : IsLineUnits β W ρ e J J')
    (h : IsCommutingPair α β γ l r) {s : I →ₙₐ[ℂ] Matrix δ δ S}
    (hs : IsMatrixEquivariant ζ.unitAction α W (Unitization.lift s)) (hW : Continuous W)
    (hρ : Continuous ρ) (he : IsIdempotentElem e) (heq : Intertwines β ρ ρ e)
    {φ : Unitization ℂ I →ₐ[ℂ] D} (hφ : ∀ g x, φ (ζ.unitAction g x) = γ g (φ x))
    (hc : ∀ c : I, φ c = ∑ a, ∑ b, ∑ n, l (s c a b) * r (J a n * J' b n)) (y : ζ.k0) :
    equivariantK0.map φ hφ y =
      k0Product h (flattenHom hs hW y) (idemClass β ρ hρ e he heq) := by
  obtain ⟨n, θ, hθ, Q, hQ, hQq, rfl⟩ := AlgAction.exists_eq_relClass y
  have hee : ∀ n m, ∑ k, r (e n k) * r (e k m) = r (e n m) := fun n m => by
    rw [← congrFun (congrFun he.eq n) m, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_mul r _ _).symm
  have hvu : ∀ M : Matrix (Fin n × δ) (Fin n × δ) S,
      blockColumn _ (fun a n => r (J' a n)) * blockRow _ (fun a n => r (J a n)) *
        tensorMatrix l r M e = tensorMatrix l r M e := fun M => by
    ext x y
    rw [Matrix.mul_assoc, blockColumn_mul_apply, blockRow_mul_apply, Finset.mul_sum,
      Finset.sum_eq_single x.1.2, Finset.mul_sum, tensorMatrix_apply, ← hee, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [tensorMatrix_apply, ← mul_assoc, ← map_mul, hJ.mul_eq, if_pos rfl, ← mul_assoc,
        ← (h.commute _ _).eq, mul_assoc]
    · intro a _ ha
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [← mul_assoc, ← map_mul, hJ.mul_eq, if_neg ha.symm, map_zero, zero_mul]
    · simp
  -- the scalar part, in the target and flattened
  have hz : ∀ i j, φ (AlgAction.scalarPart Q i j) = algebraMap ℂ D (Q i j).fst := fun i j =>
    φ.commutes _
  have hzl : ∀ x y : Fin n × δ, flatten (Unitization.lift s) (AlgAction.scalarPart Q) x y =
      if x.2 = y.2 then algebraMap ℂ S (Q x.1 y.1).fst else 0 := fun x y => by
    rw [flatten_apply,
      show AlgAction.scalarPart Q x.1 y.1 = algebraMap ℂ _ (Q x.1 y.1).fst from rfl,
      AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  rw [AlgAction.coe_relClass, map_sub, map_sub, map_sub, AddMonoidHom.sub_apply, map_idemClass,
    map_idemClass, flattenHom_idemClass, flattenHom_idemClass, k0Product_idemClass,
    k0Product_idemClass]
  refine idemClass_sub_eq_of_compress (u := blockRow _ fun a n => r (J a n))
    (v := blockColumn _ fun a n => r (J' a n)) _ _ _ _ _ _ _ _ _ _
    (hJ.intertwines_blockRow h.equivariant_right θ)
    (hJ.intertwines_blockColumn h.equivariant_right θ)
    (hvu _) (hvu _) ?_ ?_ ?_
  · ext i x
    rw [mul_blockRow_apply, blockRow_mul_apply, Finset.sum_eq_single x.1.2, Matrix.map_apply, hz,
      ← hJ.mul_idem, map_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [tensorMatrix_apply, hzl, if_pos rfl, AlgHom.commutes, map_mul, Algebra.left_comm]
    · intro a _ ha
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [tensorMatrix_apply, hzl, if_neg ha, map_zero, zero_mul, mul_zero]
    · simp
  · ext x i
    rw [blockColumn_mul_apply, mul_blockColumn_apply, Finset.sum_eq_single x.1.2, Matrix.map_apply,
      hz, ← hJ.idem_mul, map_sum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [tensorMatrix_apply, hzl, if_pos rfl, AlgHom.commutes, map_mul, ← Algebra.commutes,
        mul_assoc]
    · intro a _ ha
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [tensorMatrix_apply, hzl, if_neg ha.symm, map_zero, zero_mul, zero_mul]
    · simp
  · ext i j
    have hQ' : φ (Q i j) = algebraMap ℂ D (Q i j).fst + φ (Q i j).snd := by
      conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq (Q i j), map_add]
      exact congrArg₂ (· + ·) (φ.commutes _) rfl
    have hT : ∀ a b m k, (tensorMatrix l r (flatten (Unitization.lift s) Q) e -
        tensorMatrix l r (flatten (Unitization.lift s) (AlgAction.scalarPart Q)) e)
          ((i, a), m) ((j, b), k) = l (s (Q i j).snd a b) * r (e m k) := fun a b m k => by
      rw [Matrix.sub_apply, tensorMatrix_apply, tensorMatrix_apply, hzl, ← sub_mul, ← map_sub]
      congr 2
      simp [Unitization.lift_apply, Matrix.algebraMap_matrix_apply]
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.map_apply, hz, hQ', hc, mul_blockColumn_apply,
      Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [blockRow_mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hT]
    rw [← hJ.mul_idem a m, Finset.sum_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc (r _), ← (h.commute _ _).eq, map_mul, map_mul]
    simp only [mul_assoc]

/-- **Two flattenings that compose to a compression.**  When the composite of two maps to
matrices takes an element to its multiples by the entries of a matrix of rank one, made of an
invariant vector and an invariant functional, the composite of the homomorphisms is the
identity on classes of rank zero. -/
theorem flattenHom_flattenHom {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
    {k : Unitization ℂ I →ₐ[ℂ] Matrix κ κ R} (hk : IsMatrixEquivariant ζ.unitAction σ ρ k)
    (hρ : Continuous ρ) {k' : R →ₐ[ℂ] Matrix δ δ (Unitization ℂ I)}
    (hk' : IsMatrixEquivariant σ ζ.unitAction W k') (hW : Continuous W) {u v : κ → δ → ℂ}
    (huv : ∑ n, ∑ a, v n a * u n a = 1)
    (hu : ∀ g n a, ∑ m, ∑ b, ρ g n m * W g a b * u m b = u n a)
    (hv : ∀ g n a, ∑ m, ∑ b, v m b * (ρ g m n * W g b a) = v n a)
    (hc : ∀ (c : I) n m a b, k' (k c n m) a b = (u n a * v m b) • (c : Unitization ℂ I))
    (x : ζ.k0) :
    flattenHom hk' hW (flattenHom hk hρ x) = x := by
  obtain ⟨n, θ, hθ, Q, hQ, hQq, rfl⟩ := AlgAction.exists_eq_relClass x
  let q : Matrix (Fin n) (Fin n) ℂ := Q.map (Unitization.fstHom ℂ I)
  have hq : AlgAction.scalarPart Q = q.map (algebraMap ℂ (Unitization ℂ I)) := rfl
  have hqk : flatten k' (flatten k (AlgAction.scalarPart Q)) =
      ((q ⊗ₖ (1 : Matrix κ κ ℂ)) ⊗ₖ (1 : Matrix δ δ ℂ)).map (algebraMap ℂ (Unitization ℂ I)) := by
    refine Matrix.ext fun x y => ?_
    rw [flatten_apply, flatten_apply, hq, Matrix.map_apply, AlgHom.commutes,
      Matrix.algebraMap_matrix_apply, Matrix.map_apply, kroneckerMap_apply, kroneckerMap_apply,
      Matrix.one_apply, Matrix.one_apply]
    by_cases h₁ : x.1.2 = y.1.2 <;> by_cases h₂ : x.2 = y.2 <;>
      simp [h₁, h₂, Matrix.algebraMap_matrix_apply]
  have hvu : blockRow (Fin n) v * blockColumn (Fin n) u = 1 := by
    ext i j
    simp only [blockRow_mul_apply, blockColumn, Matrix.of_apply, Matrix.one_apply]
    split <;> simp [huv]
  have hvu' : ∀ M : Matrix (Fin n) (Fin n) (Unitization ℂ I),
      (blockRow (Fin n) v).map (algebraMap ℂ (Unitization ℂ I)) *
        (blockColumn (Fin n) u).map (algebraMap ℂ (Unitization ℂ I)) * M = M := fun M => by
    rw [← Matrix.map_mul, hvu, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  rw [AlgAction.coe_relClass, map_sub, map_sub, flattenHom_idemClass, flattenHom_idemClass,
    flattenHom_idemClass, flattenHom_idemClass]
  refine idemClass_sub_eq_of_compress
    (u := (blockColumn _ u).map (algebraMap ℂ (Unitization ℂ I)))
    (v := (blockRow _ v).map (algebraMap ℂ (Unitization ℂ I))) _ _ _ _ _ _ _ _ _ _
    (intertwines_map_algebraMap fun g => ?_) (intertwines_map_algebraMap fun g => ?_)
    (hvu' _) (hvu' _) ?_ ?_ ?_
  · ext x i
    rw [mul_blockColumn_apply, blockColumn_mul_apply, ← hu g, Finset.sum_mul]
    simp only [tensorRep_apply, kroneckerMap_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => by ring
  · ext i x
    rw [blockRow_mul_apply, mul_blockRow_apply, ← hv g, Finset.mul_sum]
    simp only [tensorRep_apply, kroneckerMap_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [hqk, hq, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    ext x i
    rw [mul_blockColumn_apply, blockColumn_mul_apply]
    simp [kroneckerMap_apply, Matrix.one_apply, mul_comm]
  · rw [hqk, hq, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    ext i x
    rw [blockRow_mul_apply, mul_blockRow_apply]
    simp [kroneckerMap_apply, Matrix.one_apply, mul_comm]
  · have hU : (blockColumn (Fin n) u).map (algebraMap ℂ (Unitization ℂ I)) =
        blockColumn _ fun n a => algebraMap ℂ (Unitization ℂ I) (u n a) := by
      refine Matrix.ext fun x i => ?_
      simp only [blockColumn, Matrix.map_apply, Matrix.of_apply]
      split <;> simp
    have hV : (blockRow (Fin n) v).map (algebraMap ℂ (Unitization ℂ I)) =
        blockRow _ fun n a => algebraMap ℂ (Unitization ℂ I) (v n a) := by
      refine Matrix.ext fun i x => ?_
      simp only [blockRow, Matrix.map_apply, Matrix.of_apply]
      split <;> simp
    refine Matrix.ext fun x y => ?_
    obtain ⟨c, hQ'⟩ : ∃ c : I, Q x.1.1 y.1.1 = AlgAction.scalarPart Q x.1.1 y.1.1 + c :=
      ⟨_, (Unitization.inl_fst_add_inr_snd_eq _).symm⟩
    rw [hU, hV, Matrix.add_apply, mul_blockRow_apply, blockColumn_mul_apply, Matrix.sub_apply,
      ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, flatten_apply,
      flatten_apply, flatten_apply, flatten_apply, hQ', add_sub_cancel_left, map_add,
      Matrix.add_apply, map_add, Matrix.add_apply, hc, mul_comm (v _ _)]

end KTheory
