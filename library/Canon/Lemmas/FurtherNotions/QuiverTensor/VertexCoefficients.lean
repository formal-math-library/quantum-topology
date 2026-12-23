/-
The coefficients of the vector representations of a product of general linear groups.
-/
import Canon.Lemmas.FurtherNotions.QuiverTensor.VertexProjection
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction

/-!
# The coefficients of the vector representations of `∏ GL_(d v)`

The quantum group of the product acts on `ℂ ^ (d v)` through its factor at `v`.  For different
vertices the tensor product of two of these representations is the same in both orders, so the
coefficients of all of them are exchanged by the R-matrices of the quiver algebras.

* `FurtherNotions.QuiverTensor.rowRep d q v`, `FurtherNotions.QuiverTensor.colRep d q v`: the vector
  representation of the factor at `v` and its dual.
* `FurtherNotions.QuiverTensor.isExchangeFamily_rowRep`: the exchange of their coefficients.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius TensorProduct
open FurtherProofs.QuiverAzumaya
open scoped Coalgebra

namespace FurtherNotions.QuiverTensor

section Swap

variable {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- A map out of the quantum group kills the generators of the simple root `i`. -/
structure IsKilled (f : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] A) (i : I) : Prop where
  E : ∀ n, f (RestrictedUq.E G.latticeDatum ℂ q i n) = if n = 0 then 1 else 0
  F : ∀ n, f (RestrictedUq.F G.latticeDatum ℂ q i n) = if n = 0 then 1 else 0
  K : f (RestrictedUq.K G.latticeDatum ℂ q (G.latticeDatum.root i)) = 1

/-- The inverse of the torus element of a killed simple root goes to one. -/
theorem IsKilled.K_neg {f : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] A} {i : I} (h : IsKilled f i) :
    f (RestrictedUq.K G.latticeDatum ℂ q (-G.latticeDatum.root i)) = 1 := by
  have e := congrArg f (RestrictedUq.K_mul_K G.latticeDatum ℂ q (G.latticeDatum.root i)
    (-G.latticeDatum.root i))
  rwa [add_neg_cancel, RestrictedUq.K_zero, map_one, map_mul, h.K, one_mul] at e

/-- The coproduct of a divided power of a killed simple root. -/
theorem IsKilled.map_comul_E {f : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] A} {i : I}
    (h : IsKilled f i) (g : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] B) (n : ℕ) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (RestrictedUq.E G.latticeDatum ℂ q i n)) =
        1 ⊗ₜ g (RestrictedUq.E _ ℂ q i n) ∧
      Algebra.TensorProduct.map g f (Coalgebra.comul (RestrictedUq.E G.latticeDatum ℂ q i n)) =
        g (RestrictedUq.E _ ℂ q i n) ⊗ₜ 1 := by
  simp only [RestrictedUq.comul_E, map_sum, map_smul, Algebra.TensorProduct.map_tmul, map_mul,
    map_pow, h.E, h.K]
  constructor
  · rw [Finset.sum_eq_single 0] <;> simp +contextual
  · rw [Finset.sum_eq_single n]
    · simp
    · intro s hs hsn
      rw [if_neg (by have := Finset.mem_range.1 hs; omega)]
      simp
    · simp

/-- The coproduct of a divided power of a killed simple root. -/
theorem IsKilled.map_comul_F {f : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] A} {i : I}
    (h : IsKilled f i) (g : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] B) (n : ℕ) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (RestrictedUq.F G.latticeDatum ℂ q i n)) =
        1 ⊗ₜ g (RestrictedUq.F _ ℂ q i n) ∧
      Algebra.TensorProduct.map g f (Coalgebra.comul (RestrictedUq.F G.latticeDatum ℂ q i n)) =
        g (RestrictedUq.F _ ℂ q i n) ⊗ₜ 1 := by
  simp only [RestrictedUq.comul_F, map_sum, map_smul, Algebra.TensorProduct.map_tmul, map_mul,
    map_pow, h.F, h.K_neg]
  constructor
  · rw [Finset.sum_eq_single 0] <;> simp +contextual
  · rw [Finset.sum_eq_single n]
    · simp
    · intro s hs hsn
      rw [if_neg (by have := Finset.mem_range.1 hs; omega)]
      simp
    · simp

/-- Two maps that kill complementary simple roots commute in the convolution algebra. -/
theorem map_comp_comul_swap {f : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] A}
    {g : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] B} (h : ∀ i, IsKilled f i ∨ IsKilled g i) :
    (Algebra.TensorProduct.map f g).comp (Bialgebra.comulAlgHom ℂ _) =
      (Algebra.TensorProduct.comm ℂ B A).toAlgHom.comp
        ((Algebra.TensorProduct.map g f).comp (Bialgebra.comulAlgHom ℂ _)) := by
  refine RestrictedUq.algHom_ext _ _ _ (fun i n => ?_) (fun i n => ?_) fun μ => by simp
  · rcases h i with h | h
    · simp [h.map_comul_E]
    · simp [h.map_comul_E]
  · rcases h i with h | h
    · simp [h.map_comul_F]
    · simp [h.map_comul_F]

/-- The tensor products in the two orders of two representations that kill complementary simple
roots. -/
theorem kronRep_swap {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Matrix m m ℂ}
    {σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Matrix n n ℂ}
    (h : ∀ i, IsKilled ρ i ∨ IsKilled σ i) (u : RestrictedUq G.latticeDatum ℂ q) (x y : m × n) :
    kronRep ρ σ u x y = kronRep σ ρ u x.swap y.swap := by
  have key : ∀ t : Matrix n n ℂ ⊗[ℂ] Matrix m m ℂ,
      kroneckerAlgEquiv m n ℂ (Algebra.TensorProduct.comm ℂ _ _ t) x y =
        kroneckerAlgEquiv n m ℂ t x.swap y.swap := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Matrix.add_apply, ha, hb]
    | tmul a b => simp [kroneckerAlgEquiv_apply, mul_comm]
  exact (congrArg (fun t => kroneckerAlgEquiv m n ℂ t x y)
    (DFunLike.congr_fun (map_comp_comul_swap h) u)).trans (key _)

end Swap

/-- The products of the coefficients of two representations are those of their tensor product. -/
theorem rowCoeff_mul_rowCoeff_apply {H A m n : Type*} [Ring H] [Bialgebra ℂ H] [Ring A]
    [Algebra ℂ A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : H →ₐ[ℂ] Matrix m m ℂ) (σ : H →ₐ[ℂ] Matrix n n ℂ) (i j : m) (a b : n) (h : H) :
    (rowCoeff A ρ i j * rowCoeff A σ a b).ofConv h = kronRep ρ σ h (j, b) (i, a) • (1 : A) := by
  rw [rowCoeff_apply, rowCoeff_apply, formHom_mul_apply]
  simp [smul_smul, ← Finset.sum_smul, Matrix.sum_apply,
    kronRep_of_comul ρ σ _ _ _ (ℛ ℂ h).eq.symm]

section Vertices

variable {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) (q : ℂˣ) (v : V)

/-- Lusztig's quantum group of `∏ GL_(d v)`. -/
abbrev ProductUq : Type _ := RestrictedUq (vertexDatum d).latticeDatum ℂ q

/-- The vector representation of the factor at `v`. -/
def rowRep : ProductUq d q →ₐ[ℂ] Matrix (Fin (d v)) (Fin (d v)) ℂ :=
  (vectorRep (d v) q).comp (vertexHom d v q : ProductUq d q →ₐ[ℂ] VertexUq d q v)

/-- The dual of the vector representation of the factor at `v`. -/
def colRep : ProductUq d q →ₐ[ℂ] Matrix (Fin (d v)) (Fin (d v)) ℂ :=
  (dualVectorRep (d v) q).comp (vertexHom d v q : ProductUq d q →ₐ[ℂ] VertexUq d q v)

variable {d q v}

/-- The factor at `v` kills the simple roots of the other vertices. -/
theorem isKilled_vertexHom {p : Σ v, Fin (d v - 1)} (h : p.1 ≠ v) {A : Type*} [Ring A] [Algebra ℂ A]
    (f : VertexUq d q v →ₐ[ℂ] A) :
    IsKilled (f.comp (vertexHom d v q : ProductUq d q →ₐ[ℂ] VertexUq d q v)) p where
  E n := by
    refine (congrArg f (vertexHom_E_of_ne d q h n)).trans ?_
    split_ifs <;> simp
  F n := by
    refine (congrArg f (vertexHom_F_of_ne d q h n)).trans ?_
    split_ifs <;> simp
  K := by
    refine (congrArg f ((vertexHom_K d v q _).trans ?_)).trans (map_one f)
    rw [show ((vertexDatum d).latticeDatum.root p).comp (vertexWeights d v) = 0 from
      (vertexProjection d v).root_eq_zero (vertexIndex_eq_none.2 h), RestrictedUq.K_zero]

/-- A tensor product of the representations comes from the factor at the vertex. -/
theorem kronRep_rowRep_colRep (u : ProductUq d q) : kronRep (rowRep d q v) (colRep d q v) u =
    kronRep (vectorRep (d v) q) (dualVectorRep (d v) q) (vertexHom d v q u) :=
  (kronRep_apply_map (vertexHom d v q) (fun _ => rfl) (fun _ => rfl) u).symm

/-- A tensor product of the representations comes from the factor at the vertex. -/
theorem kronRep_colRep_rowRep (u : ProductUq d q) : kronRep (colRep d q v) (rowRep d q v) u =
    kronRep (dualVectorRep (d v) q) (vectorRep (d v) q) (vertexHom d v q u) :=
  (kronRep_apply_map (vertexHom d v q) (fun _ => rfl) (fun _ => rfl) u).symm

/-- A tensor product of the representations comes from the factor at the vertex. -/
theorem kronRep_rowRep_self (u : ProductUq d q) : kronRep (rowRep d q v) (rowRep d q v) u =
    kronRep (vectorRep (d v) q) (vectorRep (d v) q) (vertexHom d v q u) :=
  (kronRep_apply_map (vertexHom d v q) (fun _ => rfl) (fun _ => rfl) u).symm

variable (d q) in
/-- The coefficients of the vector representations of all vertices are exchanged. -/
theorem isExchangeFamily_rowRep (A : Type*) [Ring A] [Algebra ℂ A] :
    IsExchangeFamily d q (fun v => rowCoeff A (rowRep d q v))
      (fun v => colCoeff A (colRep d q v)) where
  mul_inv v := by
    refine rowCoeff_mul_colCoeff _ _ fun h i j => ?_
    rw [kronRep_rowRep_colRep]
    have := congrFun ((isExchangePair_vectorRep (n := d v) q).pairing (vertexHom d v q h)) (i, j)
    rw [CoalgHomClass.counit_comp_apply] at this
    simpa [vecMul, dotProduct, Fintype.sum_prod_type, pairVec] using this
  inv_mul v := by
    refine colCoeff_mul_rowCoeff _ _ fun h i j => ?_
    rw [kronRep_colRep_rowRep]
    have := congrFun ((isExchangePair_vectorRep (n := d v) q).copairing (vertexHom d v q h)) (i, j)
    rw [CoalgHomClass.counit_comp_apply] at this
    simpa [mulVec, dotProduct, Fintype.sum_prod_type, pairVec] using this
  exch_eq u v := by
    by_cases huv : u = v
    · subst huv
      rw [vertexRMatrix_self]
      refine rowCoeff_exchange _ _ fun h => ?_
      rw [kronRep_rowRep_self]
      exact (isExchangePair_vectorRep (n := d u) q).intertwines _
    · rw [vertexRMatrix_ne q d huv, Matrix.one_mul, Matrix.mul_one]
      refine leg_comm _ _ fun i j a b => WithConv.ext (LinearMap.ext fun h => ?_)
      rw [rowCoeff_mul_rowCoeff_apply, rowCoeff_mul_rowCoeff_apply, kronRep_swap fun p => ?_]
      · rfl
      by_cases hp : p.1 = u
      · exact Or.inr (isKilled_vertexHom (hp ▸ huv) _)
      · exact Or.inl (isKilled_vertexHom hp _)

end Vertices

end FurtherNotions.QuiverTensor

end
