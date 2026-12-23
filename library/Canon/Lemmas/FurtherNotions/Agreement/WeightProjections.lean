import Canon.Lemmas.FurtherNotions.Agreement.TensorSum
import Canon.Lemmas.FurtherNotions.RMatrixBraiding.CartanPart

/-!
# The Cartan part of the universal R-matrix as a sum of projections

Let `P x` and `Q y` be the projections of two modules of finite dimension of a quantum group onto
their weight spaces, along the sums of the others. The Cartan part of the universal R-matrix is the
sum `∑ q ^ (x, y) P x ⊗ Q y` over the pairs of weights.

## Main results

* `FurtherNotions.isCompl_vectors`: a weight space and the sum of the others are complementary.
* `FurtherNotions.finsum_smul_map_eq_cartanPart`: the sum over the pairs of weights.
-/

open scoped TensorProduct

namespace FurtherNotions

open QuantumGroup RMatrixBraiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]

/-- In a module that is the direct sum of its weight spaces a weight space and the sum of the others
are complementary. -/
theorem isCompl_vectors (hV : DirectSum.IsInternal (vectors C s V)) (x : I → ℤ) :
    IsCompl (vectors C s V x) (⨆ y : {y // y ≠ x}, vectors C s V y) := by
  rw [iSup_subtype]
  refine ⟨hV.submodule_iSupIndep x, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  rw [← hV.submodule_iSup_eq_top]
  refine iSup_le fun y => ?_
  by_cases h : y = x
  · exact h ▸ le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le y h le_rfl)

section projection

variable (hV : DirectSum.IsInternal (vectors C s V)) {P : (I → ℤ) → Module.End k V}
  (hP : ∀ x, P x = (vectors C s V x).projection _ (isCompl_vectors hV x))

include hP

/-- The projection onto a weight space fixes its vectors. -/
theorem projection_vectors_apply_self {x : I → ℤ} {v : V} (hv : v ∈ vectors C s V x) :
    P x v = v := by
  rw [hP]
  exact Submodule.projection_apply_of_mem_left _ hv

/-- The projection onto a weight space kills the vectors of every other weight. -/
theorem projection_vectors_apply_of_ne {x y : I → ℤ} (h : y ≠ x) {v : V}
    (hv : v ∈ vectors C s V y) : P x v = 0 := by
  rw [hP]
  exact (Submodule.projection_apply_eq_zero_iff _).2 (Submodule.mem_iSup_of_mem ⟨y, h⟩ hv)

/-- A module of finite dimension has finitely many weights. -/
theorem finite_support_projection_vectors [FiniteDimensional k V] :
    (Function.support P).Finite := by
  refine (Submodule.finite_ne_bot_of_iSupIndep hV.submodule_iSupIndep).subset fun x hx h => hx ?_
  rw [hP, ← LinearMap.range_eq_bot, Submodule.range_projection, h]

/-- The sum `∑ q ^ (x, y) P x ⊗ Q y` is the Cartan part of the universal R-matrix. -/
theorem finsum_smul_map_eq_cartanPart [FiniteDimensional k V] {W : Type*} [AddCommGroup W]
    [Module k W] [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W] [FiniteDimensional k W]
    (hW : DirectSum.IsInternal (vectors C s W)) {Q : (I → ℤ) → Module.End k W}
    (hQ : ∀ y, Q y = (vectors C s W y).projection _ (isCompl_vectors hW y)) :
    ∑ᶠ p : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm p.1 p.2 : kˣ) : k) •
        TensorProduct.map (P p.1) (Q p.2) = cartanPart hV hW :=
  hV.tensor_ext hW fun x y v hv w hw => by
    rw [finsum_smul_map_tmul (finite_support_projection_vectors hV hP)
      (finite_support_projection_vectors hW hQ) _ (projection_vectors_apply_self hV hP hv)
      (fun x' h => projection_vectors_apply_of_ne hV hP h.symm hv)
      (projection_vectors_apply_self hW hQ hw)
      fun y' h => projection_vectors_apply_of_ne hW hQ h.symm hw, cartanPart_tmul hV hW hv hw]

end projection

end FurtherNotions
