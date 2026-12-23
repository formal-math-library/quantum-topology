import Canon.Lemmas.FurtherNotions.Agreement.WeightIdempotent
import Canon.Lemmas.FurtherNotions.RMatrixOperator.Braiding
import Canon.Lemmas.FurtherNotions.RMatrixOperator.ProductFormula

/-!
# The braiding given by properties is the flip after the universal R-matrix

`QuantumGroup.IsRMatrixBraiding` describes the braiding of two modules of a quantum group through
its properties, `FurtherNotions.rMatrixBraiding` is the flip after the universal R-matrix, which a
formula gives. For modules of finite dimension and type 1 the two agree.

## Main results

* `FurtherNotions.universalRMatrix_eq`: the formula for the universal R-matrix gives the operator
  `R₀ Θ` that carries the coproduct to the opposite one.
* `FurtherNotions.isRMatrixBraiding_iff_eq_rMatrixBraiding`: the agreement.
-/

open scoped TensorProduct

namespace FurtherNotions

open QuantumGroup RMatrixBraiding RMatrixOperator

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  (w : {w : List I // C.IsLongestWord w}) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)

include hs

/-- The formula for the universal R-matrix gives the operator `R₀ Θ`. -/
theorem universalRMatrix_eq
    (hV : Submodule.span (Uq k (s ^ C.index) (RootDatum.rootLattice C)) {v : V |
      (∃ x, v ∈ vectors C s V x) ∧
        ∀ i, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • v = 0} = ⊤)
    (hW : DirectSum.IsInternal (vectors C s W)) :
    universalRMatrix C s V W w = rMatrix w.2.isFiniteType hV hs hW := by
  have hV' := iSup_weightSpace_eq_top hV
  have hpow := action_posRootVector_pow_finrank w.2 hs hV'
  rw [universalRMatrix, rMatrix, finsum_weightIdempotent
    (isInternal_vectors (C.index_ne_zero w.2.isFiniteType) hs hV') hW,
    rootOperator_eq_prod _ _ _ w.2 hpow]
  congr 3
  funext r
  dsimp only
  rw [finsum_smul_map_eq_sum (N := Module.finrank k V)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [thetaCoeff_eq]
    rfl
  · intro n hn
    change action C s V _ = 0
    rw [← Nat.add_sub_of_le hn, pow_add, map_mul, hpow r, zero_mul]

/-- **Agreement**: for modules of finite dimension and type 1 a linear map has the properties of the
braiding given by the universal R-matrix exactly when it is the flip after the universal
R-matrix. -/
theorem isRMatrixBraiding_iff_eq_rMatrixBraiding (h2 : (2 : k) ≠ 0)
    (hV : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) V)
    (hW : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) W) {c : V ⊗[k] W →ₗ[k] W ⊗[k] V} :
    IsRMatrixBraiding C s c ↔ c = rMatrixBraiding C s V W w := by
  have hV' := span_singular_eq_top h2 w.2.isFiniteType hs hV
  have hW' := isInternal_vectors (C.index_ne_zero w.2.isFiniteType) hs
    (iSup_vectors_eq_top_iff.2 hW)
  rw [isRMatrixBraiding_iff w.2.isFiniteType hs hV' hW', rMatrixBraiding,
    universalRMatrix_eq w hs hV' hW']

end FurtherNotions
