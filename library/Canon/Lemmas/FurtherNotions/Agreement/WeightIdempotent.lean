import Canon.Lemmas.FurtherNotions.Agreement.WeightProjections
import Canon.FurtherNotions.Agreement.RMatrixBraiding

/-!
# The projections onto the weight spaces in the formula for the universal R-matrix

## Main results

* `FurtherNotions.weightIdempotent_apply_self`, `FurtherNotions.weightIdempotent_apply_of_ne`: in a module
  that is the direct sum of its weight spaces, the operator `1_x` fixes the vectors of weight `x`
  and kills the vectors of every other weight.
* `FurtherNotions.finsum_weightIdempotent`: the factor `∑ q ^ (x, y) 1_x ⊗ 1_y` of the universal
  R-matrix is its Cartan part.
-/

open scoped TensorProduct

namespace FurtherNotions

open QuantumGroup RMatrixBraiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]

/-- The operator `1_x` as a projection. -/
theorem weightIdempotent_eq (hV : DirectSum.IsInternal (vectors C s V)) (x : I → ℤ) :
    weightIdempotent C s V x = (vectors C s V x).projection _ (isCompl_vectors hV x) :=
  dif_pos _

/-- The operator `1_x` fixes the vectors of weight `x`. -/
theorem weightIdempotent_apply_self (hV : DirectSum.IsInternal (vectors C s V)) {x : I → ℤ} {v : V}
    (hv : v ∈ vectors C s V x) : weightIdempotent C s V x v = v :=
  projection_vectors_apply_self hV (weightIdempotent_eq hV) hv

/-- The operator `1_x` kills the vectors of every other weight. -/
theorem weightIdempotent_apply_of_ne (hV : DirectSum.IsInternal (vectors C s V)) {x y : I → ℤ}
    (h : y ≠ x) {v : V} (hv : v ∈ vectors C s V y) : weightIdempotent C s V x v = 0 :=
  projection_vectors_apply_of_ne hV (weightIdempotent_eq hV) h hv

/-- The factor `∑ q ^ (x, y) 1_x ⊗ 1_y` of the universal R-matrix is its Cartan part. -/
theorem finsum_weightIdempotent [FiniteDimensional k V] {W : Type*} [AddCommGroup W] [Module k W]
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W] [FiniteDimensional k W]
    (hV : DirectSum.IsInternal (vectors C s V)) (hW : DirectSum.IsInternal (vectors C s W)) :
    ∑ᶠ p : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm p.1 p.2 : kˣ) : k) •
        TensorProduct.map (weightIdempotent C s V p.1) (weightIdempotent C s W p.2) =
      cartanPart hV hW :=
  finsum_smul_map_eq_cartanPart hV (weightIdempotent_eq hV) hW (weightIdempotent_eq hW)

end FurtherNotions
