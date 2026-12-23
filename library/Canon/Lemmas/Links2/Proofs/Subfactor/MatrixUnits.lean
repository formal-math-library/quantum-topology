/-
A von Neumann algebra with matrix units as matrices over the relative commutant.
-/
import Canon.Published2.MatrixUnits
import Canon.Subfactor.Witnesses.JonesTowerAmplification

/-!
# Matrices over the relative commutant of matrix units

Let a von Neumann algebra `M` contain a system of matrix units. The proofs identify `M` with a
tensor product of matrices and the relative commutant of the units,
`Subfactor.JonesAmplification.unitsEquiv`. The matrix of an element is the one of the official
isomorphism `Published2.IsMatrixUnits.matrixEquiv`, which has its entries in the same commutant.

## Main results

* `Published2.Links.MatrixUnits.isMatrixUnits`: the units in the algebra `M`.
* `Published2.Links.MatrixUnits.commutantEquiv`: the two relative commutants.
* `Published2.Links.MatrixUnits.coe_unitsEquiv`: the isomorphisms.
-/

noncomputable section

open scoped TensorProduct
open Subfactor.JonesAmplification MatrixAmplification TensorTower

namespace Published2.Links.MatrixUnits

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra K} {n : ℕ} {u : Fin n → Fin n → K →L[ℂ] K}
  (hu : MatrixAmplification.IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)

include hu in
/-- Matrix units in `M` form an official system of matrix units of its star algebra. -/
theorem isMatrixUnits :
    Published2.IsMatrixUnits fun i j ↦ (⟨u i j, hM i j⟩ : M.toStarSubalgebra) where
  mul_eq i j k := Subtype.ext (hu.mul_same i j k)
  mul_eq_zero i j k l h := Subtype.ext ((hu.1 i j k l).trans (if_neg h))
  sum_eq_one := Subtype.ext ((AddSubmonoidClass.coe_finsetSum _ _).trans hu.2.1)
  star_eq i j := Subtype.ext (hu.2.2 i j)

/-- **The relative commutant** of the units in the proofs is the official one. -/
def commutantEquiv :
    StarSubalgebra.centralizer ℂ
        (Set.range fun p : Fin n × Fin n ↦ (⟨u p.1 p.2, hM p.1 p.2⟩ : M.toStarSubalgebra)) ≃⋆ₐ[ℂ]
      (unitsCommutant M u).toStarSubalgebra where
  toFun c := ⟨c.1.1, (mem_unitsCommutant_iff hu).2 ⟨c.1.2, fun i j ↦ congrArg Subtype.val
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 c.2 _ ⟨(i, j), rfl⟩).1⟩⟩
  invFun d := ⟨⟨d.1, ((mem_unitsCommutant_iff hu).1 d.2).1⟩, by
    have h := ((mem_unitsCommutant_iff hu).1 d.2).2
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨p, rfl⟩
    refine ⟨Subtype.ext (h p.1 p.2), Subtype.ext ?_⟩
    exact (congrArg (· * d.1) (hu.2.2 p.1 p.2)).trans
      ((h p.2 p.1).trans (congrArg (d.1 * ·) (hu.2.2 p.1 p.2).symm))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

/-- **The matrix of an element** over the relative commutant is the official one. -/
theorem coe_unitsEquiv {τ : (K →L[ℂ] K) → ℂ} [NeZero n] (hτ : (unitsCommutant M u).IsTrace τ)
    (x : M.toStarSubalgebra) :
    (unitsEquiv (n := n) hu hM hτ x : TensorTower n ⊗[ℂ] (unitsCommutant M u).toStarSubalgebra) =
      ∑ i, ∑ j, siteUnit 0 i j ⊗ₜ[ℂ]
        commutantEquiv hu hM ((isMatrixUnits hu hM).matrixEquiv ℂ x i j) := by
  rw [Subfactor.JonesAmplification.coe_unitsEquiv, unitsHom_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ (Subtype.ext ?_)
  exact (map_sum M.toStarSubalgebra.subtype
    (fun k ↦ (⟨u k i, hM k i⟩ * x * ⟨u j k, hM j k⟩ : M.toStarSubalgebra)) Finset.univ).symm

end Published2.Links.MatrixUnits

end
