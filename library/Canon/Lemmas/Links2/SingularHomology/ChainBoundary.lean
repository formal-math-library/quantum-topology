/-
The boundary of a singular simplex in the singular chain complex over a commutative ring.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver

/-!
# The boundary of a singular simplex

## Main results

* `Published2.SingularHomology.d_single`: the boundary of a multiple of a simplex is the alternating
  sum of the same multiples of its faces.
* `Published2.SingularHomology.d_single_one`: the boundary of a `1`-simplex.
-/

universe u v

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory Simplicial AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The boundary of `r • σ` is the alternating sum of the faces of `σ`, times `r`. -/
theorem d_single {q : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q + 1⦌) (r : R) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (q + 1) q).hom
        (Finsupp.single σ r) =
      ∑ m : Fin (q + 2), Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ m σ)
        ((-1 : R) ^ (m : ℕ) * r) := by
  have h : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (q + 1) q =
      AlternatingFaceMapComplex.objD
        (TopCat.toSSet.obj (TopCat.of X) ⋙ TopCat.freeModuleFunctor R) q :=
    ChainComplex.of_d
      (fun n => (TopCat.toSSet.obj (TopCat.of X) ⋙ TopCat.freeModuleFunctor R) _⦋n⦌)
      (AlternatingFaceMapComplex.objD
        (TopCat.toSSet.obj (TopCat.of X) ⋙ TopCat.freeModuleFunctor R)) q
  rw [h]
  change (AlternatingFaceMapComplex.objD
    (TopCat.toSSet.obj (TopCat.of X) ⋙ TopCat.freeModuleFunctor R) q).hom
      (Finsupp.single σ r) = _
  rw [AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [ModuleCat.hom_zsmul]
  change (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain R R _ (Finsupp.single σ r) = _
  simp [Finsupp.smul_single, SimplicialObject.δ]

/-- The boundary of a singular `1`-simplex is its end minus its start. -/
theorem d_single_one (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d 1 0).hom
        (Finsupp.single σ (1 : R)) =
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) 1 -
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) 1 := by
  refine (d_single R σ 1).trans ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.mod_succ, pow_one, mul_one,
    Finsupp.single_neg]
  exact (sub_eq_add_neg _ _).symm

end Published2.SingularHomology

end
