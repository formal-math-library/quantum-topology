/-
Evaluation of real cocycles on integral homology and the Kronecker pairing.
-/
import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.Lemmas.Manifold.UnitCap
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Evaluation of cocycles and the Kronecker pairing

The proofs on surfaces evaluate a real singular `1`-cocycle on integral cycles, which gives a
homomorphism `H₁(X; ℤ) → ℝ`. Officially the class of the cocycle gives a linear functional on
`H₁(X; ℝ)`, by the Kronecker pairing. The homomorphism is the functional after the change of
coefficients `H₁(X; ℤ) → H₁(X; ℝ)`.

## Main definitions

* `KroneckerOne.intChainMap`: the two forms of the integral singular chain complex.

## Main results

* `KroneckerOne.cocycleHomₗ_eq_kronecker`: the two evaluations of a cocycle.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

namespace Published3.Links.KroneckerOne

variable {X : Type} [TopologicalSpace X]

/-- The chain map which identifies the two forms of the integral singular chain complex. -/
noncomputable def intChainMap (X : Type) [TopologicalSpace X] :
    singularChainComplexB ℤ X ⟶ Canon.singularChainComplex X :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map intCoeffIso.hom).app (TopCat.of X)

/-- The identification of the chain complexes keeps the chain of a singular simplex. -/
theorem intChainMap_ofSimplex {n : ℕ} (σ : Canon.SingularSimplex X n) :
    ((intChainMap X).f n).hom (singularChainComplexB.ofSimplex ℤ n σ) = σ.toChain := by
  have h : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) ≫ (intChainMap X).f n =
      intCoeffIso.hom ≫ (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) := by
    dsimp only [intChainMap, singularChainComplexFunctor]
    simp only [SSet.ιChainComplex]
    exact Limits.ι_colimMap _ _
  exact congrArg (fun f => f.hom (ULift.up (1 : ℤ))) h

/-- A real cochain takes the same value on an integral chain in its two forms. -/
theorem evalChain_intChainMap {n : ℕ} (φ : singularCochain X ℝ n)
    (x : (singularChainComplexB ℤ X).X n) :
    Canon.evalChain (otherCochain φ) (((intChainMap X).f n).hom x) =
      singularChainEval ℝ n φ (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) X n x) := by
  refine DFunLike.congr_fun (singularChainComplexB.addMonoidHom_ext
    (f := (Canon.evalChain (otherCochain φ)).comp ((intChainMap X).f n).hom.toAddMonoidHom)
    (g := (singularChainEval ℝ n φ).toAddMonoidHom.comp
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) X n)) fun r s => ?_) x
  have hR : singularChainEval ℝ n φ (singularChainComplexB.ofSimplex ℝ n s) =
      otherCochain φ s := by
    rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain]
    exact singularChainEval_singularSimplexChain ℝ φ _
  have hL := (LinearMap.map_smul ((intChainMap X).f n).hom r
    (singularChainComplexB.ofSimplex ℤ n s)).trans (int_smul_eq_zsmul _ r _)
  rw [intChainMap_ofSimplex] at hL
  refine (congrArg (Canon.evalChain (otherCochain φ)) hL).trans ?_
  refine (map_zsmul (Canon.evalChain (otherCochain φ)) r _).trans ?_
  rw [Canon.evalChain_toChain, AddMonoidHom.comp_apply, singularChainComplexB.changeCoeff_smul,
    singularChainComplexB.changeCoeff_ofSimplex, LinearMap.toAddMonoidHom_coe, map_smul, hR,
    zsmul_eq_mul]
  rfl

/-- The isomorphism of integral homology on the class of a cycle. -/
theorem otherHomologyEquiv_cycleClass {n : ℕ} (x : (singularChainComplexB ℤ X).X (n + 1))
    (hx : IsCycle ℤ (singularChainComplexB ℤ X) (n + 1) x) :
    ∃ h, otherHomologyEquiv (n + 1) X (cycleClass ℤ (singularChainComplexB ℤ X) (n + 1) x) =
      Canon.cycleClass X n ⟨((intChainMap X).f (n + 1)).hom x, h⟩ := by
  have h : ((intChainMap X).f (n + 1)).hom x ∈ Canon.singularCycles X n :=
    (isCycle_succ_iff ℤ n _).1 (isCycle_map ℤ (intChainMap X) (n + 1) x hx)
  refine ⟨h, (homologyMap_cycleClass ℤ (intChainMap X) (n + 1) x hx).trans ?_⟩
  rw [cycleClass_of_isCycle ℤ _ _ (isCycle_map ℤ (intChainMap X) (n + 1) x hx)]
  refine congrArg ((Canon.singularChainComplex X).homologyπ (n + 1)).hom
    (Canon.iCycles_injective ?_)
  exact (iCycles_moduleCatCyclesIso_inv ℤ (n + 1) _ _).trans
    (Canon.iCycles_toComplexCycle ⟨_, h⟩).symm

/-- **Evaluation of cocycles is the Kronecker pairing.** For a real singular `1`-cocycle `φ` of a
space and an integral homology class `a`, the value at `a` of the homomorphism of `φ` used in the
proofs is the Kronecker pairing of the class of `φ` with the image of `a` in real homology. -/
theorem cocycleHomₗ_eq_kronecker (φ : singularCocyclesB ℝ X ℝ 1) (a : singularHomology ℤ 1 X) :
    cocycleHomₗ X φ (otherHomologyEquiv 1 X a) =
      singularCohomologyB.kronecker ℝ X ℝ 1 (Submodule.Quotient.mk φ)
        (homologyChangeCoeff (Int.castRingHom ℝ) X 1 a) := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 1 a
  obtain ⟨h, hcl⟩ := otherHomologyEquiv_cycleClass x hx
  rw [homologyChangeCoeff_cycleClass _ x hx, singularCohomologyB.kronecker_mk_cycleClass ℝ φ _
    (hx.map_addMonoidHom _ fun _ x => singularChainComplexB.changeCoeff_d _ x), hcl,
    ← evalChain_intChainMap]
  exact cocycleHom_cycleClass φ _

end Published3.Links.KroneckerOne
