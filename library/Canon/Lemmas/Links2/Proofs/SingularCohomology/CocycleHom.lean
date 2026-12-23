/-
The homomorphism of a real 1-cocycle on first homology is its Kronecker pairing.
-/
import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.Lemmas.Manifold.UnitCap

/-!
# The homomorphism of a real 1-cocycle on first homology is its Kronecker pairing

`AlgebraicTopology.cocycleHom φ` is the homomorphism on integral first homology given by the values
of a real 1-cocycle `φ` on cycles.  The official pairing of cohomology with homology is
`AlgebraicTopology.singularCohomologyB.kronecker`.

## Main results

* `Published2.Links.CocycleHom.kronecker_int`: for every real 1-cocycle the two agree on all
  integral classes, when the official pairing is taken over the ring `ℤ`.
* `Published2.Links.CocycleHom.kronecker_real`: the two agree on the classes of integral cycles,
  when the official pairing is taken over the ring `ℝ`.
-/

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Published2.Links.CocycleHom

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The comparison of the singular chain complexes with coefficients `ℤ`, lifted or not. -/
def chainCompare (X : Type) [TopologicalSpace X] :
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) ⟶ Canon.singularChainComplex X :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map intCoeffIso.hom).app (TopCat.of X)

/-- The comparison matches the chains of a simplex. -/
theorem chainCompare_singularSimplexChain (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ((chainCompare X).f n).hom (singularSimplexChain ℤ σ) =
      Canon.SingularSimplex.toChain (SingularSimplex.toMap σ) := by
  have h : SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) _ σ ≫ (chainCompare X).f n =
      intCoeffIso.hom ≫ SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) _ σ := by
    exact ι_colimMap _ _
  refine (ConcreteCategory.congr_hom h (ULift.up 1)).trans ?_
  rfl

/-- The two evaluations of a cochain on a chain agree. -/
theorem evalChain_chainCompare {A : Type} [AddCommGroup A] (φ : singularCochain X A n)
    (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X n) :
    Canon.evalChain (otherCochain φ) (((chainCompare X).f n).hom c) =
      singularChainEval ℤ n φ c := by
  let F := (Canon.evalChain (otherCochain φ)).comp ((chainCompare X).f n).hom.toAddMonoidHom
  refine LinearMap.congr_fun (f := { F with map_smul' := fun m x => map_intCast_smul F ℤ ℤ m x })
    (singularChain_linearMap_ext ℤ fun σ => ?_) c
  rw [singularChainEval_singularSimplexChain]
  exact (congrArg _ (chainCompare_singularSimplexChain σ)).trans
    ((Canon.evalChain_toChain _ _).trans (congrArg φ (SingularSimplex.ofMap_toMap σ)))

/-- A real cocycle over the ring `ℝ` is a cocycle over the ring `ℤ`. -/
def intCocycle (φ : singularCocyclesB ℝ X ℝ n) : singularCocyclesB ℤ X ℝ n :=
  ⟨φ.1, φ.2⟩

/-- The homology class of a cycle in the two parts of the library. -/
theorem otherHomologyEquiv_homologyπ
    (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles (n + 1)) :
    ∃ h, otherHomologyEquiv (n + 1) X (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ (n + 1)).hom z) =
      Canon.cycleClass X n ⟨((chainCompare X).f (n + 1)).hom
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles (n + 1)).hom z), h⟩ := by
  have e := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (chainCompare X) (n + 1)) z
  have h : ((chainCompare X).f (n + 1)).hom
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles (n + 1)).hom z) ∈
      Canon.singularCycles X n :=
    (congrArg (Canon.singularBoundary X n) e.symm).trans
      (ConcreteCategory.congr_hom ((Canon.singularChainComplex X).iCycles_d (n + 1) n) _)
  refine ⟨h, (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (chainCompare X) (n + 1)) z).trans
    (congrArg ((Canon.singularChainComplex X).homologyπ (n + 1)) (Canon.iCycles_injective ?_))⟩
  exact e.trans (Canon.iCycles_toComplexCycle ⟨_, h⟩).symm

/-- **The homomorphism of a cocycle is its Kronecker pairing**: for every real 1-cocycle `φ` and
every integral class `a`, the official pairing over `ℤ`, with values in `ℝ`, of the class of `φ`
with `a` is the value of `cocycleHom φ` at `a`. -/
theorem kronecker_int (φ : singularCocyclesB ℝ X ℝ 1) (a : singularHomology ℤ 1 X) :
    singularCohomologyB.kronecker ℤ X ℝ 1 (Submodule.Quotient.mk (intCocycle φ)) a =
      cocycleHom φ (otherHomologyEquiv 1 X a) := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) 1 a
  obtain ⟨h, e⟩ := otherHomologyEquiv_homologyπ z
  rw [e, cocycleHom_cycleClass, evalChain_chainCompare]
  exact singularCohomologyB.kronecker_mk_homologyπ ℤ (intCocycle φ) z

/-- The chain of the other part of the library of an integral cycle is a cycle. -/
theorem otherChainEquiv_mem_singularCycles {z : singularChain X (n + 1)}
    (hz : singularChainBoundary X (n + 1) z = 0) :
    otherChainEquiv X (n + 1) z ∈ Canon.singularCycles X n :=
  (otherChainEquiv_boundary z).symm.trans (by rw [hz, map_zero])

/-- **The homomorphism of a cocycle is its Kronecker pairing over the reals**: for every real
1-cocycle `φ` and every integral 1-cycle `z`, the official pairing over `ℝ` of the class of `φ` with
the real class of `z` is the value of `cocycleHom φ` at the class of `z`. -/
theorem kronecker_real (φ : singularCocyclesB ℝ X ℝ 1) (z : singularChain X 1)
    (hz : singularChainBoundary X 1 z = 0) :
    singularCohomologyB.kronecker ℝ X ℝ 1 (Submodule.Quotient.mk φ)
        (cycleClass ℝ (singularChainComplexB ℝ X) 1 (singularChainToReal X 1 z)) =
      cocycleHom φ (Canon.cycleClass X 0 ⟨_, otherChainEquiv_mem_singularCycles hz⟩) := by
  rw [cocycleHom_cycleClass, evalChain_otherCochain, ← singularChainEval_singularChainToReal]
  refine singularCohomologyB.kronecker_mk_cycleClass ℝ φ _ ?_
  rw [isCycle_succ_iff, singularChainToReal_boundary, hz, map_zero]

end Published2.Links.CocycleHom

end
