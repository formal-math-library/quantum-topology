/-
Values of relative cohomology classes of degree one: the version of the proofs and the official one.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeCohomologyOne
import Canon.Lemmas.Links2.Proofs.SingularCohomology.CocycleHom
import Canon.Published2.RelativeCohomology.Maps
import Canon.Published2.RelativeCohomology.Values

/-!
# Values of relative cohomology classes of degree one

The version `Canon.RelativeCohomologyOne` of relative cohomology in degree one that the proofs use
takes the official values on paths between points of the subset, on cycles and on homology classes.

## Main definitions

* `Published2.Links.RelativeCohomology.cyclesEquiv X`: the singular cycles of degree one.

## Main results

* `Published2.Links.RelativeCohomology.pathValue_equivOther`: the values on paths.
* `Published2.Links.RelativeCohomology.cycleValue_cyclesEquiv`: the values of cocycles on cycles.
* `Published2.Links.RelativeCohomology.classValue_otherHomologyEquiv`: the values of cocycles on
  homology classes.
* `Published2.Links.RelativeCohomology.toHomologyHom_equivOther`: the values of classes on homology
  classes.
-/

open AlgebraicTopology CategoryTheory

noncomputable section

namespace Published2.Links.RelativeCohomology

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {S : Set X}

/-- The value of a class on a path between points of the subset is the official one. -/
theorem pathValue_equivOther {x y : X} (γ : Path x y) (hx : x ∈ S) (hy : y ∈ S)
    (c : relativeCohomology ℤ X A S 1) :
    Canon.RelativeCohomologyOne.pathValue γ hx hy (relativeCohomology.equivOther S c) =
      Published2.RelativeCohomology.pathValue ℤ A S hx hy γ c :=
  relativeCohomology.pathValue_equivOther γ hx hy c

variable (X) in
/-- Mathlib's singular chain complexes with coefficients `ULift ℤ` and `ℤ` are isomorphic. -/
def chainIso : ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) ≅ Canon.singularChainComplex X :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso intCoeffIso).app (TopCat.of X)

variable (X) in
/-- The singular cycles of degree one of the official complex and of the proofs. -/
def cyclesEquiv : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 1 ≃+ Canon.singularCycles X 0 :=
  ((HomologicalComplex.cyclesFunctor _ _ 1).mapIso (chainIso X)).toLinearEquiv.toAddEquiv.trans
    { toFun := fun z => ⟨((Canon.singularChainComplex X).iCycles 1).hom z,
        ConcreteCategory.congr_hom ((Canon.singularChainComplex X).iCycles_d 1 0) z⟩
      invFun := Canon.toComplexCycle
      left_inv := fun _ => Canon.iCycles_injective (Canon.iCycles_toComplexCycle _)
      right_inv := fun z => Subtype.ext (Canon.iCycles_toComplexCycle z)
      map_add' := fun z w => Subtype.ext (map_add _ z w) }

/-- The chain of a cycle is that of the corresponding cycle. -/
theorem coe_cyclesEquiv (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 1) :
    (cyclesEquiv X z : Canon.singularChains X 1) = ((CocycleHom.chainCompare X).f 1).hom
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 1).hom z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (chainIso X).hom 1) z

/-- **The value of a relative cocycle on a cycle** is the official one. -/
theorem cycleValue_cyclesEquiv (φ : relativeCocycles ℤ X A S 1)
    (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 1) :
    Canon.RelativeCohomologyOne.cycleValue (relativeCocyclesEquivOther A S φ) (cyclesEquiv X z) =
      Published2.RelativeCohomology.cycleValue ℤ X A S 1 φ z :=
  (congrArg _ (coe_cyclesEquiv z)).trans (CocycleHom.evalChain_chainCompare φ.1 _)

/-- **The value of a relative cocycle on a homology class** is the official value of its class. -/
theorem classValue_otherHomologyEquiv (φ : relativeCocycles ℤ X A S 1)
    (a : singularHomology ℤ 1 X) :
    Canon.RelativeCohomologyOne.classValue (relativeCocyclesEquivOther A S φ)
        (otherHomologyEquiv 1 X a) =
      Published2.RelativeCohomology.homologyValue ℤ X A S 1
        (Published2.RelativeCohomology.cocycleClass ℤ X A S 1 φ) a := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) 1 a
  obtain ⟨h, e⟩ := CocycleHom.otherHomologyEquiv_homologyπ z
  rw [e, Canon.RelativeCohomologyOne.classValue_cycleClass]
  exact (CocycleHom.evalChain_chainCompare φ.1 _).trans
    (singularCohomologyB.kronecker_mk_homologyπ ℤ ⟨φ.1, φ.2.2⟩ z).symm

/-- **The value of a relative class on a homology class** is the official one. -/
theorem toHomologyHom_equivOther (c : relativeCohomology ℤ X A S 1) (a : singularHomology ℤ 1 X) :
    Canon.RelativeCohomologyOne.toHomologyHom (relativeCohomology.equivOther S c)
        (otherHomologyEquiv 1 X a) =
      Published2.RelativeCohomology.homologyValue ℤ X A S 1 c a := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact classValue_otherHomologyEquiv φ a

end Published2.Links.RelativeCohomology
