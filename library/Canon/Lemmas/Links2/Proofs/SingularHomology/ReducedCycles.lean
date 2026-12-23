/-
Reduced cycles, boundaries and homology of the other part of the library and the official augmented complex.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.Reduced
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris

/-!
# Reduced cycles, boundaries and homology

`Canon.reducedCycles X n` are the integral singular `n`-chains of a space `X` without boundary, in
degree zero those with coefficient sum zero.  They are the cycles of degree `n + 1` of the official
augmented chain complex; the boundaries and the quotient correspond as well.

## Main results

* `Published2.Links.SingularHomology.reducedCyclesEquiv`: the isomorphism of the cycles, with
  `Published2.Links.SingularHomology.iCycles_reducedCyclesEquiv`: it keeps the chain.
* `Published2.Links.SingularHomology.mem_reducedBoundaries_iff`: the boundaries are the image of
  `HomologicalComplex.toCycles`.
* `Published2.Links.SingularHomology.reducedHomologyEquiv`: the isomorphism of the reduced homology
  groups, with `Published2.Links.SingularHomology.reducedHomologyEquiv_reducedClass` and
  `Published2.Links.SingularHomology.reducedHomologyEquiv_reducedMap`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Published2.Links.SingularHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A reduced cycle is a cycle of the augmented complex. -/
theorem mem_reducedCycles_iff {c : Canon.singularChains X n} :
    c ∈ Canon.reducedCycles X n ↔ c ∈ LinearMap.ker ((augmented X).sc (n + 1)).g.hom := by
  refine Iff.trans ?_ (isCycle_toAugmented_iff (X := X) (n := n) (c := c)).symm
  cases n <;> exact Iff.rfl

variable (X n) in
/-- **Reduced cycles agree**: the reduced integral `n`-cycles of every space are the cycles of
degree `n + 1` of the official augmented singular chain complex. -/
def reducedCyclesEquiv : Canon.reducedCycles X n ≃+ (augmented X).cycles (n + 1) :=
  AddEquiv.trans
    { toFun z := (⟨z.1, mem_reducedCycles_iff.1 z.2⟩ :
        LinearMap.ker ((augmented X).sc (n + 1)).g.hom)
      invFun z := ⟨z.1, mem_reducedCycles_iff.2 z.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
    ((augmented X).sc (n + 1)).moduleCatCyclesIso.toLinearEquiv.symm.toAddEquiv

/-- The isomorphism keeps the chain. -/
theorem iCycles_reducedCyclesEquiv (z : Canon.reducedCycles X n) :
    ((augmented X).iCycles (n + 1)).hom (reducedCyclesEquiv X n z) = toAugmented X n z.1 :=
  ConcreteCategory.congr_hom ((augmented X).sc (n + 1)).moduleCatCyclesIso_inv_iCycles _

/-- **Boundaries agree**: a reduced `n`-cycle of a space is a boundary exactly when it lies in the
range of `HomologicalComplex.toCycles` for the official augmented complex. -/
theorem mem_reducedBoundaries_iff {z : Canon.reducedCycles X n} :
    z ∈ Canon.reducedBoundaries X n ↔
      reducedCyclesEquiv X n z ∈ LinearMap.range ((augmented X).toCycles (n + 2) (n + 1)).hom := by
  have h (w : Canon.singularChains X (n + 1)) :
      ((augmented X).iCycles (n + 1)).hom (((augmented X).toCycles (n + 2) (n + 1)).hom
        (toAugmented X (n + 1) w)) = toAugmented X n (Canon.singularBoundary X n w) :=
    ConcreteCategory.congr_hom ((augmented X).toCycles_i (n + 2) (n + 1)) _
  have hi : Function.Injective ((augmented X).iCycles (n + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨toAugmented X (n + 1) w, hi ?_⟩
    exact (h w).trans ((congrArg (toAugmented X n) hw).trans (iCycles_reducedCyclesEquiv z).symm)
  · rintro ⟨w, hw⟩
    exact ⟨w, (h w).symm.trans ((congrArg ((augmented X).iCycles (n + 1)).hom hw).trans
      (iCycles_reducedCyclesEquiv z))⟩

/-- `Canon.reducedCycles` and `Port.reducedCycles` are equal. -/
theorem reducedCycles_eq : Canon.reducedCycles X n = Port.reducedCycles X n := by
  cases n <;> rfl

variable (X n) in
/-- **Reduced homology agrees**: the reduced cycles of a space modulo the boundaries are the
official reduced singular homology with integral coefficients, for every space and degree. -/
def reducedHomologyEquiv :
    Canon.ReducedHomology X n ≃+ TopCat.reducedSingularHomology ℤ (TopCat.of X) n :=
  (QuotientAddGroup.congr (Canon.reducedBoundaries X n) (Port.reducedBoundaries X n)
    (AddEquiv.addSubgroupCongr reducedCycles_eq) (by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · exact fun hz => ⟨⟨z.1, reducedCycles_eq.ge z.2⟩, hz, rfl⟩)).trans (reducedEquiv X n)

/-- The isomorphism takes the class of a reduced cycle to the class of this cycle of the augmented
complex. -/
theorem reducedHomologyEquiv_reducedClass (z : Canon.reducedCycles X n) :
    reducedHomologyEquiv X n (Canon.reducedClass z) =
      ((augmented X).homologyπ (n + 1)).hom (reducedCyclesEquiv X n z) :=
  dif_pos _

/-- **The isomorphism is natural** in the space. -/
theorem reducedHomologyEquiv_reducedMap (f : C(X, Y)) (a : Canon.ReducedHomology X n) :
    reducedHomologyEquiv Y n (Canon.reducedMap f n a) =
      (TopCat.reducedSingularHomologyMap (TopCat.ofHom f) n).hom (reducedHomologyEquiv X n a) := by
  obtain ⟨z, rfl⟩ := Canon.reducedClass_surjective a
  exact reducedEquiv_reducedMap f (Port.reducedClass ⟨z.1, reducedCycles_eq.le z.2⟩)

end Published2.Links.SingularHomology
