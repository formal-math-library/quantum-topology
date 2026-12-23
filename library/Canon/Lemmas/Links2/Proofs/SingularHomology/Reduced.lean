/-
Reduced singular homology as reduced cycles modulo boundaries is the official one.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.Augmentation
import Canon.Lemmas.Port.Topology.SingularHomology.MayerVietoris
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Reduced singular homology

`Port.ReducedHomology X n` is the group of the reduced integral cycles of a space `X` modulo the
boundaries: in degree `0` the reduced cycles are the chains of points with coefficient sum zero.
The official reduced homology `TopCat.reducedSingularHomology R X n` is the homology of the
augmented singular chain complex, for any coefficient ring `R`.  For `R = ℤ` the two are isomorphic
in every degree, and the isomorphism is natural in `X`.

## Main results

* `Published2.Links.SingularHomology.reducedEquiv`: the isomorphism.
* `Published2.Links.SingularHomology.reducedEquiv_reducedMap`: it is natural for continuous maps.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Port

namespace Published2.Links.SingularHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

variable (X) in
/-- The official augmented complex of integral singular chains. -/
abbrev augmented : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  TopCat.augmentedSingularChainComplex ℤ (TopCat.of X)

variable (X n) in
/-- The singular `n`-chains are the chains of degree `n + 1` of the augmented complex. -/
def toAugmented : singularChains X n ≃+ (augmented X).X (n + 1) :=
  AddEquiv.refl _

/-- In positive degree the boundary of the augmented complex is that of singular chains. -/
theorem d_toAugmented (c : singularChains X (n + 1)) :
    ((augmented X).d (n + 2) (n + 1)).hom (toAugmented X (n + 1) c) =
      toAugmented X n (singularBoundary X n c) :=
  rfl

/-- The reduced cycles are the cycles of the augmented complex. -/
theorem isCycle_toAugmented_iff {n : ℕ} {c : singularChains X n} :
    IsCycle ℤ (augmented X) (n + 1) (toAugmented X n c) ↔ c ∈ reducedCycles X n := by
  rw [isCycle_succ_iff]
  cases n with
  | zero =>
    exact iff_of_eq (congrArg (fun f : singularChains X 0 →+ ℤ => f c = 0)
      (chainAugmentation_eq X).symm)
  | succ n => exact Iff.rfl

variable (X n) in
/-- The class of a reduced cycle in the official reduced homology. -/
def officialClass : reducedCycles X n →+ TopCat.reducedSingularHomology ℤ (TopCat.of X) n :=
  AddMonoidHom.mk' (fun z => cycleClass ℤ (augmented X) (n + 1) (toAugmented X n z.1)) fun z w => by
    rw [AddSubgroup.coe_add, map_add]
    exact cycleClass_add ℤ _ _ _ (isCycle_toAugmented_iff.2 z.2) (isCycle_toAugmented_iff.2 w.2)

/-- The class of a reduced cycle vanishes exactly for a boundary. -/
theorem officialClass_eq_zero_iff (z : reducedCycles X n) :
    officialClass X n z = 0 ↔ z ∈ reducedBoundaries X n := by
  rw [mem_reducedBoundaries]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ _ _ (isCycle_toAugmented_iff.2 z.2) h
    exact ⟨y, hy⟩
  · rintro ⟨w, hw⟩
    refine (congrArg (fun c => cycleClass ℤ (augmented X) (n + 1) (toAugmented X n c))
      hw.symm).trans ?_
    rw [← d_toAugmented]
    exact cycleClass_d ℤ _ _

/-- Every class of the official reduced homology is the class of a reduced cycle. -/
theorem officialClass_surjective : Function.Surjective (officialClass X n) := by
  intro a
  obtain ⟨c, hc, rfl⟩ := exists_cycleClass ℤ (K := augmented X) (n + 1) a
  exact ⟨⟨c, isCycle_toAugmented_iff.1 hc⟩, rfl⟩

variable (X n) in
/-- **Reduced homology agrees**: the group of reduced integral cycles modulo boundaries is the
official reduced singular homology with integral coefficients, for every space and every degree. -/
def reducedEquiv : ReducedHomology X n ≃+ TopCat.reducedSingularHomology ℤ (TopCat.of X) n :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (AddSubgroup.ext fun z => (officialClass_eq_zero_iff z).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ officialClass_surjective)

/-- The isomorphism takes the class of a reduced cycle to its class. -/
theorem reducedEquiv_reducedClass (z : reducedCycles X n) :
    reducedEquiv X n (reducedClass z) = officialClass X n z :=
  rfl

/-- **The isomorphism is natural**: it carries the map `Port.reducedMap` of a continuous map to the
official map on reduced homology. -/
theorem reducedEquiv_reducedMap (f : C(X, Y)) (a : ReducedHomology X n) :
    reducedEquiv Y n (reducedMap f n a) =
      (TopCat.reducedSingularHomologyMap (TopCat.ofHom f) n).hom (reducedEquiv X n a) := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  rw [reducedMap_reducedClass, reducedEquiv_reducedClass, reducedEquiv_reducedClass]
  refine Eq.trans ?_ (homologyMap_cycleClass ℤ (TopCat.augmentedSingularChainMap (TopCat.ofHom f))
    (n + 1) _ (isCycle_toAugmented_iff.2 z.2)).symm
  exact congrArg (fun c => cycleClass ℤ (augmented Y) (n + 1) (toAugmented Y n c))
    (pushChain_eq_map f z.1)

end Published2.Links.SingularHomology
