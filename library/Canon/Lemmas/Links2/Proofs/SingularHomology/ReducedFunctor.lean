/-
The maps of reduced homology in the proofs and the official functors.
-/
import Canon.Lemmas.Links2.CycleClass
import Canon.Lemmas.Links2.Proofs.SingularHomology.ReducedCycles
import Canon.Published2.ReducedHomology

/-!
# Maps of reduced homology

The proofs use reduced integral cycles modulo boundaries.  The maps that a continuous map induces on
the cycles and on the classes are those of the official functors, the isomorphism of a homotopy
equivalence is the official one, and in positive degree the comparison with singular homology is the
official map.  All this holds for all spaces.

## Main results

* `Published2.Links.SingularHomology.reducedCyclesEquiv_reducedCyclesMap`: maps of cycles.
* `Published2.Links.SingularHomology.reducedHomologyEquiv_map`: maps of reduced homology.
* `Published2.Links.SingularHomology.reducedHomologyEquiv_reducedEquivOfHomotopyEquiv`: the
  isomorphism of a homotopy equivalence.
* `Published2.Links.SingularHomology.toHomology_reducedHomologyEquiv`: the comparison with singular
  homology.
-/

open CategoryTheory AlgebraicTopology

namespace Published2.Links.SingularHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The map that a continuous map induces on the reduced cycles is the map on the cycles of the
official augmented chain complexes. -/
theorem reducedCyclesEquiv_reducedCyclesMap (f : C(X, Y)) (z : Canon.reducedCycles X n) :
    reducedCyclesEquiv Y n (Canon.reducedCyclesMap f n z) =
      (HomologicalComplex.cyclesMap ((ReducedHomology.augmentedChains ℤ).map (TopCat.ofHom f))
        (n + 1)).hom (reducedCyclesEquiv X n z) := by
  let φ := (ReducedHomology.augmentedChains ℤ).map (TopCat.ofHom f)
  refine (ModuleCat.mono_iff_injective ((augmented Y).iCycles (n + 1))).1 inferInstance ?_
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ (n + 1))
    (reducedCyclesEquiv X n z)
  refine (iCycles_reducedCyclesEquiv _).trans (Eq.trans ?_ h.symm)
  exact (Canon.pushChain_eq_map f z.1).trans
    (congrArg (φ.f (n + 1)).hom (iCycles_reducedCyclesEquiv z).symm)

/-- The map that a continuous map induces on reduced homology is that of the official functor. -/
theorem reducedHomologyEquiv_map (f : C(X, Y)) (a : Canon.ReducedHomology X n) :
    reducedHomologyEquiv Y n (Canon.reducedMap f n a) =
      ((ReducedHomology.functor ℤ n).map (TopCat.ofHom f)).hom (reducedHomologyEquiv X n a) :=
  reducedHomologyEquiv_reducedMap f a

/-- The isomorphism of reduced homology that a homotopy equivalence induces is the official one. -/
theorem reducedHomologyEquiv_reducedEquivOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (a : Canon.ReducedHomology X n) :
    reducedHomologyEquiv Y n (Canon.reducedEquivOfHomotopyEquiv e n a) =
      (ReducedHomology.isoOfHomotopyEquiv ℤ (X := TopCat.of X) (Y := TopCat.of Y) e n).hom.hom
        (reducedHomologyEquiv X n a) :=
  reducedHomologyEquiv_map e.toFun a

/-- The official class of a reduced cycle. -/
theorem reducedHomologyEquiv_cycleClass (z : Canon.reducedCycles X n) :
    reducedHomologyEquiv X n (Canon.reducedClass z) =
      cycleClass ℤ (augmented X) (n + 1) (toAugmented X n z.1) :=
  (reducedHomologyEquiv_reducedClass z).trans ((AugmentedComplex.homologyπ_apply ℤ (n + 1) _).trans
    (congrArg _ (iCycles_reducedCyclesEquiv z)))

/-- In positive degree the isomorphism of the proofs from reduced to singular homology is the
official map. -/
theorem toHomology_reducedHomologyEquiv (a : Canon.ReducedHomology X (n + 1)) :
    ((ReducedHomology.toHomology ℤ (n + 1)).app (TopCat.of X)).hom
      (reducedHomologyEquiv X (n + 1) a) = Canon.reducedHomologyEquiv X n a := by
  obtain ⟨z, rfl⟩ := Canon.reducedClass_surjective a
  rw [reducedHomologyEquiv_cycleClass]
  refine (AugmentedComplex.homologyTo_cycleClass ℤ _ (n + 1) _
    (isCycle_toAugmented_iff.2 (reducedCycles_eq.le z.2))).trans ?_
  exact ((AugmentedComplex.homologyπ_apply ℤ (n + 1) _).trans
    (congrArg _ (Canon.iCycles_toComplexCycle z))).symm

end Published2.Links.SingularHomology
