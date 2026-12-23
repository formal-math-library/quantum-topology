/-
The maps of the ported reduced homology and the official functors.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.ReducedFunctor

/-!
# Cycles and maps of the ported reduced homology

The ported proofs have their own reduced integral cycles of a space, classes of cycles and maps of
reduced homology.  They are the cycles of the official augmented singular chain complex, the classes
of these cycles and the maps of the official functors, for all spaces and all degrees.

## Main results

* `Published2.Links.SingularHomology.portCyclesEquiv`: the reduced cycles, with
  `Published2.Links.SingularHomology.iCycles_portCyclesEquiv`: the isomorphism keeps the chain.
* `Published2.Links.SingularHomology.reducedEquiv_class`: the classes of cycles.
* `Published2.Links.SingularHomology.portCyclesEquiv_reducedCyclesMap`: the maps of cycles.
* `Published2.Links.SingularHomology.reducedEquiv_map`: the maps of reduced homology.
* `Published2.Links.SingularHomology.reducedEquiv_reducedEquivOfHomotopyEquiv`: the isomorphism of a
  homotopy equivalence.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Published2.Links.SingularHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

variable (X n) in
/-- **The ported reduced cycles are the official ones**: the reduced integral `n`-cycles of every
space are the cycles of degree `n + 1` of the official augmented singular chain complex. -/
def portCyclesEquiv : Port.reducedCycles X n ≃+ (augmented X).cycles (n + 1) :=
  (AddEquiv.addSubgroupCongr reducedCycles_eq.symm).trans (reducedCyclesEquiv X n)

/-- The isomorphism keeps the chain. -/
theorem iCycles_portCyclesEquiv (z : Port.reducedCycles X n) :
    ((augmented X).iCycles (n + 1)).hom (portCyclesEquiv X n z) = toAugmented X n z.1 :=
  iCycles_reducedCyclesEquiv _

/-- **Classes agree**: the isomorphism of reduced homology takes the class of a reduced cycle to the
class of this cycle of the official augmented complex. -/
theorem reducedEquiv_class (z : Port.reducedCycles X n) :
    reducedEquiv X n (Port.reducedClass z) =
      ((augmented X).homologyπ (n + 1)).hom (portCyclesEquiv X n z) :=
  reducedHomologyEquiv_reducedClass (X := X) (n := n) ⟨z.1, reducedCycles_eq.ge z.2⟩

/-- **Maps of cycles agree**: the map that a continuous map induces on the ported reduced cycles is
the map on the cycles of the official augmented chain complexes. -/
theorem portCyclesEquiv_reducedCyclesMap (f : C(X, Y)) (z : Port.reducedCycles X n) :
    portCyclesEquiv Y n (Port.reducedCyclesMap f n z) =
      (HomologicalComplex.cyclesMap ((ReducedHomology.augmentedChains ℤ).map (TopCat.ofHom f))
        (n + 1)).hom (portCyclesEquiv X n z) :=
  reducedCyclesEquiv_reducedCyclesMap f ⟨z.1, reducedCycles_eq.ge z.2⟩

/-- **Maps of reduced homology agree**: the map that a continuous map induces on the ported reduced
homology is that of the official functor. -/
theorem reducedEquiv_map (f : C(X, Y)) (a : Port.ReducedHomology X n) :
    reducedEquiv Y n (Port.reducedMap f n a) =
      ((ReducedHomology.functor ℤ n).map (TopCat.ofHom f)).hom (reducedEquiv X n a) :=
  reducedEquiv_reducedMap f a

/-- The isomorphism of the ported reduced homology that a homotopy equivalence induces is the
official one. -/
theorem reducedEquiv_reducedEquivOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (a : Port.ReducedHomology X n) :
    reducedEquiv Y n (Port.reducedEquivOfHomotopyEquiv e n a) =
      (ReducedHomology.isoOfHomotopyEquiv ℤ (X := TopCat.of X) (Y := TopCat.of Y) e n).hom.hom
        (reducedEquiv X n a) :=
  reducedEquiv_map e.toFun a

end Published2.Links.SingularHomology
