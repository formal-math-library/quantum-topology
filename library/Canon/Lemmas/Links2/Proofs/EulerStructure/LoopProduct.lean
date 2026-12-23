import Canon.Lemmas.Links2.Proofs.EulerStructure.Chains
import Canon.Lemmas.Links2.Proofs.EulerStructure.Loops
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Published2.Homology.HurewiczIso

/-!
# The difference of the Euler structures of two spiders

Two spiders with one body differ by a loop for each cell. The proofs on torsion multiply these
loops, each with the sign of its cell, in the abelianised fundamental group. The Hurewicz
isomorphism sends this product to the official quotient of the two Euler structures.

## Main results

* `homologyEquiv_hurewiczHom`: the Hurewicz maps agree.
* `lift_hurewiczMap_loopProduct`, `hurewiczIso_loopProduct`: the product of the loops.
-/

namespace Published2.Links.EulerStructure

/-- The Hurewicz map of the proofs, defined on the abelianised fundamental group, is the official
one. -/
theorem homologyEquiv_hurewiczHom {X : Type} [TopologicalSpace X] (x : X)
    (g : Abelianization (FundamentalGroup X x)) :
    homologyEquiv X 1 (Canon.hurewiczHom x (Additive.ofMul g)) =
      (Abelianization.lift (Homology.hurewiczMap x) g).toAdd := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  induction γ using Quotient.inductionOn with
  | h p => exact homologyEquiv_loopCycleClass p

variable {X : Type} [TopologicalSpace X] [Topology.CWComplex (Set.univ : Set X)]
  [Topology.CWComplex.Finite (Set.univ : Set X)] {x : X}

/-- **The product of the loops of two spiders** is sent by the Hurewicz map to the official quotient
of their Euler structures. -/
theorem lift_hurewiczMap_loopProduct (s' s : Canon.EulerSpider X x) :
    Abelianization.lift (Homology.hurewiczMap x) (Canon.EulerSpider.loopProduct s' s) =
      .ofAdd (Published2.EulerStructure.quotient (eulerStructureEquiv X s'.eulerStructure)
        (eulerStructureEquiv X s.eulerStructure)) := by
  rw [← homologyEquiv_quotient, Canon.EulerSpider.quotient_eulerStructure,
    homologyEquiv_hurewiczHom]
  rfl

/-- For a path-connected space the product of the loops is determined by this: it is the official
quotient of the Euler structures, under the Hurewicz isomorphism. -/
theorem hurewiczIso_loopProduct [PathConnectedSpace X] (s' s : Canon.EulerSpider X x) :
    Homology.hurewiczIso x (Canon.EulerSpider.loopProduct s' s) =
      .ofAdd (Published2.EulerStructure.quotient (eulerStructureEquiv X s'.eulerStructure)
        (eulerStructureEquiv X s.eulerStructure)) :=
  lift_hurewiczMap_loopProduct s' s

end Published2.Links.EulerStructure
