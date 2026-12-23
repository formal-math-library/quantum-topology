import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.LINK.Proofs.TriangleEndsInputs

/-!
# Conditions on the generators of a pointed Heegaard diagram

Two conditions of the proofs on surgery triangles speak about the homotopy classes of Whitney disks
between two generators. Here they are written with the official classes and the official relative
grading.

## Main results

* `Published3.Links.ClassRules.isClassClosed_iff`: sets of generators closed under classes.
* `Published3.Links.ClassRules.isMaslovRule_iff`: functions that lift the relative Maslov grading.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherProofs.RationalSurgery.FloerAnalysis

namespace Published3.Links.ClassRules

variable (D : PointedDiagram)

/-- **Closed sets of generators.** A set of generators is closed in the sense of the proofs if two
generators with a class of Whitney disks from one to the other are both in the set or both
outside. -/
theorem isClassClosed_iff (S : Set D.Generator) :
    FlavourLevels.IsClassClosed D S ↔ ∀ x y : D.Generator,
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) → (x ∈ S ↔ y ∈ S) :=
  Iff.rfl

/-- **Lifts of the Maslov grading.** A function on the generators follows the rule of the proofs if
and only if its differences are the official relative gradings. -/
theorem isMaslovRule_iff (M : D.Generator → ℤ) :
    Link.IsMaslovRule D M ↔ ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m :=
  ⟨fun h x y _ ⟨φ, μ, nw, hμ, hn, hm⟩ => (h x y φ μ nw hμ hn).trans hm.symm,
    fun h x y φ μ nw hμ hn => h x y _ ⟨φ, μ, nw, hμ, hn, rfl⟩⟩

end Published3.Links.ClassRules
