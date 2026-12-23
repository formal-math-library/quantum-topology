/-
Every vertex of the system of Floer complexes has a conjugate.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.CanonicalVertex
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths

/-!
# Conjugate vertices exist

The conjugate of a generic path is generic for the conjugate diagram, so the conjugate
diagram with the conjugate path is a vertex of the conjugate `Spin^c` structure, and a conjugate
pair of the given vertex.

## Main results

* `FloerAnalysis.FloerVertex.exists_isConjugate`: the conjugate vertex.
* `FloerAnalysis.FloerVertex.exists_isConjugate_of_conj_eq`: for a self-conjugate structure it is
  a vertex of the same system.
-/

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation

namespace FloerAnalysis.FloerVertex

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **Every vertex has a conjugate.** -/
theorem exists_isConjugate (n : FloerVertex X f s) :
    ∃ (n' : FloerVertex X f (SmoothEulerStructure.conj s))
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h :=
  ⟨n.conjugate (isAdmissibleFor_conjugateDiagram n.diagram n.isAdmissible) (GenericPaths.conjPath_mem n.mem_generic),
    _, n.isConjugate_conjugate _ _⟩

/-- For a structure that is its own conjugate the conjugate is a vertex of the same system. -/
theorem exists_isConjugate_of_conj_eq (n : FloerVertex X f s)
    (hs : SmoothEulerStructure.conj s = s) :
    ∃ (n' : FloerVertex X f s) (h : n.diagram.Surface ≃ₜ n'.diagram.Surface),
      n.IsConjugate n' h :=
  (congrArg (fun t : Manifold.VectorFieldClass (𝓡 3) X.carrier =>
    ∃ (n' : FloerVertex X f t) (h : n.diagram.Surface ≃ₜ n'.diagram.Surface),
      n.IsConjugate n' h) hs).mp n.exists_isConjugate

end FloerAnalysis.FloerVertex
