/-
The conjugate pair of a vertex whose path is the complex structure.
-/
import Canon.Lemmas.FloerTheory.ConjugationExample.TorusPair

/-!
# Conjugate pairs at the complex structures

The conjugate of the constant path at the complex structure of a diagram is the constant path at
the complex structure of the conjugate diagram, as the identity of the surface is antiholomorphic.
So the torus vertex of the three-sphere and the vertex on the conjugate diagram, both with their
complex structures, are a conjugate pair.

## Main results

* `FloerTheory.ConjugationExample.exists_isConjugate_complexStructure`: at any such vertex.
* `FloerTheory.ConjugationExample.exists_conjugate_pair_complexStructure`: the pair on the torus.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis

noncomputable section

namespace FloerTheory.ConjugationExample

open StabilisationExample (baseSphere)

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **A vertex at the complex structure has a conjugate at the complex structure.** -/
theorem exists_isConjugate_complexStructure (n : FloerVertex X f s)
    (hn : n.path = fun _ => complexStructure n.diagram.SymProduct) :
    ∃ (n' : FloerVertex X f (SmoothEulerStructure.conj s))
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface),
      n.IsConjugate n' h ∧ n'.path = fun _ => complexStructure n'.diagram.SymProduct := by
  refine ⟨n.conjugate (isAdmissibleFor_conjugateDiagram n.diagram n.isAdmissible)
    (GenericPaths.conjPath_mem n.mem_generic), _, n.isConjugate_conjugate _ _, funext fun r => ?_⟩
  exact (congrArg (fun J => conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J r)
    hn).trans (conjField_complexStructure (isAntiBiholomorphic_conjugateHomeomorph n.diagram))

/-- **The pair on the torus**: the vertex of genus one and the vertex on the conjugate diagram,
each with the path at its complex structure, are conjugate. -/
theorem exists_conjugate_pair_complexStructure (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n' : FloerVertex baseSphere f (SmoothEulerStructure.conj s))
      (h : (torusVertex f s).diagram.Surface ≃ₜ n'.diagram.Surface),
      (torusVertex f s).IsConjugate n' h ∧ n'.diagram.genus = 1 ∧
        n'.path = fun _ => complexStructure n'.diagram.SymProduct := by
  obtain ⟨n', h, hc, hp⟩ := exists_isConjugate_complexStructure (torusVertex f s) rfl
  exact ⟨n', h, hc, hc.1.1, hp⟩

end FloerTheory.ConjugationExample
