/-
The signed hat differential of a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Published2.HatFloer.Differential

/-!
# The hat differential of a based diagram

For a based Heegaard diagram, a coherent system of orientations and a path of almost complex
structures the proofs count the classes of index one without multiplicity at the basepoints.  This
is the official differential of the hat complex over the integers, on all generators.

## Main result

* `Published2.Links.HatFloer.hatSigned_eq_hatDifferential`.
-/

open Set HeegaardFloer
open scoped Manifold

namespace Published2.Links.HatFloer

/-- The signed hat differential of the proofs is the official hat differential on the set of all
generators. -/
theorem hatSigned_eq_hatDifferential {D : FarFloer.Based.BasedDiagram}
    {A : FarFloer.Based.AnalyticData D} (o : FarFloer.Based.Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    FarFloer.Based.hatSigned o J =
      Published2.HatFloer.hatDifferential (range ∘ D.lower) (range ∘ D.upper) D.w o J univ :=
  rfl

end Published2.Links.HatFloer
