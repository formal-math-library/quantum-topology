/-
The simplicial set of homotopy coherent diagrams of diagrams of simplicial sets.
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentDiagrams
import Canon.Lemmas.Links3.Proofs.CobordismGeneral.CoherentFunctor
import Canon.Published3.HomotopyCoherent.CoherentDiagrams

/-!
# The simplicial set of coherent diagrams

## Main results

* `Published3.Links.CoherentFunctor.diagramsIso`: the simplicial set of the coherent functors of the
  proofs is the official simplicial set of the homotopy coherent diagrams.
-/

open CategoryTheory

namespace Published3.Links.CoherentFunctor

/-- **The simplicial set of coherent diagrams** of the proofs is the official one, for diagrams in
the simplicial category of the simplicial objects in the functors from `I` to sets.  On simplices
the isomorphism is the correspondence `equiv` of coherent functors. -/
def diagramsIso (J : Type) [Category.{0} J] (I : Type) [Category.{0} I] :
    CobordismGeneral.Models.coherentDiagrams J I ≅
      coherentDiagrams J (SimplicialObject (I ⥤ Type)) :=
  NatIso.ofComponents (fun _ => equiv.toIso) fun _ => rfl

end Published3.Links.CoherentFunctor
