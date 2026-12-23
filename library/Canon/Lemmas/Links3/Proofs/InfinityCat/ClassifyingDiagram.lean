import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Loops
import Canon.InfinityCat.GammaClassifyingDiagram

/-!
# The classifying diagram as a functor

On quasicategories the functor `Canon.classifyingDiagramFunctor` is the official classifying diagram
`InfinityCat.classifyingSegalSpace`.
-/

universe u

open CategoryTheory

namespace Published3.Links

/-- The quasicategories among the simplicial sets. -/
abbrev quasicategories : ObjectProperty SSet.{u} := SSet.Quasicategory

/-- **Classifying diagrams.** On quasicategories the two functors are naturally isomorphic. -/
noncomputable def classifyingSegalSpaceIso :
    quasicategories.{u}.ι ⋙ Canon.classifyingDiagramFunctor ≅
      quasicategories.{u}.ι ⋙ InfinityCat.classifyingSegalSpace :=
  NatIso.ofComponents (fun C => have := C.2; HigherBord.classifyingDiagramIso C.1) fun _ => rfl

end Published3.Links
