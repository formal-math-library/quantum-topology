/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Khovanov.CellularIdentification
import Canon.Lemmas.Links3.Proofs.LinkHomology.KhovanovFunctors
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovFunctorUnique

/-!
# Names of the generators of a Khovanov functor

The proof that all Khovanov functors of a diagram are isomorphic names the elements of the sets of
the functor by generators of the Khovanov complex and has one condition on these names for the edges
of the cube and one for its faces.  The official notion is that of a matching with the generators.

## Main results

* `Published3.Links.KhovanovFunctors.isGeneratorMatching_iff`: names are an official matching when
  they satisfy both conditions, and only then.
-/

open CategoryTheory Burnside Diagram Diagram.PD Canon.LinkHomology

namespace Published3.Links.KhovanovFunctors

/-- **The conditions on the edges and on the faces.**  Bijections of the sets of a lax functor with
the labellings of a code match them with the Khovanov generators exactly when the names that they
give in the diagram satisfy the condition on the edges and the condition on the faces. -/
theorem isGeneratorMatching_iff {D : Canon.LinkDiagram} (h : D.IsPlanar) (J : Set ℤ)
    {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
    (e : ∀ v : CubeVertex D.numCrossings, (L.obj ⟨⟨v⟩⟩).carrier ≃
      {l : (ofUnoriented D.toUnorientedDiagram h).Circle v → Bool // HasDegreeIn h J ⟨v, l⟩}) :
    KhovanovB.IsGeneratorMatching (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) J
        L e ↔
      EdgeCondition (F := toCubeFunctor L) (fun v => (e v).trans (labellingEquiv h J v)) ∧
        FaceCondition (F := toCubeFunctor L) fun v => (e v).trans (labellingEquiv h J v) :=
  and_congr (edge_iff h J e) (face_iff h J e)

end Published3.Links.KhovanovFunctors
