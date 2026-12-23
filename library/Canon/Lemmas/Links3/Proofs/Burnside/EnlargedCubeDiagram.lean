import Canon.Bridge.Proofs.LinkHomology.Realization
import Canon.Published3.StableHomotopy.EnlargedCube

/-!
# The diagram of a spatial refinement on the enlarged cube

The diagram of a proof of the library has its maps at the chains of the partially ordered set
`2^n_+`, the official one at all sequences of composable morphisms of the category.  The spaces of
the two are homeomorphic, and the maps agree at the sequence through the objects of a chain.  The
maps of the official diagram at a sequence with identities are those at the sequence without them.

## Main results

* `Published3.Links.EnlargedCube.spaceHomeomorph`: the spaces agree.
* `Published3.Links.EnlargedCube.spaceHomeomorph_map`: the maps agree.
-/

noncomputable section

open CategoryTheory Burnside

open scoped unitInterval

namespace Published3.Links.EnlargedCube

variable {n m : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  {k : ℕ}

/-- The sequence of morphisms of the enlarged cube through the objects of a chain. -/
def chainPath {x y : Canon.LinkHomology.CubePlus n} {c : Fin m → Canon.LinkHomology.CubePlus n}
    (hc : Canon.LinkHomology.IsChainBetween x c y) :
    Quiver.Path (CubePlus.ofPoset x) (CubePlus.ofPoset y) :=
  pathThrough (fun i => CubePlus.ofPoset (c i))
    (fun i j h => CubePlus.homOfPoset (hc.2.2.2 i j h).le)
    (fun i => CubePlus.homOfPoset (hc.2.1 i).le) (fun i => CubePlus.homOfPoset (hc.2.2.1 i).le)
    (CubePlus.homOfPoset hc.1.le)

/-- The sequence has one morphism more than the chain has inner objects. -/
theorem length_chainPath {x y : Canon.LinkHomology.CubePlus n}
    {c : Fin m → Canon.LinkHomology.CubePlus n} (hc : Canon.LinkHomology.IsChainBetween x c y) :
    (chainPath hc).length = m + 1 :=
  length_pathThrough _ _ _ _ _

variable (F k) in
/-- **The spaces of the two diagrams** are homeomorphic. -/
def spaceHomeomorph : ∀ x : Canon.LinkHomology.CubePlus n,
    Canon.LinkHomology.SpatialRefinement.diagramSpace (toCubeFunctor F) k x ≃ₜ
      (enlargedCubeSpace F k (CubePlus.ofPoset x)).right
  | some _ => BoxMap.Wedge.sphereWedgeHomeomorph
  | none => Homeomorph.refl PUnit

/-- The homeomorphisms keep the base points. -/
theorem spaceHomeomorph_base (R : SpatialRefinement F k) (x : Canon.LinkHomology.CubePlus n) :
    spaceHomeomorph F k x
        ((Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).base x) =
      (enlargedCubeSpace F k (CubePlus.ofPoset x)).pt := by
  cases x <;> rfl

/-- **The maps of the two diagrams** agree. -/
theorem spaceHomeomorph_map (R : SpatialRefinement F k) {x y : Canon.LinkHomology.CubePlus n}
    {c : Fin m → Canon.LinkHomology.CubePlus n} (hc : Canon.LinkHomology.IsChainBetween x c y)
    (t : Fin m → I)
    (a : Canon.LinkHomology.SpatialRefinement.diagramSpace (toCubeFunctor F) k x) :
    spaceHomeomorph F k y
        ((Canon.LinkHomology.SpatialRefinement.diagram R.toCubeRefinement).map hc (t, a)) =
      (enlargedCubeDiagram R).map (chainPath hc)
        (t ∘ Fin.cast (congrArg (· - 1) (length_chainPath hc)), spaceHomeomorph F k x a) := by
  have h := R.spaceOfPoset_map hc t a (chainPath hc) (pathObjects_pathThrough _ _ _ _ _)
    (t ∘ Fin.cast (congrArg (· - 1) (length_chainPath hc))) fun j j' hj => congrArg t (Fin.ext hj)
  cases x <;> cases y <;> exact h

end Published3.Links.EnlargedCube
