import Canon.Bridge.Proofs.Manifold3.LensLinkMinor
import Canon.Lemmas.Links3.Proofs.Knot.AngleHom
import Canon.Published3.Knot.MultilinkHom

/-!
# The homomorphism of a multilink, computed by solid angles

The degree `Canon.Link.weightedDegree` on the group of a link in the 3-sphere adds the turns of the
solid angles of the components, with integer weights.  It is the official homomorphism
`Published3.multilinkHom` of the link with these weights as multiplicities, which is defined on
loops in `ℝ³`.

## Main results

* `Published3.Links.weightedDegree_map_complementInSphere`: the two homomorphisms agree.
-/

open scoped Manifold

noncomputable section

namespace Published3.Links

/-- **The homomorphisms of a multilink agree**: on the class of a loop in `ℝ³` the degree
`Canon.Link.weightedDegree` with the weights `m` has the value of the official homomorphism
`Published3.multilinkHom` of the link with the multiplicities `m`.  By
`Published3.Links.surjective_map_complementInSphere` these loops represent every element of the
group of the link in the 3-sphere, so the official homomorphism determines the degree. -/
theorem weightedDegree_map_complementInSphere {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (m : Fin n → ℤ) (x : L.complement)
    (g : FundamentalGroup L.complement x) :
    L.toPeriodOne.weightedDegree m (complementInSphere L x)
      (FundamentalGroup.map (complementInSphere L) x g) = multilinkHom L m x g :=
  congrArg (AddMonoidHom.toMultiplicative (L.toPeriodOne.weightHom m))
    (angleHom_map_complementInSphere L x g)

end Published3.Links
