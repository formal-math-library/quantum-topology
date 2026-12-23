import Canon.Lemmas.Links3.Proofs.Knot.CurveSolidAngle
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.LoopClass

/-!
# The solid angle in the proofs about Birman-Craggs homomorphisms

The proofs about Birman-Craggs homomorphisms have their own solid angle of a closed curve of period
one, as a map from the complement of the curve. Its values are those of the official solid angle.

## Main result

* `Published2.Links.BirmanCraggs.angleMap_eq`
-/

namespace Published2.Links.BirmanCraggs

/-- The solid angle of the proofs is the official one of the same curve, run with period `2π`. -/
theorem angleMap_eq {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K 1) (x : ↥(Set.range K)ᶜ) :
    StableMappingClass.angleMap hK hp x =
      Published3.solidAngle (fun t => K ((2 * Real.pi)⁻¹ * t)) x :=
  Published3.Links.gaussSolidAngle_eq_solidAngle hK hp x

end Published2.Links.BirmanCraggs
