import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffinePerfect
import Canon.Lemmas.DerivedGeometry.Proofs.PointPerfect
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ObstructionModel

/-!
# The model of the positive deformations is a perfect Artin stack

The self-intersection of a point of the affine line is a fibre product of perfect Artin stacks
over one.

## Main results

* `LanglandsStatement.isPerfectArtinStack_obstructionModel`
-/

universe u

open CategoryTheory DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- **The self-intersection of a point of the affine line is a perfect Artin stack.** -/
theorem isPerfectArtinStack_obstructionModel
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))).obj) :
    Prestack.IsPerfectArtinStack (k := k)
      ⟨pathFibreProduct o o, (leftFibrations_isPostnikovLocal_obstructionModel o).1⟩ := by
  have := quasicategory_dgAlgebra k
  let o' : Prestack.point k ⟶
      Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k)) :=
    ObjectProperty.homMk o
  exact Prestack.fibreProduct.isPerfectArtinStack (isCoCartesianFamily_moduleFamilyProj k) o' o'
    (Prestack.isPerfectArtinStack_pointPrestack k) (Prestack.isPerfectArtinStack_pointPrestack k)
    (Prestack.isPerfectArtinStack_spec _)

end LanglandsStatement

end
