/-
The points of a link beside a Hopf link.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.StrandDisk

/-!
# Links beside Hopf links

## Main result

* `FurtherProofs.SingularCube.carrier_arcLink_hopfBall`
-/

open Metric Set SingularInstanton
open scoped Manifold

namespace FurtherProofs.SingularCube

/-- The points of a link beside a Hopf link. -/
theorem carrier_arcLink_hopfBall {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {K : Knot.Link (𝓡 3) M n} (B : HopfBall K) :
    B.arcLink.link.carrier = K.carrier ∪
      ((range fun θ => B (ballCircle θ)) ∪ (fun w => B (ballDisk w)) '' sphere 0 1) := by
  refine (carrier_arcLink B.meridianDisk).trans ?_
  rw [← union_assoc]
  refine congrArg (· ∪ _) ?_
  ext x
  simp only [Knot.Link.carrier, mem_iUnion, mem_union, Fin.exists_fin_succ', B.link_last,
    B.link_castSucc]
  rfl

end FurtherProofs.SingularCube
