/-
Wall's theorem on stable diffeomorphism, assembled.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelGood
import Canon.Lemmas.HandleCalculus.Proofs.Wall.PairStable
import Canon.Lemmas.HandleCalculus.Proofs.Wall.PlanesStable
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.GoodPushed

/-!
# Simply connected manifolds with one form are stably diffeomorphic

A simply connected closed manifold is stably a sum of planes; two of them with one form are joined
by pairs of spheres, whose intersections are removed one by one.

## Main results

* `HandleCalculus.Wall.IsSpherePair.isStablyDiffeomorphic`: pairs of spheres.
* `HandleCalculus.Wall.isStablyDiffeomorphic_of_formsIsometric`: Wall's theorem.
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {X Y : ClosedFour} [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier]

/-- **The two manifolds of a pair of spheres are stably diffeomorphic.** -/
theorem IsSpherePair.isStablyDiffeomorphic {Z Z' M : ClosedFour} {F F' : SphereModel → M.carrier}
    (h : IsSpherePair Z Z' M F F') : Z.IsStablyDiffeomorphic Z' :=
  isStablyDiffeomorphic_of_spherePair
    (fun _ _ _ _ _ _ h hodd hs hne => h.exists_whitneyStep_of_odd hodd hs hne)
    (fun _ _ _ _ _ h _ hd => h.isStablyDiffeomorphic_of_disjoint hd) h

/-- **Wall's theorem**: simply connected closed manifolds with isometric forms are stably
diffeomorphic. -/
theorem isStablyDiffeomorphic_of_formsIsometric (e : FormsIsometric X Y) :
    X.IsStablyDiffeomorphic Y :=
  isStablyDiffeomorphic_of_planesStable isPlanesStable_of_simplyConnected
    isPlanesStable_of_simplyConnected e fun _ _ _ _ _ h => h.isStablyDiffeomorphic

end HandleCalculus.Wall
