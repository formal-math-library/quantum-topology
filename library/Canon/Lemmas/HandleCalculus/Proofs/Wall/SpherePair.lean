/-
Pairs of spheres whose surgeries are to be compared.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes

/-!
# Pairs of spheres

Two closed simply connected four-manifolds with even forms which become one after a twisted
surgery on a circle are seen there as the surgeries along two spheres with the same classes off
them.  The spheres are first made to cross along fibres, then disjoint, by stabilising.

## Main definitions

* `HandleCalculus.Wall.HasEvenForm`: every square of a second class is even.
* `HandleCalculus.Wall.IsSpherePair`: two sphere tubes with their surgeries.
* `HandleCalculus.Wall.IsCrossed`: the second core meets the first along fibres, finitely often.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Every second homology class of the manifold has even square. -/
def HasEvenForm (W : ClosedFour) : Prop :=
  ∀ Q : LinearMap.BilinForm ℤ (H₂ W.carrier),
    IsHomologyIntersectionForm W.orientation Q → ∀ x, Even (Q x x)

/-- Two sphere tubes `F`, `F'` in the simply connected manifold `M` with simply connected
surgeries `Z`, `Z'` of even form, the same classes lying off either core. -/
structure IsSpherePair (Z Z' M : ClosedFour) (F F' : SphereModel → M.carrier) : Prop where
  simplyConnected : SimplyConnectedSpace M.carrier
  left : SimplyConnectedSpace Z.carrier ∧ HasEvenForm Z
  right : SimplyConnectedSpace Z'.carrier ∧ HasEvenForm Z'
  exchange : ∃ T h, IsExchange Z M T F h
  exchange' : ∃ T h, IsExchange Z' M T F' h
  classesOff_eq : classesOff (sphereCore F) = classesOff (sphereCore F')

/-- The core of `F'` meets that of `F` in the points over `s`, and near each of them it is the
fibre of `F`. -/
def IsCrossed {M : ClosedFour} (F F' : SphereModel → M.carrier)
    (s : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Prop :=
  sphereCore F ∩ sphereCore F' = (fun p => F (p, 0)) '' ↑s ∧
    ∀ p ∈ s, ∃ U, IsOpen U ∧ F (p, 0) ∈ U ∧
      sphereCore F' ∩ U = F '' ({p} ×ˢ univ) ∩ U

end HandleCalculus.Wall
