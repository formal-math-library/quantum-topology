/-
Necks around surfaces as coverings of necks around surfaces of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Banded

/-!
# Necks as coverings

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsModel K G v`: the neck is a covering of a neck around a
  surface of genus two.
-/

open scoped Manifold
open Set Function Manifold

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

/-- The neck is the covering of a neck of genus two which turns across a band.  The coordinate in
the plane is changed by a map `v` of the surface to the circle, which is trivial or turns across a
band on which the bundle is not trivial. -/
structure SurfaceNeck.IsModel (K : SurfaceNeck) (B : BandedSurface) {k : ℕ} [NeZero k]
    (G : B.piece isPlaneFun_one k → K.piece) (v : K → ℂ) : Prop where
  isPart : Piece.IsPart G
  surjective : Surjective G
  plane_eq (x : B.piece isPlaneFun_one k) : K.plane (G x) = (B.base isPlaneFun_one k x).proj.1 /
    (B.base isPlaneFun_one k x).root * v (K.base (G x)).2
  base_eq (x y : B.piece isPlaneFun_one k) :
    (B.base isPlaneFun_one k x).proj.2 = (B.base isPlaneFun_one k y).proj.2 →
    (B.base isPlaneFun_one k x).root = (B.base isPlaneFun_one k y).root →
      (K.base (G x)).2 = (K.base (G y)).2
  eq_one_or : v = 1 ∨ ∃ (e : ℝ × ℝ → K) (m : ℤ), IsAnnularBand (𝓡 2) e ∧
    v = (fun s => (dualMap e s : ℂ)) ∧ Odd m ∧ HasDegree K.right (fun t => e (t, 0)) m

end FurtherProofs.PropertyP
