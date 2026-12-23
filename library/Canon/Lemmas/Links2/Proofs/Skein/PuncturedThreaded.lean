/-
The skein algebra of the once-punctured torus and its threaded curves.
-/
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Lemmas.Links2.Proofs.Skein.PuncturedLine
import Canon.Lemmas.Links2.Proofs.Skein.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.EvenTransfer
import Canon.Lemmas.Surface.PointPush.Torus
import Canon.Published2.PuncturedTorus.Threaded

/-!
# Threaded curves of the once-punctured torus

The half turn of both circles identifies the once-punctured torus of the proofs with the official
one, with their orientations, and so their skein algebras.  It takes the class of a curve to the
class of its image, and the threaded element `(p, q)_T` of the proofs to the official one, for all
pairs of integers.

## Main results

* `Published2.Links.TorusCurves.puncturedSkeinEquiv`: the skein algebras are isomorphic.
* `Published2.Links.TorusCurves.puncturedSkeinEquiv_curve`: the classes of the curves agree.
* `Published2.Links.TorusCurves.puncturedSkeinEquiv_puncturedThreaded`: the threaded elements agree.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.TorusCurves

open Canon.Skein.Torus (puncture punctured puncturedOrientation puncturedThreaded)

/-- The half turn of both circles, as a diffeomorphism of the two once-punctured tori. -/
def halfTurnDiffeomorph :
    punctured ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Surface.puncturedTorus where
  toEquiv := halfTurn.toEquiv
  contMDiff_toFun := by
    rw [Manifold.contMDiff_opens_iff]
    exact (contMDiff_mul_left (a := puncture)).comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [Manifold.contMDiff_opens_iff]
    exact (contMDiff_mul_left (a := puncture⁻¹)).comp contMDiff_subtype_val

/-- The half turn preserves the orientations, which are restricted from that of the torus. -/
theorem preserves_halfTurn : (Manifold.Orientation.ofOther puncturedOrientation).Preserves
    (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) halfTurnDiffeomorph := by
  have h : Manifold.Orientation.ofOther puncturedOrientation =
      Surface.torusOrientation.restrictOpens punctured := by
    rw [← Manifold.Orientation.ofOther_toOther (Surface.torusOrientation.restrictOpens punctured),
      Manifold.Orientation.toOther_restrictOpens, TorusOrientation.toOther_torusOrientation]
    rfl
  rw [h]
  exact Manifold.Orientation.preserves_restrictOpens_of_eq contMDiff_mul_left
    (fun x => (Torus.mulLeft_mem_diffeoGroup puncture).1.1.2.2 x) fun _ => rfl

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **The skein algebras of the once-punctured torus**: links are thickened and carried along the
half turn. -/
def puncturedSkeinEquiv : Canon.SkeinAlgebra puncturedOrientation R A ≃ₐ[R]
    Skein.SkeinAlgebra (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) R A :=
  (Skein.OtherBridge.skeinAlgebraEquiv R A (Manifold.Orientation.ofOther puncturedOrientation)
    (by simp)).trans (Skein.SkeinAlgebra.mapAlgEquiv halfTurnDiffeomorph preserves_halfTurn)

/-- The class of a simple closed curve goes to the official class of its image. -/
theorem puncturedSkeinEquiv_curve (γ : Canon.SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) :
    puncturedSkeinEquiv A (Canon.SkeinAlgebra.mk puncturedOrientation R A γ.flatLift) =
      Skein.curveClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) R A
        (halfTurn '' γ.range) := by
  have h := Skein.OtherBridge.algEquivOfThickens_skein
    (Manifold.Orientation.ofOther puncturedOrientation) (R := R) (A := A) _
    (Skein.OtherBridge.skeinModuleEquiv_mk
      (Skein.thickenedOrientation (Manifold.Orientation.ofOther puncturedOrientation))
      (Skein.OtherBridge.finrank_thickening (by simp)) R A) γ
  refine (congrArg (Skein.SkeinAlgebra.mapAlgEquiv halfTurnDiffeomorph preserves_halfTurn)
    h).trans ?_
  exact Skein.SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint _ _
    (fun _ => BoundarylessManifold.isInteriorPoint) _

/-- **The threaded curves agree**: the isomorphism takes the threaded element at `(p, q)` of the
proofs to the official one, for all integers `p` and `q`. -/
theorem puncturedSkeinEquiv_puncturedThreaded (p q : ℤ) :
    puncturedSkeinEquiv A (puncturedThreaded A p q) =
      Published2.PuncturedTorus.threaded
        (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) R A (p, q) := by
  rw [puncturedThreaded, Published2.PuncturedTorus.threaded]
  split_ifs with h
  · rw [h, Nat.cast_zero, Polynomial.Chebyshev.C_zero]
    exact (map_ofNat (puncturedSkeinEquiv A) 2).trans (map_ofNat (Polynomial.aeval _) 2).symm
  · refine (Polynomial.aeval_algHom_apply (puncturedSkeinEquiv A).toAlgHom _ _).symm.trans ?_
    refine congrArg (fun x => Polynomial.aeval x _) ?_
    exact (puncturedSkeinEquiv_curve A _).trans (congrArg _ (image_puncturedLine _ _ _))

end Published2.Links.TorusCurves
