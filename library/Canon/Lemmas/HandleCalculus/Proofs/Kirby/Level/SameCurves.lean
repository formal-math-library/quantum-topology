/-
Links with the same curves and framings.
-/
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension

/-!
# Links with the same curves and framings

## Main results

* `HandleCalculus.isIsotopicVia_of_curve_eq`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus

/-- Links with the same curves and framings along a bijection are isotopic along it. -/
theorem isIsotopicVia_of_curve_eq {U U' : SpatialFramedLink}
    (e : Fin U.numComponents ≃ Fin U'.numComponents) (hc : ∀ l, U'.curve (e l) = U.curve l)
    (hv : ∀ l, U'.framing (e l) = U.framing l) : U.IsIsotopicVia U' e :=
  SpatialFramedLink.isIsotopicVia_of_family (F := U) (G := U') e (H := fun l _ => U.curve l)
    (W := fun l _ => U.framing l) (fun l => (U.smooth l).comp contDiff_snd)
    (fun l => (U.isFraming l).smooth.comp contDiff_snd) (fun l _ => U.periodic l)
    (fun l _ => U.deriv_ne_zero l) (fun _ => U.eq_imp) (fun l _ => U.isFraming l) (fun _ => rfl)
    (fun _ => rfl) (fun l => (hc l).symm) fun l => (hv l).symm

end HandleCalculus

end
