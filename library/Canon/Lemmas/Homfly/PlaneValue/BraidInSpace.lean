/-
Closures of braids in the annulus, seen in three-space.
-/
import Canon.Lemmas.Homfly.PlaneValue.OfFramedLink
import Canon.Lemmas.Homfly.Satellite.ClosureSatellite

/-!
# Closures of braids seen in space

The closure of a braid in the annulus lies in the solid torus around the core.  In three-space it is
the closed braid around the vertical axis, with the vertical field.

## Main results

* `Homfly.pushMap_braidClosure_eq_mk`: the class of the closed braid in the skein of the plane.
-/

noncomputable section

namespace Homfly

open Set Annulus
open Braid (BraidGroup IsClosedBraidFrom)
open scoped Manifold

/-- **The closure of a braid is the closed braid.**  The inclusion of the thickened annulus into
space takes the closure of the braid of the word `w` to the closed braid of `w` with the vertical
field. -/
theorem pushMap_braidClosure_eq_mk {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) (hb : Braid.IsBraided L) :
    ClosedSkein.pushMap isEmbeddingFamily_id_univ x v z
        (fun _ => braidClosure x v z (BraidGroup.mk n (FreeGroup.mk w))) =
      ClosedSkein.mk x v z (ofFramedLink (Braid.upright L hb)) := by
  rw [pushMap_eq_proj_of_id mem_interior_univ, ← mk_ofFramedLink_upright h hb]
  rfl

end Homfly
