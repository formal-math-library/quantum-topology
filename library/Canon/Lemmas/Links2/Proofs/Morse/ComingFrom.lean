/-
The points of the middle surface whose orbits come from a zero: the notion of the proofs and the
official one.
-/
import Canon.Lemmas.Links2.Proofs.Morse.FlowLimits
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems.Planar
import Canon.Published2.Morse.Graph

/-!
# The points of the middle surface whose orbits come from a zero

The proofs identify the complement of the two graphs of a Heegaard flow with the product of a
surface and the line, and collect the points of the surface over which the lines come from a zero
`p` of the field.  At every height the surface lies in the three-manifold, and there these points
form the official `α`-curve of `p`.

## Main results

* `Published2.Links.Morse.image_comingFrom`
-/

open Set Published2.Morse
open scoped Manifold

namespace Published2.Links.Morse

/-- The copy at the height `s` of the set of the points over which the lines come from `p` is the
official `α`-curve of `p` on the copy of the surface, for all points `p`. -/
theorem image_comingFrom {M : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow M}
    (m : H.MiddleSurface) (p : M.carrier) (s : ℝ) :
    (fun z => m.collar (z, s)) '' m.comingFrom p =
      alphaCurve (I := 𝓡 3) H.field (range fun z => m.collar (z, s)) p := by
  have key : m.comingFrom p =
      (fun z => m.collar (z, s)) ⁻¹' unstableManifold (I := 𝓡 3) H.field p := ext fun z => by
    rw [mem_preimage, mem_unstableManifold_iff_tendsto (I := 𝓡 3)
      (H.contMDiff_field.of_le (by simp)) H.isFlow.map_zero H.isFlow.isIntegralCurve,
      m.collar_eq_flow, H.toLinearZeroFlow.tendsto_atBot_flow_iff]
    simp only [← m.collar_eq_flow]
    rfl
  rw [key]
  exact image_preimage_eq_inter_range

end Published2.Links.Morse
