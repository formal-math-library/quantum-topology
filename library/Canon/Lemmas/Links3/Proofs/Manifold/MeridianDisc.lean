import Canon.Lemmas.Links3.Proofs.Manifold.PortSolidTorus
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Models.FirstHomology
import Canon.Published2.SolidTorus.Boundary

/-!
# The solid torus with the disc first

Some proofs write the solid torus as `D² × S¹`, with `D²` the closed unit disc of `ℂ`.  The exchange
of the two factors is a homeomorphism to the official solid torus.  It carries the spanning disc
`D² × {1}` to the meridian disc, and its boundary circle is the meridian.

## Main results

* `exchange`: the solid torus.
* `swap_bdryIncl`: its boundary torus.
* `image_spanningDisc`, `standardTorus_disc`: the disc.
* `swap_meridian`: its boundary.
-/

noncomputable section

namespace Published3.Links.MeridianDisc

/-- **The solid torus**: the homeomorphism `(z, w) ↦ (w, (re z, im z))` from `D² × S¹` to the
official solid torus. -/
def exchange : FirstHomology.ClosedSolidTorus ≃ₜ SolidTorus :=
  (Homeomorph.prodComm _ _).trans solidTorusHomeomorph

/-- **The inclusion of the boundary torus** is the official one, with the factors exchanged on both
sides. -/
theorem swap_bdryIncl (x : Circle × Circle) :
    (FirstHomology.bdryIncl x).swap = Published2.SolidTorus.boundaryMap x.swap :=
  rfl

/-- **The spanning disc** is the meridian disc over `1`. -/
theorem image_spanningDisc :
    exchange '' Manifold3.SolidTorus.spanningDisc = Set.range (SolidTorus.meridianDisc 1) := by
  ext p
  constructor
  · rintro ⟨⟨z, w⟩, rfl, rfl⟩
    exact ⟨closedDiscHomeomorph z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(closedDiscHomeomorph.symm z, 1), rfl,
      congrArg (SolidTorus.meridianDisc 1) (closedDiscHomeomorph.apply_symm_apply z)⟩

/-- **The disc `z ↦ (z, 1)`** that spans the standard torus of the open solid torus `ℂ × S¹` is the
meridian disc over `1`, followed by the inclusion of `D² × S¹` in `ℂ × S¹`. -/
theorem standardTorus_disc (z : Metric.closedBall (0 : ℂ) 1) :
    Manifold3.StandardTorus.disc z =
      Prod.map Subtype.val id
        (exchange.symm (SolidTorus.meridianDisc 1 (closedDiscHomeomorph z))) :=
  (congrArg (Prod.map Subtype.val id) (exchange.symm_apply_apply (z, 1))).symm

/-- **The meridian** is the boundary circle of the spanning disc, with its parametrisation. -/
theorem swap_meridian (u : Circle) :
    (Manifold3.SolidTorus.meridian u).1.swap =
      Published2.SolidTorus.boundaryMap (Published2.SolidTorus.meridian 1 u) :=
  rfl

end Published3.Links.MeridianDisc
