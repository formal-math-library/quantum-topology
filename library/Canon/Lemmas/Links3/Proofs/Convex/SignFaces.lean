import Canon.Lemmas.LowDimensionalTopology.Tower.SignCells
import Canon.Published2.Arrangement.Cells

/-!
# Faces of sign vectors and unions of closed cells

The order `LowDimensionalTopology.Tower.IsSignFace` on the cells of finitely many affine functions is the
official order of sign vectors, with its arguments exchanged. The sets
`LowDimensionalTopology.Tower.IsSignClosed` are the official unions of closed cells.

## Main results

* `Published3.Links.SignFaces.isSignFace_iff`: the faces of a sign vector.
* `Published3.Links.SignFaces.isSignClosed_iff`: the unions of closed cells.
-/

open LowDimensionalTopology Published2.Arrangement

namespace Published3.Links.SignFaces

/-- **The faces of a sign vector agree.** -/
theorem isSignFace_iff {ι : Type*} {σ τ : ι → SignType} :
    Tower.IsSignFace σ τ ↔ IsFace τ σ :=
  forall_congr' fun _ => or_comm.trans or_iff_not_imp_left

/-- **The unions of closed cells agree.** -/
theorem isSignClosed_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V] {φ : ι → V →ᵃ[ℝ] ℝ}
    {Y : Set V} : Tower.IsSignClosed φ Y ↔ IsSubcomplex φ Y :=
  forall₃_congr fun _ _ _ => imp_congr_left isSignFace_iff

end Published3.Links.SignFaces
