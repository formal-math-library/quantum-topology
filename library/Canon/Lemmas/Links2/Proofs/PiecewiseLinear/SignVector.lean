/-
Sign vectors of affine functions: the notions of the proofs and the official ones.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.Triangulate
import Canon.Published2.Arrangement.SignVector

/-!
# Sign vectors

The proofs record the cell of a point in an arrangement of hyperplanes by `Canon.signVector`, for a
finite set of continuous affine functions, and compare cells by `Canon.IsSignFace`.  The official
notions are `Published2.Arrangement.signVector` and `Published2.Arrangement.IsFace`.

## Main results

* `Published2.Links.SignVector.signVector_eq`: the sign vectors agree.
* `Published2.Links.SignVector.isSignFace_iff`: the face orders agree.
-/

namespace Published2.Links.SignVector

/-- The sign vector of a point with respect to a finite set of continuous affine functions is the
official one of the family of its members. -/
theorem signVector_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Finset (E →ᴬ[ℝ] ℝ)) (y : E) :
    Canon.signVector L y =
      Published2.Arrangement.signVector (fun ℓ : L => (ℓ : E →ᴬ[ℝ] ℝ).toAffineMap) y :=
  rfl

/-- The two face orders on sign vectors are the same. -/
theorem isSignFace_iff {ι : Type*} {σ τ : ι → SignType} :
    Canon.IsSignFace σ τ ↔ Published2.Arrangement.IsFace σ τ :=
  forall_congr' fun _ => or_iff_not_imp_left

end Published2.Links.SignVector
