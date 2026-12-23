/-
Faces of sign vectors: the notion of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Cells
import Canon.Published2.Arrangement.SignVector

/-!
# Faces of sign vectors

The proofs cut the cone over a complex into cells by the signs of finitely many functions, and order
the sign vectors by `Canon.Stellar.IsFace`: each sign is zero or agrees.  This is the official face
order of sign vectors.

## Main results

* `Published2.Links.Arrangement.isFace_iff`: the two orders agree.
* `Published2.Links.Arrangement.signs_eq_signVector`: for affine functions the sign vectors agree.
-/

namespace Published2.Links.Arrangement

/-- One sign vector is a face of another in the sense of the proofs exactly when it is one
officially, for all sign vectors. -/
theorem isFace_iff {ι : Type*} (σ τ : ι → SignType) :
    Canon.Stellar.IsFace σ τ ↔ Published2.Arrangement.IsFace σ τ :=
  forall_congr' fun _ => or_iff_not_imp_left

/-- The sign vector of the proofs, of the coordinates and a family of functions, is the official one
when the functions are affine. -/
theorem signs_eq_signVector {V κ : Type*} (F : κ → (V → ℝ) →ᵃ[ℝ] ℝ) (x : V → ℝ) :
    Canon.Stellar.signs (fun k => F k) x =
      Published2.Arrangement.signVector
        (Sum.elim (fun v => (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap) F) x := by
  funext i
  cases i <;> rfl

end Published2.Links.Arrangement
