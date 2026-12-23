/-
Lifts of isometries of hyperbolic 3-space to matrices.
-/
import Canon.Lemmas.ExtendedBloch.CuspVectors
import Canon.Published3.Hyperbolic.IsometryGroup

/-!
# Lifts of isometries of hyperbolic 3-space to matrices

* `Published3.Links.ProjectiveLift.coe_ofHom`: the lift up to sign of a homomorphism to the
  orientation-preserving isometries is its composite with the isomorphism to `PSL(2, ℂ)`.
-/

namespace Published3.Links.ProjectiveLift

open _root_.Hyperbolic Matrix

/-- **The lift up to sign is the isomorphism with `PSL(2, ℂ)`**: the class of the matrix that is
chosen for the isometry `f x` is the element that the isomorphism gives.  The isometries with a
matrix are those that preserve the orientation, by `Published3.Hyperbolic.range_moebius`. -/
theorem coe_ofHom {G : Type*} [Group G] (f : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hf : ∀ x, f x ∈ orientationPreserving) (x : G) :
    ((CuspChains.ProjectiveLift.ofHom f hf).toFun x : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      Published3.Hyperbolic.isometryEquiv.symm
        ⟨f x, Published3.Hyperbolic.range_moebius.le (hf x)⟩ :=
  (MulEquiv.eq_symm_apply _).2 (Subtype.ext (CuspChains.ProjectiveLift.moebius_ofHom f hf x))

end Published3.Links.ProjectiveLift
