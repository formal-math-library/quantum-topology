/-
The graded pieces of the truncated quantum group of `sl₂` are images of the official ones.
-/
import Canon.Bridge.Proofs.HenningsSmall.GradedAlgebra
import Canon.Lemmas.Links2.Proofs.QuantumGroup.TruncatedGrading

/-!
# The graded pieces of `U_q(sl₂) / (E^ℓ, F^ℓ)`

`UqSl2.TruncU.piece q ℓ d` is the part of degree `d` of the truncated quantum group of `sl₂`.  It is
the image of the part of degree `d` of the official quantum group.

## Main statements

* `Published2.Links.QuantumGroup.piece_eq_map`
-/

noncomputable section

universe u

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup

/-- **The graded pieces agree**: the part of degree `d` of the truncated quantum group is the image
of the official part of degree `d`, under the isomorphism `e` of `UqSl2.U q` with the official
algebra and the quotient map.  Such an isomorphism exists exactly when `q² ≠ 1`. -/
theorem piece_eq_map {k : Type u} [Field k] {q : kˣ} (ℓ : ℕ)
    {e : UqSl2.U q ≃ₐ[k] Uq k q (RootDatum.rootLattice CartanDatum.slTwo)}
    (he : ∀ g, e (UqSl2.gen g) = slTwoGen q g) (d : ℤ) :
    UqSl2.TruncU.piece q ℓ d =
      (slTwoPart q d).map ((UqSl2.toTrunc q ℓ).comp e.symm.toAlgHom).toLinearMap := by
  ext x
  rw [UqSl2.TruncU.mem_piece, isHom_iff ℓ he, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e u, hu, congrArg (UqSl2.toTrunc q ℓ) (e.symm_apply_apply u)⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, by rwa [e.apply_symm_apply], rfl⟩

end Published2.Links.QuantumGroup
