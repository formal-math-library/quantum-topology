/-
Diffeomorphisms of the 3-sphere that keep a hyperbolic knot whose group is its own normaliser.
-/
import Canon.Knot.Complement
import Canon.Knot.Sphere
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.HomeomorphIsometry

/-!
# Symmetries of a hyperbolic knot

The complement of a knot has a complete hyperbolic structure of finite volume, and every isometry
of hyperbolic space that normalises its group lies in the group.  Then a diffeomorphism of the
3-sphere that keeps the knot induces the identity of the group of the knot, up to the choice of a
path.

## Main results

* `FurtherProofs.HaydenSundberg.isRealizedBy_id_of_isometries`
-/

open Hyperbolic Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **Symmetries of a hyperbolic knot.**  If every isometry that normalises the group of the
complete structure on the complement lies in this group, then a diffeomorphism of the 3-sphere that
keeps the knot induces the identity of its group, up to the choice of a path. -/
theorem isRealizedBy_id_of_isometries {K : Knot.Link (𝓡 3) S3 1}
    (S : CompleteStructure K.complement) (hS : S.volume ≠ ⊤)
    (H : ∀ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      S.Γ.map (MulAut.conj g).toMonoidHom = S.Γ → g ∈ S.Γ)
    {f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hf : f '' K.carrier = K.carrier)
    {f₀ : C(K.complement, K.complement)} (hf₀ : ∀ x, (f₀ x : S3) = f x)
    (x : K.complement) :
    FundamentalGroup.IsRealizedBy (MonoidHom.id (FundamentalGroup K.complement x)) f₀ := by
  have hmem : ∀ y, y ∈ K.complement ↔ f y ∈ K.complement := fun y => by
    show y ∉ K.carrier ↔ f y ∉ K.carrier
    conv_rhs => rw [← hf]
    exact f.injective.mem_set_image.not.symm
  let e : K.complement ≃ₜ K.complement := f.toHomeomorph.subtype hmem
  obtain ⟨F, h, hF, hn, hFh⟩ := exists_isometry_of_homeomorph S hS e
  have hx := isRealizedBy_id_of_mem S hF hFh (H h hn) x
  rwa [show f₀ = ⟨e, e.continuous⟩ from ContinuousMap.ext fun y => Subtype.ext (hf₀ y)]

end FurtherProofs.HaydenSundberg

end
