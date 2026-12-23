/-
The orthonormal frames of a tangential structure are those of its vector bundle.
-/
import Canon.CobordismProgram.Collapse.Proofs.ClassValue
import Canon.Lemmas.CobordismProgram.Theta.Riemannian
import Canon.Topology.UnitSphereBundle

/-!
# Frames of a tangential structure and the orthonormal frame bundle

A tangential structure `θ`, a map of a space `X` to the Grassmannian of the `d`-planes of `ℝ^∞`, has
the vector bundle `TangentialFibre θ` with inner product over `X`.
`CobordismProgram.Collapse.Frames θ` is the space of the orthonormal frames of its fibres.
The official orthonormal frame bundle of a vector bundle with inner product is the first component
of `VectorBundle.frameAndSphereBundle`.

## Main results

* `Published2.Links.Frames.framesHomeo`: the frames of `θ` are the total space of the official frame
  bundle of `TangentialFibre θ`.
* `Published2.Links.Frames.proj_framesHomeo`, `Published2.Links.Frames.framesHomeo_smul`: the
  homeomorphism respects the projections to `X` and the actions of the orthogonal group.
-/

open CobordismProgram CobordismProgram.Collapse

namespace Published2.Links.Frames

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- **The frames of a tangential structure are its orthonormal frame bundle**: the space `Frames θ`
is homeomorphic to the total space of the principal bundle in `VectorBundle.frameAndSphereBundle` of
the vector bundle `TangentialFibre θ`, for every tangential structure `θ`. -/
noncomputable def framesHomeo :
    Frames θ ≃ₜ (VectorBundle.frameAndSphereBundle d (TangentialFibre θ)).1.TotalSpace :=
  Homeomorph.refl _

/-- The homeomorphism lies over the identity of `X`. -/
theorem proj_framesHomeo (p : Frames θ) :
    (VectorBundle.frameAndSphereBundle d (TangentialFibre θ)).1.proj (framesHomeo θ p) = p.proj :=
  rfl

/-- The homeomorphism commutes with the actions of the orthogonal group. -/
theorem framesHomeo_smul (g : Matrix.orthogonalGroup (Fin d) ℝ) (p : Frames θ) :
    framesHomeo θ (g • p) = g • framesHomeo θ p :=
  rfl

end Published2.Links.Frames
