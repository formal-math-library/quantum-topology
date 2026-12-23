import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Published.VecG.GradingOfHom
import Canon.Published.VecG.SingleTensorIso

/-!
# Gradings of the category of graded vector spaces, in two forms

The isomorphism `δ_g ⊗ δ_h ≅ δ_{gh}` of `Vec_G^ω`, its grading by a group `Z` that belongs to a
homomorphism `G →* Z` and the components of this grading are written in the library twice. The two
versions are equal.

## Main results

* `Published.Links.VecG.singleTensorIso_eq`: the isomorphisms are equal.
* `Published.Links.VecG.gradingOfHom_eq`: the gradings are equal.
* `Published.Links.VecG.fibre_eq_component`: the components are equal.
-/

universe u v w

namespace Published.Links.VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {Z : Type w} [Group Z]

/-- The isomorphism `TensorCat.VecG.singleTensorIso` of `δ_g ⊗ δ_h` with `δ_{gh}` is the
isomorphism `Published.VecG.singleTensorIso` of `δ_g ⊗ δ_h` with `δ_m` for `m = gh`. -/
theorem singleTensorIso_eq (g h : G) :
    TensorCat.VecG.singleTensorIso (k := k) (ω := ω) g h =
      Published.VecG.singleTensorIso (rfl : g * h = g * h) :=
  rfl

/-- The grading `TensorCat.VecG.gradingOfHom` of `Vec_G^ω` that belongs to a homomorphism is the
grading `Published.VecG.gradingOfHom`. -/
theorem gradingOfHom_eq [Nontrivial k] (φ : G →* Z) :
    TensorCat.VecG.gradingOfHom (k := k) (ω := ω) φ = Published.VecG.gradingOfHom φ :=
  rfl

/-- The class `TensorCat.VecG.fibre` of graded vector spaces is the class
`Published.VecG.supportedOn` of the graded vector spaces supported on a fibre of the
homomorphism. -/
theorem fibre_eq_supportedOn (φ : G →* Z) (z : Z) :
    TensorCat.VecG.fibre (k := k) (ω := ω) φ z = Published.VecG.supportedOn (φ ⁻¹' {z}) :=
  rfl

/-- The class `TensorCat.VecG.fibre` of graded vector spaces is the component of the grading
`Published.VecG.gradingOfHom`. -/
theorem fibre_eq_component [Nontrivial k] (φ : G →* Z) (z : Z) :
    TensorCat.VecG.fibre (k := k) (ω := ω) φ z = (Published.VecG.gradingOfHom φ).component z :=
  rfl

end Published.Links.VecG
