import Canon.Published2.LocalCoefficients.Tensor

/-!
# Pairings of systems of local coefficients

## Main definition

* `Published2.LocalCoefficients.pairing m hm`: a bilinear pairing of the fibres of two systems that
  is compatible with the paths, as a map from the tensor product of the systems.
-/

universe u v w w'

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  {L : LocalSystem.{u, v, w} R X} {M : LocalSystem.{u, v, w'} R X}
  {N : LocalSystem.{u, v, max w w'} R X}

/-- The map from `L ⊗ M` to `N` that is given by a bilinear pairing of the fibres over every point,
if the paths of the space respect the pairing. -/
def pairing (m : ∀ x, L.obj x →ₗ[R] M.obj x →ₗ[R] N.obj x)
    (hm : ∀ {x y} (γ : x ⟶ y) a b, m y (L.map γ a) (M.map γ b) = N.map γ (m x a b)) :
    tensor L M ⟶ N where
  app x := ModuleCat.ofHom (TensorProduct.lift (m x))
  naturality _ _ γ := ModuleCat.hom_ext (TensorProduct.ext' fun a b => hm γ a b)

end Published2.LocalCoefficients
