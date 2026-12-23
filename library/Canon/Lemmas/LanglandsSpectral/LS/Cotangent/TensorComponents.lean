import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComponentsFunctor
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Components given by a tensor product

On an affine curve the deformations of a local system over `K ⊕ V` have components and
automorphisms of the form `M ⊗ V`, for vector spaces `M` that are not finite-dimensional, so
they are not corepresented before gluing.  Such an identification is a family of bijections
natural in `V`; a map of left fibrations is compatible with it when it is given by a linear map.

## Main definitions

* `LanglandsSpectral.IsTensorComponents`, `LanglandsSpectral.IsTensorComponentsMap`.
-/

universe v u

open CategoryTheory Simplicial SSet InfinityCat TensorProduct

noncomputable section

namespace LanglandsSpectral

variable {K : Type u} [CommRing K] {C : Type (u + 1)} [Category.{u} C]
  {D D' : Over (nerve C : SSet.{u + 1})} (T : ModuleCat.{u} K ⥤ C) (M M' : ModuleCat.{u} K)

/-- The bijections identify the components of `D` on the objects `T V` with `M ⊗ V`, naturally
in `V`. -/
def IsTensorComponents (φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ π₀ (objectFibre D (T.obj V))) :
    Prop :=
  ∀ (V V' : ModuleCat.{u} K) (f : V ⟶ V') (t : M ⊗[K] V)
    (x : (objectFibre D (T.obj V)) _⦋0⦌) (x' : (objectFibre D (T.obj V')) _⦋0⦌),
    π₀.mk x = φ V t → Transports (arrowClass (T.map f)) x x' →
      π₀.mk x' = φ V' (LinearMap.lTensor M f.hom t)

variable {T M M'}

/-- The map `r` of left fibrations is given by the linear map `ρ` through identifications with
tensor products. -/
def IsTensorComponentsMap (r : D ⟶ D') (ρ : M ⟶ M')
    (φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ π₀ (objectFibre D (T.obj V)))
    (φ' : ∀ V : ModuleCat.{u} K, M' ⊗[K] V ≃ π₀ (objectFibre D' (T.obj V))) : Prop :=
  ∀ (V : ModuleCat.{u} K) (t : M ⊗[K] V),
    SSet.mapπ₀ (overFibreMap r (objectVertex (T.obj V))) (φ V t) =
      φ' V (LinearMap.rTensor V ρ.hom t)

/-- The identification is an isomorphism with the functor of components. -/
theorem IsTensorComponents.map_apply (hD : leftFibrations D.hom)
    {φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ π₀ (objectFibre D (T.obj V))}
    (h : IsTensorComponents T M φ) {V V' : ModuleCat.{u} K} (f : V ⟶ V') (t : M ⊗[K] V) :
    (T ⋙ componentsFunctor hD).map f (φ V t) = φ V' (LinearMap.lTensor M f.hom t) := by
  obtain ⟨x, hx⟩ := π₀.mk_surjective (φ V t)
  obtain ⟨x', hx'⟩ := Transports.exists_right hD (arrowClass (T.map f)) x
  rw [← h V V' f t x x' hx hx', ← hx]
  exact componentsFunctor_map_mk hD (T.map f) hx'

end LanglandsSpectral

end
