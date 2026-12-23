import Canon.InfinityCat.SymmetricMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Transformations acting on simplicial sets of maps

A transformation `M ⊗ Δ[1] ⟶ M'` gives one on the maps from a fixed simplicial set into `M`.

## Main results

* `InfinityCat.postTransform`, with its two ends and its naturality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {Z M M' : SSet.{u}}

/-- A transformation `M ⊗ Δ[1] ⟶ M'` acts on the maps into `M`. -/
noncomputable def postTransform (Λ : M ⊗ Δ[1] ⟶ M') :
    (ihom Z).obj M ⊗ Δ[1] ⟶ (ihom Z).obj M' :=
  MonoidalClosed.curry ((α_ _ _ _).inv ≫ (ihom.ev Z).app M ▷ _ ≫ Λ)

theorem postTransform_comp {M'' : SSet.{u}} (Λ : M ⊗ Δ[1] ⟶ M') (φ : M' ⟶ M'') :
    postTransform Λ ≫ (ihom Z).map φ = postTransform (Λ ≫ φ) := by
  simp [postTransform, ← MonoidalClosed.curry_natural_right, Category.assoc]

theorem postTransform_fst (φ : M ⟶ M') :
    postTransform (fst M Δ[1] ≫ φ) = fst ((ihom Z).obj M) Δ[1] ≫ (ihom Z).map φ := by
  apply MonoidalClosed.uncurry_injective
  rw [postTransform, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_eq ((ihom Z).map φ)]
  ext n x
  rfl

theorem postTransform_whiskerRight {M₀ : SSet.{u}} (g : M ⟶ M₀) (Λ : M₀ ⊗ Δ[1] ⟶ M') :
    postTransform (g ▷ Δ[1] ≫ Λ) = (ihom Z).map g ▷ Δ[1] ≫ postTransform Λ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, postTransform, postTransform,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  ext n x
  rfl

theorem ι₀_postTransform (Λ : M ⊗ Δ[1] ⟶ M') :
    ι₀ ≫ postTransform (Z := Z) Λ = (ihom Z).map (ι₀ ≫ Λ) := by
  apply MonoidalClosed.uncurry_injective
  rw [postTransform, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq ((ihom Z).map (ι₀ ≫ Λ))]
  ext n x
  rfl

theorem ι₁_postTransform (Λ : M ⊗ Δ[1] ⟶ M') :
    ι₁ ≫ postTransform (Z := Z) Λ = (ihom Z).map (ι₁ ≫ Λ) := by
  apply MonoidalClosed.uncurry_injective
  rw [postTransform, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq ((ihom Z).map (ι₁ ≫ Λ))]
  ext n x
  rfl

/-- A vertex of a product with the interval is at one of the two ends. -/
theorem vertex_eq_ι₀_or_ι₁ {K : SSet.{u}} (x : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    x = (ι₀ : K ⟶ K ⊗ Δ[1]).app _ x.1 ∨ x = (ι₁ : K ⟶ K ⊗ Δ[1]).app _ x.1 := by
  rcases Fin.exists_fin_two.1 ⟨stdSimplex.obj₀Equiv x.2, rfl⟩ with h | h
  · exact Or.inl (Prod.ext rfl (stdSimplex.obj₀Equiv.injective (h.trans rfl)))
  · exact Or.inr (Prod.ext rfl (stdSimplex.obj₀Equiv.injective (h.trans rfl)))

end InfinityCat
