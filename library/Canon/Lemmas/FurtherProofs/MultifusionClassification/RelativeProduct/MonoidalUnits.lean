/-
An isomorphism of monoidal functors respects units if it respects tensor products.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Isomorphisms of monoidal functors and units

An isomorphism of monoidal functors that respects tensor products respects units.
-/

open CategoryTheory MonoidalCategory

namespace FurtherProofs.RelativeProduct

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- An isomorphism of monoidal functors that respects tensor products respects units. -/
theorem unit_of_tensor (α : F ≅ G) (h : Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) ≫
      α.hom.app (𝟙_ C ⊗ 𝟙_ C) = (α.hom.app (𝟙_ C) ⊗ₘ α.hom.app (𝟙_ C)) ≫
        Functor.LaxMonoidal.μ G (𝟙_ C) (𝟙_ C)) :
    Functor.LaxMonoidal.ε F ≫ α.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε G := by
  have e : (Functor.LaxMonoidal.ε F ≫ α.hom.app (𝟙_ C)) ▷ G.obj (𝟙_ C) =
      Functor.LaxMonoidal.ε G ▷ G.obj (𝟙_ C) := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom),
      ← Functor.LaxMonoidal.left_unitality, ← cancel_epi (𝟙_ D ◁ α.hom.app (𝟙_ C)),
      leftUnitor_naturality, Functor.LaxMonoidal.left_unitality F, comp_whiskerRight,
      Category.assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc, ← reassoc_of% h]
    simp
  have h' := whisker_exchange (Functor.LaxMonoidal.ε F ≫ α.hom.app (𝟙_ C))
    (Functor.LaxMonoidal.ε G)
  rw [e, whisker_exchange, cancel_mono] at h'
  exact ((whiskerRight_iff _ _).1 h').symm

end FurtherProofs.RelativeProduct
