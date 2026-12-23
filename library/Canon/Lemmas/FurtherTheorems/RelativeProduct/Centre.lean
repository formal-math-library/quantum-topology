import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.ModularExtension.Minimal.Model
import Canon.Lemmas.TensorCat.RelativeCenter

/-!
# The Drinfeld centre of a symmetric fusion category as a minimal extension

For a symmetric fusion category `E` over `ℂ` the embedding `X ↦ (X, c_{X,–})` of `E` in its
Drinfeld centre is a minimal non-degenerate extension: an object of the centre that centralizes
the image of `E` lies in that image.  So symmetric fusion categories have minimal extensions.
-/

universe v u

namespace FurtherTheorems.RelativeProduct

open CategoryTheory MonoidalCategory TensorCat

variable (E : Type u) [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [IsFusion ℂ E]

/-- The embedding of a symmetric fusion category in its Drinfeld centre is a minimal
extension. -/
theorem isMinimalExtension_ofBraided [MonoidalPreadditive E] [MonoidalLinear ℂ E] :
    IsMinimalExtension (DrinfeldCenter.ofBraided E) := by
  let _ : RigidCategory E := IsMultitensor.rigidCategory ℂ E
  refine ⟨DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ,
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion ℂ inferInstance,
    DrinfeldCenter.additive_ofBraided, DrinfeldCenter.linear_ofBraided ℂ,
    DrinfeldCenter.full_ofBraided, DrinfeldCenter.faithful_ofBraided, ?_⟩
  have h : (mugerCenter E).map (DrinfeldCenter.ofBraided E) =
      (DrinfeldCenter.ofBraided E).essImage := by
    ext X
    exact ⟨fun ⟨Y, _, e⟩ => ⟨Y, e⟩,
      fun ⟨Y, e⟩ => ⟨Y, fun Z _ => SymmetricCategory.symmetry Y Z, e⟩⟩
  rw [h, centralizer_essImage_ofBraided_of_symmetric]

/-- A symmetric fusion category over `ℂ` has a minimal extension. -/
theorem nonempty_minimalExtension_of_symmetric : Nonempty (MinimalExtension E) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  exact (isMinimalExtension_ofBraided E).exists_minimalExtension_isEquivalentExtension.nonempty

end FurtherTheorems.RelativeProduct
