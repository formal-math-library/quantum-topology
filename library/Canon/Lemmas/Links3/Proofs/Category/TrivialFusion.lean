import Canon.Lemmas.Links3.FusionCategory.TrivialCategory
import Canon.Other.Proofs.Category.Fusion.Subcategory

/-!
# Trivial fusion categories

In the proofs a semisimple tensor category is trivial when its unit object is simple and isomorphic
to every simple object.  Officially every object is a direct sum of copies of the simple unit
object.  For a semisimple category the two agree.

## Main result

* `Published3.Links.TrivialFusion.isTrivialTensorCategory_iff`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.TrivialFusion

/-- **Trivial tensor categories** are the trivial fusion categories. -/
theorem isTrivialTensorCategory_iff (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] [Canon.IsSemisimpleCategory C] :
    Canon.IsTrivialTensorCategory C ↔ IsTrivialFusion C := by
  have : TensorCat.IsSemisimple C := ⟨fun X => by
    obtain ⟨n, S, hS, b, hb, e⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
    exact ⟨n, S, b, hS, hb, e⟩⟩
  exact ⟨fun h => .of_simple h.1 h.2, fun h => ⟨h.simple_unit, fun X _ => h.nonempty_iso_unit X⟩⟩

end Published3.Links.TrivialFusion
