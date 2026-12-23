import Canon.Published2.ModuleCategory.InternalCoHom.Functor

/-!
# Uniqueness of internal co-Homs
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalRightAction

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The isomorphism between two internal co-Homs of the same objects that respects the
coevaluations. -/
@[simps]
def uniqueIso {X Y : M} (h h' : InternalCoHom B X Y) : h.obj ≅ h'.obj where
  hom := map h h' (𝟙 X) (𝟙 Y)
  inv := map h' h (𝟙 X) (𝟙 Y)

end Published2.InternalCoHom
