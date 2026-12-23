import Canon.Lemmas.TensorCat.BoundaryStrip.LaxLineator
import Canon.Published2.LaxModuleFunctor

/-!
# The module functor that a lax module functor is

Over a category with right duals the proofs make a lax module functor into a module functor with the
same structure morphisms as the official construction, and the inverses of these are unique.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory

namespace Published2.Links.LaxModuleFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N] {F : M ⥤ N}

/-- A module functor is determined by its structure morphisms `c ⊙ F m ⟶ F (c ⊙ m)`. -/
theorem leftLinear_ext {a b : F.LeftLinear C} (h : a.toLaxLeftLinear = b.toLaxLeftLinear) :
    a = b := by
  obtain @⟨_, ⟨d⟩, _, hd⟩ := a
  obtain @⟨_, ⟨d'⟩, hd', _⟩ := b
  obtain rfl := h
  obtain rfl : d = d' := funext fun c => funext fun m =>
    (Category.comp_id _).symm.trans ((congrArg (d c m ≫ ·) (hd' c m)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d' c m) (hd c m)).trans
        (Category.id_comp _))))
  rfl

/-- Over a category with right duals, the two module functors that a lax module functor is are the
same. -/
theorem leftLinear_eq [RightRigidCategory C] (F : M ⥤ N) [F.LaxLeftLinear C] :
    Published2.LaxModuleFunctor.leftLinear F = TensorCat.BoundaryStrip.leftLinearOfLax C F :=
  leftLinear_ext rfl

end Published2.Links.LaxModuleFunctor
