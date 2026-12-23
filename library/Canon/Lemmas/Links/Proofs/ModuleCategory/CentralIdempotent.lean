import Canon.Lemmas.TensorCat.GroupTheoretical.CentralIdempotent
import Canon.Published.ModuleCategory.CentralIdempotent

/-!
# Central idempotents of a module category

The proof that an indecomposable module category has no central idempotents but `0` and `1` uses
`TensorCat.CentralIdempotent`, a structure with the components of the idempotent as its data. Its
terms are the endomorphisms of the identity functor with the property
`Published.ModuleCategory.IsCentralIdempotent`.

## Main results

* `Published.Links.CentralIdempotent.equiv`: the correspondence.
* `Published.Links.CentralIdempotent.isCentralIdempotent_iff`: the endomorphisms with the property
  are those whose components form a term of the structure.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace Published.Links.CentralIdempotent

universe v₁ u₁ v₂ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The terms of `TensorCat.CentralIdempotent` correspond to the endomorphisms of the identity
functor with the property `Published.ModuleCategory.IsCentralIdempotent`; corresponding ones have
the same components. -/
@[simps]
def equiv : TensorCat.CentralIdempotent C M ≃
    {e : 𝟭 M ⟶ 𝟭 M // ModuleCategory.IsCentralIdempotent C e} where
  toFun f := ⟨{ app := f.app, naturality := fun _ _ g => (f.naturality g).symm },
    NatTrans.ext (funext f.idem), fun c m => (f.comm c m).symm⟩
  invFun e :=
    { app := e.1.app
      naturality := fun g => (e.1.naturality g).symm
      idem := fun m => NatTrans.congr_app e.2.comp_self m
      comm := fun c m => (e.2.app_action c m).symm }
  left_inv _ := rfl
  right_inv _ := rfl

variable {M}

/-- **Central idempotents of a module category.** An endomorphism of the identity functor satisfies
`Published.ModuleCategory.IsCentralIdempotent` if and only if its components are those of a term of
`TensorCat.CentralIdempotent`. -/
theorem isCentralIdempotent_iff (e : 𝟭 M ⟶ 𝟭 M) :
    ModuleCategory.IsCentralIdempotent C e ↔
      ∃ f : TensorCat.CentralIdempotent C M, f.app = e.app := by
  refine ⟨fun h => ⟨(equiv C M).symm ⟨e, h⟩, rfl⟩, fun ⟨f, hf⟩ => ?_⟩
  rw [show e = (equiv C M f).1 from NatTrans.ext hf.symm]
  exact (equiv C M f).2

end Published.Links.CentralIdempotent
