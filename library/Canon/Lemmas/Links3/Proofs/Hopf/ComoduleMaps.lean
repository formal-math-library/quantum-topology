import Canon.Other.Proofs.HopfAlgebra.Comodule
import Canon.Published3.Comodule.Hom

/-!
# Maps of finite-dimensional comodules

A finite-dimensional comodule `Canon.FDComodule` is a right comodule structure on its space.  Its
comodule maps are those of `Published3.comoduleHom`.

## Main results

* `Published3.Links.ComoduleMaps.isComoduleMap_iff`: the condition on a linear map.
* `Published3.Links.ComoduleMaps.exists_homEquiv`: the morphisms.
-/

universe u v

open Canon

namespace Published3.Links.ComoduleMaps

variable {k : Type u} [Field k] {H : Type v} [AddCommGroup H] [Module k H] [Coalgebra k H]

/-- The right comodule structure of a finite-dimensional comodule. -/
def rightComodule (V : FDComodule k H) : RightComodule k H V :=
  ⟨V.coact, V.coassoc, V.counit⟩

variable (V W : FDComodule k H)

/-- **A linear map commutes with the coactions exactly when it is a comodule map.** -/
theorem isComoduleMap_iff (f : V →ₗ[k] W) :
    FDComodule.IsComoduleMap V W f ↔ f ∈ comoduleHom (rightComodule V) (rightComodule W) :=
  Iff.rfl

/-- **The morphisms of finite-dimensional comodules are the comodule maps**, by the underlying
linear map. -/
theorem exists_homEquiv :
    ∃ e : FDComodule.Hom V W ≃ comoduleHom (rightComodule V) (rightComodule W),
      ∀ f, (e f : V →ₗ[k] W) = f.hom :=
  ⟨⟨fun f => ⟨f.hom, f.comm⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

end Published3.Links.ComoduleMaps
