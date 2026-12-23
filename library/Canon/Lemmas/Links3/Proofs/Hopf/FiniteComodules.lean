import Canon.Comodule.Monoidal
import Canon.Other.Proofs.HopfAlgebra.Comodule.Monoidal

/-!
# The two categories of finite-dimensional comodules

`Canon.FDComodule k H` and `FDComod k H` are the finite-dimensional right comodules of a coalgebra
`H` with the linear maps that commute with the coactions.  They are equivalent, with the same
spaces, coactions and maps; for a bialgebra the equivalence is monoidal.

## Main definitions and results

* `toFDComod`: the functor, with its linear and its monoidal structure.
* `isEquivalence_toFDComod`: it is an equivalence of categories.
-/

noncomputable section

open Canon CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v

namespace Published3.Links.FiniteComodules

section Coalgebra

variable (k : Type u) [Field k] (H : Type v) [AddCommGroup H] [Module k H] [Coalgebra k H]

/-- The functor that keeps the space and the coaction of a comodule. -/
def toFDComod : FDComodule k H ⥤ FDComod k H where
  obj V :=
    { carrier := V
      coact := V.coact
      coassoc := V.coassoc
      counit := LinearMap.ext fun v => by
        have h := LinearMap.congr_fun V.counit v
        exact (TensorProduct.rid k V).injective (h.trans (by simp)) }
  map f := FDComod.ofHom f.hom f.comm

instance : (toFDComod k H).Additive where

instance : (toFDComod k H).Linear k where

/-- **The categories of finite-dimensional comodules are equivalent.** -/
instance isEquivalence_toFDComod : (toFDComod k H).IsEquivalence where
  faithful := ⟨fun h => FDComodule.Hom.ext (congrArg FDComod.Hom.toLinearMap h)⟩
  full := ⟨fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩
  essSurj := ⟨fun M => ⟨{
      carrier := FGModuleCat.of k M
      coact := M.coact
      coassoc := M.coassoc
      counit := by
        rw [M.counit]
        ext v
        simp }, ⟨Iso.refl _⟩⟩⟩

end Coalgebra

section Bialgebra

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Bialgebra k H]

/-- The functor keeps tensor products and the unit. -/
instance : (toFDComod k H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ => FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ =>
        FDComod.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

end Bialgebra

end Published3.Links.FiniteComodules
