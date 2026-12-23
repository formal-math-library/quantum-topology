import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Published2.DeligneSwap
import Canon.Published2.ExternalProduct.Regular
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.FlipCells

/-!
# Deligne products in the diagram of strings

The proofs and the official notion present a finite tensor category `E` as the Deligne product of
`C` and `D` by a monoidal functor `F : C × D ⥤ E` with a universal property. From the same functor
both make the same presentation as the product of `D` and `C`, and the same presentation of the
regular bimodule category of `E` as the product of those of `C` and `D`.

## Main results

* `Published2.Links.DeligneProduct.flipProduct_box`, `flipProduct_monoidal`: the exchanged product.
* `Published2.Links.DeligneProduct.regularOfIso_box`, `regularOfIso_leftIso`,
  `regularOfIso_rightIso`: the regular bimodule categories.
-/

noncomputable section

namespace Published2.Links.DeligneProduct

open CategoryTheory MonoidalCategory TensorCat
open FusionFieldTheory.ZeroUniverse (flipProduct regularOfIso)

variable {k : Type} [Field k] {C D E : Canon.FiniteTensorCat.{0, 0, 1} k}

/-- The monoidal functor `F` as a Deligne product of the proofs. -/
abbrev proofsProduct (F : C.carrier × D.carrier ⥤ E.carrier) [F.Monoidal]
    (h : Canon.IsDeligneProduct k (Functor.curry.obj F)) :
    Canon.FiniteTensorCat.ExternalProduct C D E :=
  { box := F, isDeligneProduct := h }

/-- The monoidal functor `F` as an official Deligne product. -/
abbrev officialProduct (F : C.carrier × D.carrier ⥤ E.carrier) [F.Monoidal]
    (h : IsDeligneTensorProduct k (Functor.curry.obj F)) :
    FinTensorCat.Product (.ofOther C) (.ofOther D) (.ofOther E) :=
  { functor := F, isDeligneTensorProduct := h }

variable (F : C.carrier × D.carrier ⥤ E.carrier) [F.Monoidal]
  (h : Canon.IsDeligneProduct k (Functor.curry.obj F))
  (h' : IsDeligneTensorProduct k (Functor.curry.obj F))

/-- The exchanged products have the same functor. -/
theorem flipProduct_box : (flipProduct (proofsProduct F h)).box =
    (DeligneSwap.product (officialProduct F h')).functor :=
  rfl

/-- The exchanged products have the same monoidal structure. -/
theorem flipProduct_monoidal : (flipProduct (proofsProduct F h)).monoidal =
    (DeligneSwap.product (officialProduct F h')).monoidal :=
  rfl

variable {F} {F' : C.carrier × D.carrier ⥤ E.carrier} [F'.Monoidal]
  (g : Canon.IsDeligneProduct k (Functor.curry.obj F'))
  (g' : IsDeligneTensorProduct k (Functor.curry.obj F')) (ψ : F' ≅ F) [ψ.hom.IsMonoidal]

/-- The inverse of a monoidal isomorphism is monoidal. -/
theorem isMonoidal_symm : ψ.symm.hom.IsMonoidal :=
  inferInstanceAs ψ.inv.IsMonoidal

attribute [local instance] isMonoidal_symm

/-- The products of the regular bimodule categories have the same functor. -/
theorem regularOfIso_box :
    Functor.curry.obj (regularOfIso (proofsProduct F h) (proofsProduct F' g) ψ).box =
      (ExternalProduct.regular (officialProduct F h') (officialProduct F' g') ψ.symm).functor :=
  rfl

/-- They have the same comparison of the left actions, written in opposite directions. -/
theorem regularOfIso_leftIso (c m : C.carrier × D.carrier) :
    (regularOfIso (proofsProduct F h) (proofsProduct F' g) ψ).leftIso c m =
      ((ExternalProduct.regular (officialProduct F h') (officialProduct F' g') ψ.symm).leftIso
        c.1 c.2 m.1 m.2).symm :=
  rfl

/-- They have the same comparison of the right actions, written in opposite directions. -/
theorem regularOfIso_rightIso (m c : C.carrier × D.carrier) :
    (regularOfIso (proofsProduct F h) (proofsProduct F' g) ψ).rightIso m c =
      ((ExternalProduct.regular (officialProduct F h') (officialProduct F' g') ψ.symm).rightIso
        m.1 m.2 c.1 c.2).symm :=
  rfl

end Published2.Links.DeligneProduct
