import Canon.BraidedDualizability.Base.Proofs.CenteredComposite

/-!
# Deligne–Kelly products and vertical composites in the two parts of the library

Over a field the Deligne–Kelly product of `Canon.IsDeligneKellyProduct` is the one of
`PrTensor.IsDeligneKellyProduct`, and a centred bimodule is a vertical composite in the sense of
`Canon.CenteredBimodule.IsComposite` exactly when it has a presentation as a composite
`PrTensor.CenteredBimod.Composite`.

## Main results

* `Published3.Links.DeligneKelly.isDeligneKellyProduct_iff`
* `Published3.Links.DeligneKelly.isComposite_iff`: for centred bimodules of `Canon.PrTensor`.
* `Published3.Links.DeligneKelly.isComposite_iff_centeredBack`: for those of `Canon.Other`.
-/

universe u

namespace Published3.Links.DeligneKelly

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k]

/-- **Deligne–Kelly products.** A bifunctor is a Deligne–Kelly product of two `k`-linear
categories in one library exactly when it is one in the other. -/
theorem isDeligneKellyProduct_iff {M N P : Type (u + 1)} [Category.{u} M] [Preadditive M]
    [Linear k M] [Category.{u} N] [Preadditive N] [Linear k N] [Category.{u} P] [Preadditive P]
    [Linear k P] (T : M ⥤ N ⥤ P) :
    Canon.IsDeligneKellyProduct k T ↔ PrTensor.IsDeligneKellyProduct k T :=
  BraidedDualizability.isDeligneKellyProduct_iff.symm

open BraidedDualizability

variable {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}

/-- **Vertical composites.** A centered bimodule category `Q` has a presentation as the composite
of `M` and `N` exactly when its translation is a composite of their translations. -/
theorem isComposite_iff (M : PrTensor.CenteredBimod C D) (N : PrTensor.CenteredBimod D E)
    (Q : PrTensor.CenteredBimod C E) :
    (centered M).IsComposite (centered N) (centered Q) ↔
      Nonempty (PrTensor.CenteredBimod.Composite M N Q) :=
  ⟨nonempty_centeredComposite_of_isComposite, fun ⟨c⟩ => isComposite_centered c⟩

/-- **Vertical composites**, from the other side: a centred bimodule `W` between translated
central algebras is a composite of `U` and `V` exactly when its translation has a presentation as
the composite of their translations. -/
theorem isComposite_iff_centeredBack
    (U : Canon.CenteredBimodule (Canon.Bridge.PrTensorCells.alg C)
      (Canon.Bridge.PrTensorCells.alg D))
    (V : Canon.CenteredBimodule (Canon.Bridge.PrTensorCells.alg D)
      (Canon.Bridge.PrTensorCells.alg E))
    (W : Canon.CenteredBimodule (Canon.Bridge.PrTensorCells.alg C)
      (Canon.Bridge.PrTensorCells.alg E)) :
    U.IsComposite V W ↔ Nonempty
      (PrTensor.CenteredBimod.Composite (centeredBack U) (centeredBack V) (centeredBack W)) := by
  rw [← isComposite_iff, centered_centeredBack, centered_centeredBack, centered_centeredBack]

end Published3.Links.DeligneKelly
