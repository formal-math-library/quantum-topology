import Canon.BraidedDualizability.Base.Proofs.Bimodule

/-!
# Composites of bimodule categories

A bimodule category `P` is a composite of `M` and `N` when it is their relative Deligne–Kelly
product over the middle tensor category, compatibly with the outer actions.
`PrTensor.BimodCatB.Composite` holds the data of such a presentation, for tensor categories over a
field; `Canon.TensorCatBimodule.IsComposite` says that one exists, over a commutative ring. Over a
field the two notions agree. They differ in the form of the data: the compatibility with the outer
actions is given by linear structures on the functors of one variable, or by a family of
isomorphisms in the other direction.

## Main results

* `Published.Links.BimoduleComposite.isComposite_iff`: the two notions agree for all bimodule
  categories in the sense of `Canon.TensorCatBimodule`.
* `Published.Links.BimoduleComposite.isComposite_bimod_iff`: they agree for all bimodule categories
  in the sense of `PrTensor.BimodCatB`.
-/

universe u

namespace Published.Links.BimoduleComposite

open BraidedDualizability Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k]

/-- For bimodule categories in the sense of `PrTensor.BimodCatB`, the translation of `P` is a
composite of the translations of `M` and `N` in the sense of `Canon.TensorCatBimodule.IsComposite`
exactly when `P` is presented as a composite of `M` and `N` in the sense of
`PrTensor.BimodCatB.Composite`. -/
theorem isComposite_bimod_iff {C D E : PrTensor.TensCat k} (M : PrTensor.BimodCatB C D)
    (N : PrTensor.BimodCatB D E) (P : PrTensor.BimodCatB C E) :
    (bimod M).IsComposite (bimod N) (bimod P) ↔
      Nonempty (PrTensor.BimodCatB.Composite M N P) :=
  ⟨fun ⟨T, hT⟩ => ⟨bimodCompositeBack T hT⟩,
    fun ⟨c⟩ => ⟨bimodComposite c, isBalancedDeligneKellyProduct_bimodComposite c⟩⟩

/-- **The two notions of a composite agree.** Over a field, a bimodule category `P` is a composite
of `M` and `N` in the sense of `Canon.TensorCatBimodule.IsComposite` exactly when there is a
presentation `PrTensor.BimodCatB.Composite` of `P` as the composite of `M` and `N`. -/
theorem isComposite_iff {C D E : Canon.TensorCat.{u, u, u + 1} k}
    (M : Canon.TensorCatBimodule C D) (N : Canon.TensorCatBimodule D E)
    (P : Canon.TensorCatBimodule C E) :
    M.IsComposite N P ↔
      Nonempty (PrTensor.BimodCatB.Composite (bimodBack (C := tensBack C) (D := tensBack D) M)
        (bimodBack (C := tensBack D) (D := tensBack E) N)
        (bimodBack (C := tensBack C) (D := tensBack E) P)) :=
  isComposite_bimod_iff (C := tensBack C) (D := tensBack D) (E := tensBack E) (bimodBack M)
    (bimodBack N) (bimodBack P)

end Published.Links.BimoduleComposite
