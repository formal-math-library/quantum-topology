import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd

/-!
# Multifusion categories in the presentable setting

The proofs on the closure of `BrFus` use tensor categories that are abelian and ind-completions of
multifusion categories, `BraidedDualizability.Closure.IsIndMultifusionTensorCat`. These are the
official multifusion categories in the presentable setting, `PrTensor.IsPrMultifusion`.

## Main statement

* `Published2.Links.BraidedMorita.isIndMultifusionTensorCat_iff`: the two notions agree.
-/

universe u

namespace Published2.Links.BraidedMorita

/-- **Multifusion categories.** A tensor category in the presentable setting is the ind-completion
of a multifusion category, in the sense of the proofs, exactly when it is an official multifusion
category. -/
theorem isIndMultifusionTensorCat_iff {k : Type u} [Field k]
    (C : Canon.TensorCat.{u, u, u + 1} k) :
    BraidedDualizability.Closure.IsIndMultifusionTensorCat C ↔
      PrTensor.IsPrMultifusion k C.carrier :=
  ⟨BraidedDualizability.Closure.isPrMultifusion_of_ind (Canon.Bridge.PrTensorCells.tensBack C),
    BraidedDualizability.Closure.exists_isIndMultifusionCategory
      (Canon.Bridge.PrTensorCells.tensBack C)⟩

end Published2.Links.BraidedMorita
