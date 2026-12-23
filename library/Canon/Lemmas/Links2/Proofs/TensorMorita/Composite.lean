import Canon.Bridge.Proofs.TensorCat.TC.Composite

/-!
# Composites of finite bimodule categories

`Canon.FiniteBimoduleCat.IsComposite M N P` says that the bimodule category `P` is a relative tensor
product of `M` and `N`, compatibly with the outer actions. The official notion is
`TensorCat.FinBimodCat.Composite M N P`, a presentation of `P` as the composite of `M` and `N`.

## Main definitions

* `Published2.Links.TensorMorita.official`: a finite bimodule category as an official one.

## Main results

* `Published2.Links.TensorMorita.isComposite_iff`: the two notions of a composite agree.
-/

universe w

namespace Published2.Links.TensorMorita

open TensorCat

variable {k : Type w} [Field k] {A B C : Canon.FiniteTensorCat.{w, w, w + 1} k}

/-- A finite bimodule category over finite tensor categories, as an official one. The category, the
two actions and the associator between them stay the same. -/
noncomputable abbrev official (M : Canon.FiniteBimoduleCat.{w, w, w + 1} k A.carrier B.carrier) :
    FinBimodCat k (FinTensorCat.ofOther A) (FinTensorCat.ofOther B) :=
  FinBimodCat.ofOther (C := .ofOther A) (D := .ofOther B) M

/-- **Composites of bimodule categories.** For finite bimodule categories `M` from `A` to `B`, `N`
from `B` to `C` and `P` from `A` to `C`, the category `P` is a composite of `M` and `N` exactly when
it has an official presentation as their composite. -/
theorem isComposite_iff (M : Canon.FiniteBimoduleCat.{w, w, w + 1} k A.carrier B.carrier)
    (N : Canon.FiniteBimoduleCat.{w, w, w + 1} k B.carrier C.carrier)
    (P : Canon.FiniteBimoduleCat.{w, w, w + 1} k A.carrier C.carrier) :
    M.IsComposite N P ↔ Nonempty ((official M).Composite (official N) (official P)) :=
  FinBimodCat.nonempty_composite_iff (M := official M) (N := official N) (P := official P)

end Published2.Links.TensorMorita
