import Canon.Lemmas.Links2.Proofs.TensorCat.RibbonEquivalence
import Canon.Other.Proofs.Category.Modular.Bundled

/-!
# Equivalence of modular categories

Two modular categories, bundled as in `Canon.ModularCat`, are equivalent in the sense of
`Canon.ModularCat.Equivalent` exactly when their twists are ribbon equivalent in the sense of
`TensorCat.IsRibbonEquivalent`.

## Main results

* `Published2.Links.ModularEquivalence.equivalent_iff_isRibbonEquivalent`
-/

universe w v u

open CategoryTheory TensorCat

namespace Published2.Links.ModularEquivalence

/-- Modular categories over an algebraically closed field of characteristic zero are equivalent in
the sense of `Canon.ModularCat.Equivalent` exactly when they are ribbon equivalent, with their
twists as ribbon structures, in the sense of `TensorCat.IsRibbonEquivalent`. -/
theorem equivalent_iff_isRibbonEquivalent {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (S T : Canon.ModularCat.{w, v, u} k) :
    S.Equivalent T ↔ IsRibbonEquivalent k (otherTwist S.carrier) (otherTwist T.carrier) :=
  RibbonEquivalence.ribbonTensorEquivalent_iff_isRibbonEquivalent k S.carrier T.carrier

end Published2.Links.ModularEquivalence
