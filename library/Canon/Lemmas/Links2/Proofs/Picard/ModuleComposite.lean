import Canon.Lemmas.TensorCat.LineatorExt
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModuleComposite

/-!
# Products of module categories from balanced functors

The official product of two module categories over a braided category is a composite of bimodule
categories whose right lineators are those that the left lineators and the balancing give.  The
proofs leave the right lineators out, and nothing is lost.

## Main results

* `Published2.Links.Picard.productEquiv`
-/

universe w v u

open CategoryTheory TensorCat SemisimpleModuleCat

namespace Published2.Links.Picard

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  (M N P : SemisimpleModuleCat k C)

/-- The presentations of a product of module categories, `TensorCat.SemisimpleModuleCat.Product`,
are the universal balanced functors with left lineators, made into composites by
`TensorCat.SemisimpleModuleCat.PreComposite.toComposite`. -/
noncomputable def productEquiv :
    {q : PreComposite M N P // IsRelativeDeligneProduct k q.functor} ≃ Product M N P where
  toFun q := ⟨q.1.toComposite q.2, q.1.isModuleComposite_toComposite q.2⟩
  invFun c := ⟨c.1.pre, c.1.isRelativeDeligneProduct⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨F, hF, l, r, hb⟩, hc⟩
    refine Subtype.ext ?_
    have h : ∀ m, ((PreComposite.mk F l hb.1 hb.2.2.2.1).toComposite hF).rightLinear m = r m :=
      fun m => rightLinear_ext _ _ fun n x => (hc m x n).symm
    change (PreComposite.mk F l hb.1 hb.2.2.2.1).toComposite hF = _
    rw [PreComposite.toComposite]
    congr 1
    exact funext h

end Published2.Links.Picard
