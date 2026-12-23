import Canon.Lemmas.TensorCat.RadfordFourth.SerreTrace
import Canon.Published.SerreDuality.SerreMap

/-!
# Serre traces and the Serre functor on morphisms

In a linear category over a field, the Serre traces of `TensorCat.IsSerreTrace` are those of
`Published.SerreDuality.IsSerreTrace`, and they define the same Serre functor on morphisms, as
`TensorCat.IsSerreTrace.map` and as `Published.SerreDuality.serreMap`.

## Main results

* `Published.Links.SerreTrace.isSerreTrace_iff`: the Serre traces agree.
* `Published.Links.SerreTrace.map_eq_serreMap`: the values of the Serre functor at a morphism agree.
-/

open CategoryTheory

namespace Published.Links.SerreTrace

variable {k C : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C] {P P' Z Z' : C}
  {t : Module.Dual k (P ⟶ Z)} {t' : Module.Dual k (P' ⟶ Z')}

/-- **The Serre traces agree**: a functional on `Hom(P, Z)` satisfies `TensorCat.IsSerreTrace` if
and only if it satisfies `Published.SerreDuality.IsSerreTrace`. -/
theorem isSerreTrace_iff : TensorCat.IsSerreTrace t ↔ SerreDuality.IsSerreTrace t :=
  Iff.rfl

/-- **The Serre functors agree on morphisms**: for Serre traces `t` and `t'`, the value of
`TensorCat.IsSerreTrace.map` at a morphism is that of `Published.SerreDuality.serreMap`. -/
theorem map_eq_serreMap (ht : TensorCat.IsSerreTrace t) (ht' : TensorCat.IsSerreTrace t')
    (f : P ⟶ P') : ht.map ht' f = SerreDuality.serreMap t (isSerreTrace_iff.1 ht') f :=
  rfl

end Published.Links.SerreTrace
