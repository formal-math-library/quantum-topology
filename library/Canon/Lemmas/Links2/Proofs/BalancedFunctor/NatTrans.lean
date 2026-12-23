/-
The balancing of a balanced functor as a natural transformation.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsIso
import Canon.Published2.BalancedFunctor

/-!
# The balancing as a natural transformation

The library gives the balancing of a balanced functor as a natural isomorphism of functors of three
variables, the proof as a natural transformation.  The second is the first, read in one direction.

## Main results

* `Published2.Links.BalancedFunctor.balancingNatTrans_eq`: the comparison.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Published2.Links.BalancedFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- For every balanced functor `F`, the natural transformation of the proof
(`TensorCat.BalancedFunctor.balancingNatTrans`) is the forward direction of the balancing as a
natural isomorphism (`Published2.BalancedFunctor.balancingNatIso`). -/
theorem balancingNatTrans_eq (F : TensorCat.BalancedFunctor k C M N L) :
    F.balancingNatTrans = (Published2.BalancedFunctor.balancingNatIso F).hom := by
  ext m c n
  rfl

end Published2.Links.BalancedFunctor
