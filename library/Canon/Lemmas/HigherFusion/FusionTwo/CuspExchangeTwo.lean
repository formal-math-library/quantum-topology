/-
The cusp composites of two evaluations, exchanged.
-/
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange

/-!
# Exchange of the cusps of two evaluations

For `e, e' : L ⊗ R ⟶ I` and `c : I ⟶ R ⊗ L` the right cusp of `(e, c)` evaluated by `e'` is
isomorphic to the left cusp of `(e', c)` evaluated by `e`. So an evaluation that is part of a
duality recovers every other 1-morphism `L ⊗ R ⟶ I` from either of its cusps.
`CategoryTheory.Bicategory.MonoidalBicategory.cuspExchange` is the case `e' = e`.

* `HigherFusion.cuspExchangeTwo`: the exchange.
-/

universe w v u

open CategoryTheory Bicategory MonoidalBicategory TensorAssociator TensorUnit TwoUnitors
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B) {L R : B}
  (e : M.tensorObj L R ⟶ M.tensorUnit.unit) (c : M.tensorUnit.unit ⟶ M.tensorObj R L)

/-- The exchange of the cusps for two evaluations: the right cusp of `e` evaluated by `e'`
is the left cusp of `e'` evaluated by `e`. -/
def cuspExchangeTwo (h : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit)
    (e' : M.tensorObj L R ⟶ M.tensorUnit.unit) :
    M.tensorHom (𝟙 L) (M.rightCuspPath e c) ≫ e' ≅
      M.tensorHom (M.leftCuspPath e' c) (𝟙 R) ≫ e :=
  M.mixedExchange e e' c h

end HigherFusion

end
