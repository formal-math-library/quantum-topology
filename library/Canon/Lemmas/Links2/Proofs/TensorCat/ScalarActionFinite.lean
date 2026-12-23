/-
Modules over commutative semisimple algebras as finite tensor categories and finite bimodule
categories: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.TensorCat.ScalarAction
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Published2.ScalarAction.Finite

/-!
# Finite tensor categories of modules over commutative semisimple algebras

The finitely generated modules over a commutative semisimple algebra of finite dimension over a
field `k` form the same finite tensor category in the proofs as officially.  Those over an algebra
`A` over two such algebras `S` and `T` form the same finite bimodule category.

## Main results

* `Published2.Links.ScalarAction.commAlg_eq`: the finite tensor categories agree.
* `Published2.Links.ScalarAction.commBimod_eq`: the finite bimodule categories agree.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace Published2.Links.ScalarAction

variable (k S T A : Type w) [Field k] [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] [CommRing T] [Algebra k T] [Module.Finite k T] [IsSemisimpleRing T] [Ring A]
  [Algebra k A] [Module.Finite k A] [Algebra S A] [IsScalarTower k S A] [Algebra T A]
  [IsScalarTower k T A]

/-- **The finite tensor categories agree**: that of the modules over a commutative semisimple
algebra in the proofs is the official one. -/
theorem commAlg_eq : CommModules.commAlg k S = Published2.ScalarAction.finTensorCat k S :=
  rfl

private theorem finBimodCat_ext {C D : FinTensorCat.{w, v, u} k} {M : Type u} [Category.{v} M]
    [Preadditive M] [Linear k M] {l l' : MonoidalLeftAction C.carrier M}
    {r r' : MonoidalRightAction D.carrier M}
    {b : @BimoduleCategory C.carrier _ _ D.carrier _ _ M _ l r}
    {b' : @BimoduleCategory C.carrier _ _ D.carrier _ _ M _ l' r'}
    (h : (⟨l, r, b⟩ : Σ' (l : MonoidalLeftAction C.carrier M) (r : MonoidalRightAction D.carrier M),
      @BimoduleCategory C.carrier _ _ D.carrier _ _ M _ l r) = ⟨l', r', b'⟩)
    {h₁ h₁' h₂ h₂' h₃ h₃'} :
    (@FinBimodCat.mk k _ C D M _ _ _ l r b h₁ h₂ h₃ : FinBimodCat k C D) =
      @FinBimodCat.mk k _ C D M _ _ _ l' r' b' h₁' h₂' h₃' := by
  cases h
  rfl

/-- **The finite bimodule categories agree**: that of the modules over an algebra over two
commutative semisimple algebras in the proofs is the official one. -/
theorem commBimod_eq :
    CommModules.commBimod k S T A = Published2.ScalarAction.finBimodCat k S T A :=
  finBimodCat_ext k (bimoduleCategory_eq S T A)

end Published2.Links.ScalarAction
