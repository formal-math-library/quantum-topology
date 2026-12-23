import Canon.BraidRep.Basic
import Canon.Lemmas.Bimod.Ambient
import Canon.TensorCat.Invertible
import Canon.TensorCat.Solvable

/-!
# Galois presentations of a fusion category

`TensorCat.HasGaloisPresentation k p A`: the category `A` is the category of bimodules over a
connected special Frobenius algebra `𝔅` of a fusion category `𝔇` with a faithful grading by the
cyclic group with `p` elements whose component of degree `1` is solvable, and `𝔅` is the sum of
the powers `z^j`, `j < p`, of an invertible object `z` of `𝔇` whose degree is a generator.

This is the second case of the structure theorem of solvable fusion categories
(`TensorCat.IsSolvable.exists_grading_or_galoisPresentation`): the case of an
equivariantization by a cyclic group of prime order.
-/

universe w v u u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

/-- A Galois presentation of `A` at the prime `p` (the case of an equivariantization): `A` is
the category of bimodules over a connected special Frobenius algebra `𝔅` of a fusion category
`𝔇` with a faithful grading by the cyclic group with `p` elements whose component of degree
`1` is solvable, and `𝔅` is the sum of the powers `z^j`, `j < p`, of an invertible object `z`
of degree a generator. -/
def HasGaloisPresentation (k : Type w) [Field k] (p : ℕ) (A : Type u₂) [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] : Prop :=
  ∃ (𝔇 : Type (max u v)) (_ : Category.{v} 𝔇) (_ : Preadditive 𝔇) (_ : Linear k 𝔇)
    (_ : MonoidalCategory 𝔇) (_ : IsFusion k 𝔇) (γ : Grading (Multiplicative (ZMod p)) 𝔇)
    (_ : MonoidalPreadditive 𝔇) (_ : MonoidalLinear k 𝔇) (_ : HasCoequalizers 𝔇)
    (_ : ∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
    (_ : ∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)) (𝔅 : Mon 𝔇) (z : 𝔇),
    γ.IsFaithful ∧ IsSolvable k (γ.component 1).FullSubcategory ∧
      IsSpecialFrobenius 𝔅.X ∧ Module.finrank k (𝟙_ 𝔇 ⟶ 𝔅.X) = 1 ∧ IsFusion k (BimodCatB 𝔅) ∧
      IsTensorEquivalent k A (BimodCatB 𝔅) ∧
      γ.component (Multiplicative.ofAdd 1) z ∧ IsInvertible z ∧
      ∃ b : Bicone fun j : Fin p => BraidRep.tensorPow z j,
        Nonempty b.IsBilimit ∧ Nonempty (𝔅.X ≅ b.pt)

end TensorCat
