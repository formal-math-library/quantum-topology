import Canon.Lemmas.LanglandsSpectral.SL.AlgebraAdjunction
import Canon.Lemmas.LanglandsSpectral.SL.ColourUniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TensorHomology

/-!
# Homology on commutative algebras with extendable underlying sheaf

Let `p : P ⟶ S` be as for the monoidality of homology of extendable sheaves, with fully faithful
pullback.  Extendable sheaves form a class on which the left adjoint of pullback is monoidal, so a
commutative algebra with extendable underlying sheaf has a universal arrow to the pullback of one,
with universal underlying arrow.

## Main results

* `LanglandsSpectral.isMonoidalClass_extendable`: the class.
* `LanglandsSpectral.exists_isUniversalArrow_algebras_extendable`: universal arrows of algebras.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {P S : Prestack k} {p : P ⟶ S}
  (E : DiagonalEnlargements p) (hp : IsUniversallyLeftAdjointable p)
  (hfst : IsUniversallyLeftAdjointable E.fst)
  (hc : (sheafPullback (fibreProduct.lift E.snd E.fst E.fst_comp)).IsEquivalence)
  (hsrc : (sheafPullback E.srcPair).Full) [(sheafPullback p).Full] [(sheafPullback p).Faithful]
include hp hfst hc hsrc

/-- **Extendable sheaves are a class on which homology is monoidal.** -/
theorem isMonoidalClass_extendable :
    IsMonoidalClass (isOperatorCategory_homotopyIndex (sheafTensor S))
      (isOperatorCategory_homotopyIndex (sheafTensor P))
      (ofSymMon (isSymmetricMonoidalFunctor_pullback p)) (IsExtendableSheaf E) where
  of_iso h i := h.of_iso E i
  unit := isExtendableSheaf_unit E
  tensor hA hB := hA.tensor E hB
  image X := isExtendableSheaf_pullback E X
  exists_universal {A} _ := by
    obtain ⟨_, _, _, ⟨l, ⟨adj⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hp
    have := isRightAdjoint_colourMap (C := sheafTensor S) (D := sheafTensor P)
      (isSymmetricMonoidalFunctor_pullback p) (L := l) adj
    exact ⟨_, _, (isUniversalArrowTo_colourFunctor_iff _ _ _ _).1
      (Adjunction.isUniversalArrowTo_unit (Adjunction.ofIsRightAdjoint (colourPullback p)) A)⟩
  universal_ε := (isUniversalArrowTo_colourFunctor_iff _ _ _ _).1 isUniversalArrowTo_ε
  universal_μ {A B} hA hB {X Y η θ} hη hθ := (isUniversalArrowTo_colourFunctor_iff _ _ _ _).1
    (isUniversalArrowTo_tensorHom_of_extendable E hp hfst hc hsrc hA hB
      ((isUniversalArrowTo_colourFunctor_iff _ _ _ η).2 hη)
      ((isUniversalArrowTo_colourFunctor_iff _ _ _ θ).2 hθ))

/-- **Commutative algebras with extendable underlying sheaf have universal arrows to pullback**,
with universal underlying arrows. -/
theorem exists_isUniversalArrow_algebras_extendable
    (X : (commutativeAlgebras (sheafTensor P).proj : SSet.{u + 1}) _⦋0⦌)
    (hX : IsExtendableSheaf E (algebraColour X)) :
    ∃ (Y : (commutativeAlgebras (sheafTensor S).proj : SSet.{u + 1}) _⦋0⦌)
      (e : Edge X ((algebrasMap (isSymmetricMonoidalFunctor_pullback p)).app _ Y))
      (a : Edge ((commutativeAlgebraForget (sheafTensor P).proj).app _ X)
        ((underlyingMap (Prestack.pullback p) (isSymmetricMonoidalFunctor_pullback p).1).app _
          ((commutativeAlgebraForget (sheafTensor S).proj).app _ Y))),
      a.edge = (e.map (commutativeAlgebraForget (sheafTensor P).proj)).edge ∧
        InfinityCat.IsUniversalArrow
          (underlyingMap (Prestack.pullback p) (isSymmetricMonoidalFunctor_pullback p).1) a ∧
        InfinityCat.IsUniversalArrow (algebrasMap (isSymmetricMonoidalFunctor_pullback p)) e := by
  obtain ⟨_, _, _, ⟨l, ⟨adj⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hp
  exact exists_isUniversalArrow_algebrasMap (C := sheafTensor S) (D := sheafTensor P)
    (isSymmetricMonoidalFunctor_pullback p) (L := l) adj
    (isMonoidalClass_extendable E hp hfst hc hsrc) X hX

end LanglandsSpectral
