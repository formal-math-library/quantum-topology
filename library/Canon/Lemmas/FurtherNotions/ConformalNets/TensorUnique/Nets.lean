/-
The tensor product of finite conformal nets is one symmetric monoidal structure.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.TensorUnique.Comparisons
import Canon.Lemmas.FurtherNotions.ConformalNets.TensorUnique.Factors
import Canon.Lemmas.StatementNotions.ConformalNets.NetComparisons

/-!
# The tensor product of nets is one symmetric monoidal structure

Two choices of the tensor products of finite conformal nets give one symmetric monoidal structure:
the identity functor is symmetric monoidal from the one to the other, through the isomorphisms of
products that keep both factors, and in no other way that keeps them.

## Main definitions

* `FurtherNotions.ConformalNets.netsId`: the identity functor between the two structures.

## Main results

* `FurtherNotions.ConformalNets.existsUnique_netsId`: it is the only one that keeps the factors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open FiniteNet (trivial)
open StatementNotions.ConformalNets (netComparison isTensorMap_netComparison eq_netComparison)

noncomputable section

namespace FurtherNotions.ConformalNets

/-- Isomorphisms of nets with equal components are equal. -/
theorem net_hom_ext {A B : FiniteNet} {f g : A ⟶ B} (h : ∀ I, NetIso.hom f I = NetIso.hom g I) :
    f = g :=
  NetIso.ext fun I x =>
    congrArg (fun φ : NormalStarAlgHom (A.net.alg I).alg (B.net.alg I).alg => φ x) (h I)

variable (T T' : SpatialTensor)

/-- The comparisons of the products of nets are natural. -/
theorem netComparison_natural {A A' B B' : FiniteNet} (f : A ⟶ A') (g : B ⟶ B') :
    T'.map₀ f g ≫ netComparison T' (T.product₀ A' B') =
      netComparison T' (T.product₀ A B) ≫ T.map₀ f g :=
  net_hom_ext fun I => KeepsFactors.natural ((T'.product₀ A B).bijective I)
    ((T.product₀ A' B').bijective I) (isTensorMap_netComparison T' (T.product₀ A B) I)
    (isTensorMap_netComparison T' (T.product₀ A' B') I) (T'.isTensorMap_map₀ f g I)
    (T.isTensorMap_map₀ f g I)

/-- They are compatible with the associators. -/
theorem netComparison_associativity (A B C : FiniteNet) :
    T'.map₀ (netComparison T' (T.product₀ A B)) (𝟙 C) ≫
        netComparison T' (T.product₀ (T.net A B) C) ≫ T.associator₀ A B C =
      T'.associator₀ A B C ≫ T'.map₀ (𝟙 A) (netComparison T' (T.product₀ B C)) ≫
        netComparison T' (T.product₀ A (T.net B C)) :=
  net_hom_ext fun I => KeepsFactors.associativity ((T'.product₀ A B).bijective I)
    ((T'.product₀ (T'.net A B) C).bijective I) ((T'.product₀ B C).bijective I)
    ((T.product₀ B C).bijective I) ((T.product₀ A (T.net B C)).bijective I)
    (isTensorMap_netComparison T' (T.product₀ A B) I)
    (T'.isTensorMap_map₀ (netComparison T' (T.product₀ A B)) (𝟙 C) I)
    (isTensorMap_netComparison T' (T.product₀ (T.net A B) C) I)
    (T.isReassociationMap_associator₀ A B C I) (T'.isReassociationMap_associator₀ A B C I)
    (isTensorMap_netComparison T' (T.product₀ B C) I)
    (T'.isTensorMap_map₀ (𝟙 A) (netComparison T' (T.product₀ B C)) I)
    (isTensorMap_netComparison T' (T.product₀ A (T.net B C)) I)

/-- They are compatible with the right unitors. -/
theorem netComparison_unitality (A : FiniteNet) :
    T'.map₀ (𝟙 A) (𝟙 trivial) ≫ netComparison T' (T.product₀ A trivial) ≫ T.rightUnitor₀ A =
      T'.rightUnitor₀ A :=
  net_hom_ext fun I => IsRightUnitMap.hom_eq
    ⟨fun z x hz => (T.isRightUnitMap_rightUnitor₀ A I).left _ x
      ((isTensorMap_netComparison T' (T.product₀ A trivial) I).1 _ x
        ((T'.isTensorMap_map₀ (𝟙 A) (𝟙 trivial) I).1 z x hz)),
      (T'.isRightUnitMap_rightUnitor₀ A I).scalar, (T'.product₀ A trivial).bijective I⟩
    (T'.isRightUnitMap_rightUnitor₀ A I)

/-- They are compatible with the braidings. -/
theorem netComparison_braided (A B : FiniteNet) :
    netComparison T' (T.product₀ A B) ≫ T.braiding₀ A B =
      T'.braiding₀ A B ≫ netComparison T' (T.product₀ B A) :=
  net_hom_ext fun I => (KeepsFactors.exchange ((T'.product₀ A B).bijective I)
    ((T.product₀ B A).bijective I) (isTensorMap_netComparison T' (T.product₀ A B) I)
    (isTensorMap_netComparison T' (T.product₀ B A) I) (T'.isExchangeMap_braiding₀ A B I)
    (T.isExchangeMap_braiding₀ A B I)).symm

/-- **The identity functor of finite nets is symmetric monoidal** between the structures given by
two choices of tensor products. -/
@[instance_reducible]
def netsId : @Functor.Braided FiniteNet _ T.monoidalCategory₀ T.symmetricCategory₀.toBraidedCategory
    FiniteNet _ T'.monoidalCategory₀ T'.symmetricCategory₀.toBraidedCategory (𝟭 FiniteNet) :=
  @braidedOfComparisons FiniteNet FiniteNet _ _ T.monoidalCategory₀ T'.monoidalCategory₀
    T.symmetricCategory₀.toBraidedCategory T'.symmetricCategory₀.toBraidedCategory (𝟭 FiniteNet)
    (Iso.refl _) (fun A B => asIso (netComparison T' (T.product₀ A B))) (netComparison_natural T T')
    (netComparison_associativity T T') (netComparison_unitality T T') (netComparison_braided T T')

/-- **Exactly one symmetric monoidal structure on the identity functor keeps the factors.** -/
theorem existsUnique_netsId :
    ∃! F : @Functor.Braided FiniteNet _ T.monoidalCategory₀ T.symmetricCategory₀.toBraidedCategory
      FiniteNet _ T'.monoidalCategory₀ T'.symmetricCategory₀.toBraidedCategory (𝟭 FiniteNet),
      ∀ (A B : FiniteNet) (I : Interval), KeepsFactors ((T'.product₀ A B).iso I)
        ((T.product₀ A B).iso I) (NetIso.hom (F.toMonoidal.toLaxMonoidal.μ A B) I) :=
  ⟨netsId T T', fun A B => isTensorMap_netComparison T' (T.product₀ A B), fun F hF =>
    @braided_ext FiniteNet FiniteNet _ _ T.monoidalCategory₀ T'.monoidalCategory₀
      T.symmetricCategory₀.toBraidedCategory T'.symmetricCategory₀.toBraidedCategory (𝟭 FiniteNet) F
      (netsId T T') fun A B => eq_netComparison T' (hF A B)⟩

end FurtherNotions.ConformalNets
