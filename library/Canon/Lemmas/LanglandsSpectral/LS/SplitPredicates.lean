import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSquareZero
import Canon.Lemmas.InfinityCat.FibreTransports

/-!
# Behaviour of prestacks on split square-zero extensions

The deformations of a point over an ordinary algebra `T` along the split extensions `T ⊕ N[n]`
decide whether a map of Postnikov local prestacks is smooth or an equivalence.  We name the three
conditions on components that the proof of the geometry of local systems uses; the quotient of
`T ⊕ N[n]` by the ideal of the summand stands for `T`, as in the lemmas on relative lifting.

## Main definitions

* `LanglandsSpectral.InjectiveOnShift F n`: a point over `T` has one component of deformations
  over `T ⊕ N[n]`.
* `LanglandsSpectral.InjectiveOnShiftMap f n`: a deformation whose image is trivial is trivial.
* `LanglandsSpectral.SurjectiveOnShiftMap f n`: deformations of an image lift to the source.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Points over `T ⊕ N[n]` that project to one component over `T` are in one component. -/
def InjectiveOnShift (F : Over (animatedAlgebras k : SSet.{u + 1})) (n : ℤ) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (x x' : (algebraFibre F (squareZeroShift k T N n)) _⦋0⦌)
    (y : (algebraFibre F (commQuotient (splitSquareZero k T N n).isDGIdeal_ann)) _⦋0⦌),
    Transports (resolvedClass (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)) x y →
    Transports (resolvedClass (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)) x' y →
    SSet.π₀.mk x = SSet.π₀.mk x'

/-- A deformation `x` over `T ⊕ N[n]` of a point `y` is in the component of the trivial one `x'`
as soon as their images are in one component: `f` kills no deformation. -/
def InjectiveOnShiftMap {P Q : Over (animatedAlgebras k : SSet.{u + 1})} (f : P ⟶ Q) (n : ℤ) :
    Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (x x' : (algebraFibre P (squareZeroShift k T N n)) _⦋0⦌)
    (y : (algebraFibre P (commQuotient (splitSquareZero k T N n).isDGIdeal_ann)) _⦋0⦌),
    Transports (resolvedClass (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)) x y →
    Transports (resolvedClass (splitSection k T N n)) y x' →
    SSet.π₀.mk ((SSet.overFibreMap f (resolvedPoint (squareZeroShift k T N n))).app _ x) =
      SSet.π₀.mk ((SSet.overFibreMap f (resolvedPoint (squareZeroShift k T N n))).app _ x') →
    SSet.π₀.mk x = SSet.π₀.mk x'

/-- Every deformation over `T ⊕ N[n]` of the image of a point is the image of a deformation of
that point. -/
def SurjectiveOnShiftMap {P Q : Over (animatedAlgebras k : SSet.{u + 1})} (f : P ⟶ Q) (n : ℤ) :
    Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (z : (algebraFibre Q (squareZeroShift k T N n)) _⦋0⦌)
    (y : (algebraFibre P (commQuotient (splitSquareZero k T N n).isDGIdeal_ann)) _⦋0⦌),
    Transports (resolvedClass (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)) z
      ((SSet.overFibreMap f
        (resolvedPoint (commQuotient (splitSquareZero k T N n).isDGIdeal_ann))).app _ y) →
    ∃ x : (algebraFibre P (squareZeroShift k T N n)) _⦋0⦌,
      Transports (resolvedClass (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann)) x y ∧
        SSet.π₀.mk ((SSet.overFibreMap f (resolvedPoint (squareZeroShift k T N n))).app _ x) =
          SSet.π₀.mk z

end LanglandsSpectral

end
