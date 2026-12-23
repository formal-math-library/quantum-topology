import Canon.InfinityCat.UnitTransformation
import Canon.LanglandsStatement.HalfTwistedModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData

/-!
# The vacuum Poincaré object

The map `p` from the stack of `N`-bundles with torus bundle `ρ(ω)` to the stack of `G`-bundles
pushes the exponential D-module forward to the vacuum Poincaré object, a half-twisted D-module.  It
corepresents the vacuum coefficient.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.3.

## Main definitions

* `LanglandsStatement.IsCorepresentedBy c A`: the object `A` corepresents the functor `c`.
* `LanglandsStatement.IsPoincareObject P θ A`: the object `A` is the vacuum Poincaré object.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands HopfAlgebra
  DerivedGeometry InfinityCat SSet

namespace LanglandsStatement

/-- The half-twisted D-module `A` corepresents the functor `c` to complexes, over complexes: the
functor `c` is right adjoint to the tensor product with `A`.

See more: glc-i-construction-functor p.12 -/
def IsCorepresentedBy {k : Type u} [CommRing k] [Algebra ℚ k] {Y : ClassicalPrestack k}
    {L : StackLine Y} (c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k))
    (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L,
    IsTensorWith A.1 (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
        (Ψ ≫ (halfTwisted L).ι) ∧
      IsRightAdjointOn Ψ (𝟙 _) c

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The half-twisted D-module `A` is the **vacuum Poincaré object** `p_! (χ^* exp)`, for the map `p`
from the stack of `N`-bundles with the torus bundle `ρ(ω)` to the stack of `G`-bundles, the
character `χ` and the exponential D-module `exp`: a universal arrow goes from `χ^* exp` to the
inverse image of `A`.

See more: glc-i-construction-functor p.12
Convention: p_! is the partial left adjoint of inverse image, needed at χ^* exp alone; the *-inverse image of exp is the inverse image of the crystal, shifted by -2 dim; the square root of L on N-bundles is constant. -/
def IsPoincareObject (P : Pinning k H Λ) (θ : X.left.Modules)
    {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ (F : SchemeTorsor P.toBorelTorus.torusGroup X)
    (χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory)
    (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) (d : ℤ)
    (V : ModuleCat.{u} k) (_ : Module.Invertible k V)
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
        (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
    (E : (Prestack.QCoh (bunUnipotentStack P.toBorelTorus X F).deRham : SSet.{u + 1}) _⦋0⦌),
    IsRhoTorsor P.toBorelTorus θ F ∧ IsExtensionCharacter P F χ ∧ IsExponentialCrystal e ∧
      (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
        (F := F)).IsSmoothOfDimension d ∧
      IsShift (Prestack.QCoh _ : SSet.{u + 1}) (-(2 * d))
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) E ∧
      ∃ a : Edge E (((halfTwisted L).ι ≫ Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
          (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))).app _ A),
        IsUniversalArrow ((halfTwisted L).ι ≫ Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap
            (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))) a

end LanglandsStatement

end
