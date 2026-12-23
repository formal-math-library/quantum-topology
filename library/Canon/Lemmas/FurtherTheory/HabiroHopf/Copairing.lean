/-
The copairing of a Habiro Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.CopairingInverse
import Canon.Lemmas.FurtherTheory.HabiroHopf.CocommutativeLinear
import Canon.Lemmas.FurtherTheory.HabiroHopf.RibbonMorphism

/-!
# The copairing of a Habiro Hopf algebra

The ribbon morphism of a Habiro Hopf algebra has the properties `(r3)`–`(r6)` of that of a BP Hopf
algebra.  So the copairing is fixed by reversal with the antipode, multiplicative in both legs and
invariant under the adjoint action.

## Main results

* `StatementNotions.HabiroHopfObj.copairing_eq_ribbonIso`: the copairing in terms of the ribbon
  morphism.
* `StatementNotions.HabiroHopfObj.copairing_antipode`, `copairing_linear`: its symmetries.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonCopairing HandleCalculus.BP HandleCalculus.FreeBP
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace HabiroHopfObj

variable [BraidedCategory C] (A : HabiroHopfObj X)

/-- `(r4)`: the ribbon morphism preserves the counit. -/
theorem ribbonIso_counit : letI := A.hopf
    A.ribbonIso.hom ≫ ε[X] = ε[X] :=
  letI := A.hopf
  mulL_counit _ (inverse_counit A.pmul_ribbonInv A.ribbon_counit)

/-- `(r3)`: the ribbon morphism commutes with the antipode. -/
theorem ribbonIso_antipode : letI := A.hopf
    A.ribbonIso.hom ≫ 𝒮[X] = 𝒮[X] ≫ A.ribbonIso.hom := by
  let := A.hopf
  rw [ribbonIso_hom, mulL_antipode, inverse_antipode A.pmul_ribbon A.ribbon_antipode,
    mulL_ribbonInv]

/-- `(r6)`: the copairing in terms of the ribbon morphism. -/
theorem copairing_eq_ribbonIso : letI := A.hopf
    A.copairing = η[X] ≫ A.ribbonIso.inv ≫ Δ[X] ≫ (A.ribbonIso.hom ⊗ₘ A.ribbonIso.hom) := by
  let := A.hopf
  rw [ribbonIso_inv, one_comp_mulL_assoc, ribbonIso_hom]
  nth_rw 2 [mulL_ribbonInv]
  exact A.copairing_eq

/-- The counit on the right leg of the copairing gives the unit. -/
theorem copairing_counit_right : letI := A.hopf
    A.copairing ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X] :=
  letI := A.hopf
  counit_right A.mulL_ribbon A.pmul_ribbon A.pmul_ribbonInv A.ribbon_counit A.copairing_eq

/-- The counit on the left leg of the copairing gives the unit. -/
theorem copairing_counit_left : letI := A.hopf
    A.copairing ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X] :=
  letI := A.hopf
  counit_left A.mulL_ribbon A.pmul_ribbon A.pmul_ribbonInv A.ribbon_counit A.copairing_eq

/-- The copairing is fixed by reversal with the antipode on both legs. -/
theorem copairing_reversal : letI := A.hopf
    A.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom = A.copairing :=
  letI := A.hopf
  reversal A.mulL_ribbon A.pmul_ribbon A.ribbon_antipode A.copairing_eq

/-- `(h6')`: the coproduct of the left leg of the copairing. -/
theorem comul_copairing : letI := A.hopf
    A.copairing ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
      A.copairing ≫ ((ρ_ X).inv ≫ X ◁ A.copairing ≫ (α_ X X X).inv) ▷ X ≫
        (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X] :=
  letI := A.hopf
  comul_left A.mulL_ribbon A.pmul_ribbon A.ribbon_antipode A.copairing_eq A.copairing_comul

/-- The antipode can be on either leg of the copairing. -/
theorem copairing_antipode : letI := A.hopf
    A.copairing ≫ 𝒮[X] ▷ X = A.copairing ≫ X ◁ 𝒮[X] :=
  letI := A.hopf
  antipode_leg A.copairing_comul A.copairing_counit_right A.comul_copairing A.copairing_counit_left

/-- The adjoint action is braided cocommutative. -/
theorem adjointAct_cocomm : letI := A.hopf
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAct X ▷ X =
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X ≫ (β_ X X).inv := by
  let := A.hopf
  rw [adjointAct_eq_convRight]
  exact A.isBraidedCocommutative

/-- The copairing is invariant under the adjoint action. -/
theorem copairing_linear : letI := A.hopf
    IsLinear (trivialAct X (𝟙_ C)) (tensorAct (adjointAct X) (adjointAct X)) A.copairing := by
  let := A.hopf
  have hl : X ◁ A.ribbonIso.hom ≫ μ[X] = μ[X] ≫ A.ribbonIso.hom := by
    rw [ribbonIso_hom, mulL_ribbonInv, whiskerLeft_mulR_mul]
  exact pair_linear_of_ribbon A.adjointAct_cocomm A.copairing_eq_ribbonIso
    (isLinear_of_mul hl (mulL_whiskerRight_mul _))

end HabiroHopfObj

end StatementNotions
