/-
A Habiro Hopf algebra is a factorizable anomaly-free BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.Lemmas.FurtherTheory.HabiroHopf.Integral
import Canon.Lemmas.FurtherTheory.HabiroHopf.PairProduct

/-!
# A Habiro Hopf algebra is a factorizable anomaly-free BP Hopf algebra

Twisted cocommutativity and braided cocommutativity of the adjoint action express the double
crossing by the action of the copairing, which is axiom `(r9)`.

## Main definitions

* `StatementNotions.HabiroHopfObj.toBP A`: the BP Hopf algebra.

## Main results

* `StatementNotions.HabiroHopfObj.isFactorizable_toBP`, `isAnomalyFree_toBP`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BPHopfObj
open HandleCalculus HandleCalculus.FreeBP HandleCalculus.BP
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

namespace HabiroHopfObj

variable (A : HabiroHopfObj X)

/-- The integrals of a Habiro Hopf algebra. -/
def integrals : @Integrals C _ _ _ X A.hopf :=
  letI := A.hopf
  ⟨A.antipodeInv, A.antipode_antipodeInv, A.antipodeInv_antipode, A.integral, A.cointegral,
    A.comul_integral, A.mulL_cointegral, A.cointegral_integral, A.cointegral_antipode,
    A.antipode_integral⟩

/-- The double crossing carries the over insertion of the copairing to the middle one. -/
theorem overAct_copairing : letI := A.hopf
    overAct (adjointAct X) A.copairing =
      (β_ X X).inv ≫ (β_ X X).inv ≫ midAct (adjointAct X) A.copairing := by
  let := A.hopf
  set a := adjointAct X with ha'
  have ha : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a := IsModule.adjoint.mul_act
  have hs := generate_left (X := X) (IsModule.adjoint (X := X))
  rw [tensorAct_unitNext, ← ha'] at hs
  have : IsSplitEpi (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ a) := IsSplitEpi.mk' ⟨_, hs⟩
  have hT : (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ a) ≫ (β_ X X).inv ≫ (β_ X X).inv =
      (Δ[X] ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom ≫ X ◁ a := by
    have h := congrArg (· ≫ (β_ X X).inv) A.adjointAct_cocomm
    simp only [Category.assoc] at h ⊢
    rw [← h, BraidedCategory.braiding_inv_naturality_left,
      BraidedCategory.braiding_tensor_right_inv]
    simp [ha']
  rw [← cancel_epi (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ a), act_overAct a _ ha, ← comul_monodromy,
    ← Category.assoc Δ[X], ← act_midAct a _ ha, ← hT]
  simp only [Category.assoc]

/-- `(r9)`: the crossing. -/
theorem braiding_eq : letI := A.hopf
    braidingComposite 𝒮[X] A.copairing = (β_ X X).hom := by
  let := A.hopf
  set a := adjointAct X with ha'
  have ha : A.integrals.adOp = a := adOp_eq_adjointAct A.adjointAct_cocomm _
  have hm : μ[X] ▷ X ≫ a = (α_ X X X).hom ≫ X ◁ a ≫ a := IsModule.adjoint.mul_act
  have h₁ := underAct_braiding a (A.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]))
  rw [Category.assoc, copairing_reversal, overAct_copairing, Iso.hom_inv_id_assoc] at h₁
  have h₂ : underAct a (A.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ≫ underAct a (A.copairing ≫ 𝒮[X] ▷ X) =
      𝟙 (X ⊗ X) := by
    rw [underAct_underAct _ hm, ← tensorHom_id, pair_mul_pair A.copairing_comul
      A.copairing_counit_right (by rw [id_tensorHom, HopfObj.antipode_right]),
      underAct_one IsModule.adjoint.one_act]
  have h₃ : midAct a A.copairing =
      (β_ X X).hom ≫ underAct a (A.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ≫ (β_ X X).hom := by
    rw [h₁, Iso.hom_inv_id_assoc]
  rw [braidingComposite_eq A.integrals A.copairing_comul A.comul_copairing A.copairing_reversal, ha,
    h₃]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, h₂, Category.comp_id]

/-- The BP Hopf algebra of a Habiro Hopf algebra. -/
def toBP : BPHopfObj X :=
  letI := A.hopf
  { hopf := A.hopf
    antipodeInv := A.antipodeInv
    antipode_antipodeInv := A.antipode_antipodeInv
    antipodeInv_antipode := A.antipodeInv_antipode
    integral := A.integral
    cointegral := A.cointegral
    ribbon := A.ribbonIso
    copairing := A.copairing
    comul_integral := A.comul_integral
    cointegral_mul := A.mulL_cointegral
    cointegral_integral := A.cointegral_integral
    cointegral_antipode := A.cointegral_antipode
    antipode_integral := A.antipode_integral
    ribbon_antipode := A.ribbonIso_antipode
    ribbon_counit := A.ribbonIso_counit
    ribbon_mul := mulL_whiskerRight_mul _
    copairing_eq := A.copairing_eq_ribbonIso
    copairing_comul := A.copairing_comul
    ribbonInv_comul := A.ribbonInv_comul
    braiding_eq := A.braiding_eq }

/-- The BP Hopf algebra of a Habiro Hopf algebra is factorizable. -/
theorem isFactorizable_toBP : A.toBP.IsFactorizable :=
  rfl

/-- The BP Hopf algebra of a Habiro Hopf algebra is anomaly-free. -/
theorem isAnomalyFree_toBP : A.toBP.IsAnomalyFree := by
  let := A.hopf
  have h : η[X] ≫ A.ribbonIso.hom ≫ A.ribbonIso.inv ≫ A.ribbonForm = 𝟙 (𝟙_ C) := by
    rw [Iso.hom_inv_id_assoc, one_ribbonForm]
  exact h

end HabiroHopfObj

end StatementNotions
