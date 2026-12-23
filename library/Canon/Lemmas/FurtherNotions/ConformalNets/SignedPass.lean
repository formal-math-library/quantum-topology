/-
The cells of nets with signs on the right identity pass.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityExpansionAxioms
import Canon.Lemmas.VonNeumann.ConnesFusion.Faithful
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible

/-!
# The cells of nets with signs on the right identity pass

Multiplying the right identity pass with the signs of sectors keeps it natural and monoidal, so the
result is again the data of a dicategory object in symmetric monoidal categories. It breaks the
axiom that relates the two passes, so these data are those of no dicategory object.

## Main definitions

* `FurtherNotions.ConformalNets.signedPass`: the cells.

## Main results

* `FurtherNotions.ConformalNets.nontrivial_vertical`: a vertical fusion with a faithful sector above is
  nonzero.
* `FurtherNotions.ConformalNets.not_passL_passR_signedPass`: an axiom fails.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (smc)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **The cells of nets with signs on the right identity pass.** -/
abbrev signedPass (C : LawfulChoices) : Dicategory.Transformations smc.{1, 0} :=
  { C.transformations with
    passR := fun h => C.passRight h ≪≫ signIso.app _
    passR_source := fun h => isEqToHom_upper _ (C.passRight_boundary h).1
    passR_target := fun h => isEqToHom_lower _ (C.passRight_boundary h).2
    passR_isTwoIso := C.transformations.passR_isTwoIso.trans_app signIso isMonoidal_signIso }

/-- The lower half acts faithfully on a right identity sector. -/
theorem injective_right_rightUnit (O : Operations) {A B : FiniteNet} (D : Defect A B) :
    Function.Injective (O.rightUnit D).sector.toBimodule.right := by
  obtain ⟨-, -, H, U, -, -, ⟨S, W, -, hW⟩, -, -, -, -, hU⟩ := O.isRightIdentity_rightUnit D
  refine fun y y' h => S.right_injective <| MulOpposite.unop_injective <|
    ContinuousLinearMap.ext fun v => W.injective ((hW y v).trans (Eq.trans ?_ (hW y' v).symm))
  exact U.injective ((hU _ _).trans ((DFunLike.congr_fun (congrArg MulOpposite.unop h) _).trans
    (hU _ _).symm))

/-- **A vertical fusion with a faithful sector above is nonzero.** -/
theorem nontrivial_vertical (O : Operations) {A B : FiniteNet} {D E F : Defect A B}
    (H : DefectSector D E) (K : DefectSector E F)
    (hH : Function.Injective H.sector.toBimodule.right) [Nontrivial K.sector.space] :
    Nontrivial (O.vertical H K).sector.space := by
  by_contra h
  have := not_nontrivial_iff_subsingleton.1 h
  let V := O.verticalFusion H K
  have : Subsingleton V.product.toBimodule.space := V.iso.injective.subsingleton
  obtain ⟨v, hv⟩ := exists_ne (0 : K.sector.space)
  exact hv (DFunLike.congr_fun (V.product.mapSecond_injective V.product hH
    (B := ContinuousLinearMap.id ℂ _) (B' := 0) (hB := fun _ => rfl)
    (hB' := fun n => by simp) (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)) v)

/-- The last of three isomorphisms of a chain can be composed later. -/
theorem comp_hom_glue {X : Type*} [Category X] {a b c d e f g : X} (p : a ≅ b) (q : c ≅ d)
    (r : e ≅ f) (s : f ≅ g) (h₁ : b = c) (h₂ : d = e) :
    (glue h₁ p (glue h₂ q (r ≪≫ s))).hom = (glue h₁ p (glue h₂ q r)).hom ≫ s.hom := by
  simp

/-- **The axiom that relates the two passes fails** at a nonzero defect from a net with an odd
exponent. -/
theorem not_passL_passR_signedPass (C : LawfulChoices) {A B : FiniteNet} (D : Defect A B)
    [Nontrivial (D.net.alg BiInterval.standard).Elements] (hA : ¬Even (exponent A.net)) :
    ¬Dicategory.Diagram.D3_24 (signedPass C) := by
  intro h
  have : Nontrivial (C.op.leftUnit D).sector.space := by
    obtain ⟨-, -, H, U, -, -, ⟨S, W, -⟩, -⟩ := C.op.isLeftIdentity_leftUnit D
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    have : Subsingleton S.space := (U.injective.comp W.injective).subsingleton
    exact zero_ne_one (S.rep_injective (Subsingleton.elim (S.rep 0) _))
  have hV := nontrivial_vertical C.op (C.op.rightUnit (C.op.comp (Defect.identity A) D))
    (C.op.leftUnit D) (injective_right_rightUnit C.op _)
  have h₁ := C.passL_passR ⟨A, B, D⟩
  exact @comp_signHom_ne _ _ _ hV hA ((comp_hom_glue ..).symm.trans
    ((cancel_mono _).1 ((h ⟨A, B, D⟩).trans h₁.symm)))

end FurtherNotions.ConformalNets
