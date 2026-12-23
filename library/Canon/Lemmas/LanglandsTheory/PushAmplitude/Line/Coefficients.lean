import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairCompact
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Presentation
import Mathlib.Algebra.Field.Opposite
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coefficients on a chart with polynomial values

Let a functor `G` have polynomial values in `t` on the morphisms out of `U`, let the image of `U`
be compact and let the endomorphisms of `U` form a skew field commuting with `t`.  Then `t` extends
to sums of copies of `U`, the morphisms from the image of `U` to any object have bases over the
endomorphisms, and the image of a sum of copies of `U` has classes in degree zero only.

## Main results

* `LanglandsTheory.LineStep.exists_extend`: the coordinate on sums of copies.
* `LanglandsTheory.LineStep.exists_coefficients_of_basis`: bases of classes.
* `LanglandsTheory.LineStep.eq_zero_of_shift`: the degrees of classes.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated CompactThick
open scoped ZeroObject

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E] {G : D ⥤ E}
  [G.Additive] {U : D} {t : End (G.obj U)} (h : G.PolynomialAt t)

include h

/-- Polynomial values are faithful on constants. -/
theorem map_injective_of_polynomialAt {W : D} {f g : U ⟶ W} (e : G.map f = G.map g) : f = g := by
  refine Finsupp.single_injective 0 ((h.bijective W).1 ?_)
  rw [G.polynomialHom_single, G.polynomialHom_single, pow_zero, End.one_def, id_comp, id_comp]
  exact e

variable [HasCoproducts.{w} D] [HasCoproducts.{w} E]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G]
  (hO : factorsFiniteSums.{w} E (G.obj U))

include hO

omit [HasCoproducts.{w} D] in
/-- The object of coefficients is compact. -/
theorem factorsFiniteSums_of_polynomialAt : factorsFiniteSums.{w} D U := fun J Y _ f => by
  obtain ⟨s, hs⟩ := exists_comp_map_sigmaRestrict G hO Y (G.map f)
  exact ⟨s, map_injective_of_polynomialAt h ((G.map_comp _ _).trans hs)⟩

/-- The coordinate extends to sums of copies of `U`. -/
theorem exists_extend (hc : ∀ a : U ⟶ U, (t : _ ⟶ _) ≫ G.map a = G.map a ≫ t) (J : Type w) :
    ∃ τ : G.obj (∐ fun _ : J => U) ⟶ G.obj (∐ fun _ : J => U),
      ∀ f, G.map f ≫ τ = (t : _ ⟶ _) ≫ G.map f := by
  obtain ⟨τ, hτ⟩ := exists_map_ι_comp G (Y := fun _ : J => U)
    fun j => (t : _ ⟶ _) ≫ G.map (Sigma.ι (fun _ : J => U) j)
  refine ⟨τ, fun f => ?_⟩
  obtain ⟨s, hs⟩ := factorsFiniteSums_of_polynomialAt h hO (fun _ : J => U) f
  rw [← hs, sigmaRestrict, Preadditive.comp_sum, G.map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← assoc f, G.map_comp, assoc, hτ, ← assoc, ← hc, assoc]

omit [HasCoproducts.{w} E] h hO in
/-- An endomorphism ring in which every non-zero element is invertible has bases of classes. -/
theorem exists_coefficients_of_basis [Nontrivial (End U)]
    (hdiv : ∀ a : U ⟶ U, a ≠ 0 → IsIso a) [LocallySmall.{w} E]
    (hU : factorsFiniteSums.{w} D U) (M : E) :
    ∃ (J : Type w) (β : G.obj (∐ fun _ : J => U) ⟶ M),
      Function.Bijective fun v : U ⟶ ∐ fun _ : J => U => G.map v ≫ β := by
  classical
  let _ : DivisionRing (End U) := DivisionRing.ofIsUnitOrEqZero fun a =>
    (eq_or_ne a 0).symm.imp_left fun ha => (isUnit_iff_isIso a).2 (hdiv a ha)
  let _ : Module (End U)ᵐᵒᵖ (G.obj U ⟶ M) :=
    { smul := fun a x => G.map a.unop ≫ x
      one_smul := fun x => ((congrArg (· ≫ x) (G.map_id U))).trans (id_comp x)
      mul_smul := fun a b x => (congrArg (· ≫ x) (G.map_comp a.unop b.unop)).trans (assoc _ _ _)
      smul_zero := fun _ => comp_zero
      smul_add := fun _ _ _ => Preadditive.comp_add _ _ _ _ _ _
      add_smul := fun a b x =>
        (congrArg (· ≫ x) G.map_add).trans (Preadditive.add_comp _ _ _ _ _ _)
      zero_smul := fun x => (congrArg (· ≫ x) (G.map_zero U U)).trans zero_comp }
  let b := Module.Basis.ofVectorSpace (End U)ᵐᵒᵖ (G.obj U ⟶ M)
  let I := Module.Basis.ofVectorSpaceIndex (End U)ᵐᵒᵖ (G.obj U ⟶ M)
  have : Small.{w} (G.obj U ⟶ M) := inferInstance
  have : Small.{w} I := small_of_injective (f := (b : I → (G.obj U ⟶ M))) b.injective
  let J := Shrink.{w} I
  let b' := b.reindex (equivShrink I)
  obtain ⟨β, hβ⟩ := exists_map_ι_comp G (Y := fun _ : J => U) fun j => b' j
  refine ⟨J, β, fun v v' e => sub_eq_zero.1 ?_, fun x => ?_⟩
  · have hd : G.map (v - v') ≫ β = 0 := by
      rw [G.map_sub, Preadditive.sub_comp]
      exact sub_eq_zero.2 e
    obtain ⟨s, hs⟩ := hU (fun _ : J => U) (v - v')
    rw [← hs, sigmaRestrict, Preadditive.comp_sum] at hd ⊢
    simp only [G.map_sum, Preadditive.sum_comp, ← assoc ((v - v')), G.map_comp] at hd
    have hli := linearIndependent_iff'.1 b'.linearIndependent s
      (fun j => MulOpposite.op ((v - v') ≫ sigmaProj (fun _ : J => U) j)) (by
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hd
        rw [assoc, hβ, ← G.map_comp]
        rfl)
    refine Finset.sum_eq_zero fun j hj => ?_
    have := MulOpposite.op_injective (a₁ := (v - v') ≫ sigmaProj (fun _ : J => U) j) (a₂ := 0)
      (hli j hj)
    rw [← assoc, this, zero_comp]
  · refine ⟨(b'.repr x).sum fun j a => a.unop ≫ Sigma.ι (fun _ : J => U) j, ?_⟩
    dsimp only
    conv_rhs => rw [← b'.linearCombination_repr x, Finsupp.linearCombination_apply]
    rw [Finsupp.sum, G.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [G.map_comp, assoc, hβ]
    rfl

variable [HasShift D ℤ] [HasShift E ℤ] [G.CommShift ℤ]

/-- No classes in other degrees at sums of copies of `U`. -/
theorem eq_zero_of_shift (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ U⟦m⟧, f = 0) (J : Type w) {m : ℤ}
    (hm : m ≠ 0) (x : G.obj U ⟶ (G.obj (∐ fun _ : J => U))⟦m⟧) : x = 0 := by
  have hf : ∀ f : U ⟶ (∐ fun _ : J => U)⟦m⟧, f = 0 := fun f => by
    let e : (∐ fun _ : J => U⟦m⟧) ≅ (∐ fun _ : J => U)⟦m⟧ :=
      (PreservesCoproduct.iso (shiftFunctor D m) fun _ : J => U).symm
    obtain ⟨s, hs⟩ := factorsFiniteSums_of_polynomialAt h hO (fun _ : J => U⟦m⟧) (f ≫ e.inv)
    rw [← cancel_mono e.inv, zero_comp, ← hs, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← assoc, hU m hm (_ ≫ sigmaProj (fun _ : J => U⟦m⟧) j), zero_comp]
  obtain ⟨p, hp⟩ := (h.bijective _).2 (x ≫ ((G.commShiftIso m).app _).inv)
  rw [show p = 0 from Finsupp.ext fun k => hf _, map_zero] at hp
  exact (cancel_mono ((G.commShiftIso m).app _).inv).1 (hp.symm.trans zero_comp.symm)

end LanglandsTheory.LineStep
