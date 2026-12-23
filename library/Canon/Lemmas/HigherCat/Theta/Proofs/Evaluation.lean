import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.Theta.Proofs.SegalCovering
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.KanExtension

/-!
# `N`-fold Segal spaces and Segal sheaves on `Θ_N`

Every `N`-fold Segal space `C` comes from a Segal sheaf on Joyal's category `Θ_N`. The sheaf sends a
shape `T` to the space of homotopy coherent transformations from the nerve of `T` to `C`; at the
shape of a product of simplices this is the level of `C`, by evaluation at the identity.

## Main results

* `HigherCat.isWeakEquivalence_evalAt_thetaNerve`: the values at the products of simplices.
* `HigherCat.exists_isSegalSheaf`: every `N`-fold Segal space comes from a Segal sheaf.
-/

open CategoryTheory Opposite Simplicial Limits

universe u

namespace HigherCat

open CategoryTheory.Theta

/-- Evaluation at the identity is a weak equivalence from the coherent transformations out of the
nerve of a product of simplices to the level of an `N`-fold Segal space. -/
theorem isWeakEquivalence_evalAt_thetaNerve {N : ℕ} {C : NUpleSimplicialSpace.{u} N}
    (hC : IsNFoldSegal C) (hK : ∀ k, SSet.KanComplex (C.obj k))
    (m : (Fin N → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (coherentNat.evalAt
      (F := thetaNerve.{u} ((fromMultisimplex N).obj m.unop) ⋙ discrete) (G := C) m
        (ULift.up (𝟙 _))) := by
  induction N with
  | zero =>
    let w : UniversalElement (thetaNerve.{u} ((fromMultisimplex 0).obj m.unop)) m :=
      { elt := ULift.up (𝟙 _)
        arrow := fun _ => Quiver.Hom.op fun i => i.elim0
        map_arrow := fun _ => ULift.ext _ _ (Quiver.Hom.unop_inj (hom_ext_zero _ _))
        arrow_map := fun _ => Quiver.Hom.unop_inj (funext fun i => i.elim0) }
    exact w.isWeakEquivalence_evalAt C
  | succ N ih =>
    obtain ⟨p, rfl⟩ : ∃ p : SimplexCategoryᵒᵖ × (Fin N → SimplexCategory)ᵒᵖ,
        (splitIndex N).obj p = m :=
      ⟨(op (m.unop 0), op fun i => m.unop i.succ), congrArg op (funext fun i =>
        Fin.cases rfl (fun _ => rfl) i)⟩
    obtain ⟨k, m⟩ := p
    let T := (fromMultisimplex (N + 1)).obj ((splitIndex N).obj (k, m)).unop
    have h₁ := isIso_reindex_splitIndex N (thetaNerve.{u} T ⋙ discrete) C
    have h₂ := coherentNat.isIso_res (G := splitIndex N ⋙ C) (splitNerveIso.{u} T).hom
    have h₃ := coherentNat.precomp_evalAt (G := splitIndex N ⋙ C)
      (Functor.whiskerRight (splitNerveIso.{u} T).hom discrete) (k, m) (ULift.up (𝟙 _))
    refine (congrArg IsWeakEquivalence (coherentNat.reindex_evalAt (splitIndex N)
      (thetaNerve.{u} T ⋙ discrete) C (k, m) (ULift.up (𝟙 _)))).mp
        ((isWeakEquivalence_of_isIso _).comp (IsWeakEquivalence.of_comp_left
          (isWeakEquivalence_of_isIso (coherentNat.res (splitNerveIso.{u} T).hom
            (splitIndex N ⋙ C))) ((congrArg IsWeakEquivalence h₃).mpr ?_)))
    exact labelledSimplices.isWeakEquivalence_evalAt (m := k.unop.len)
      (Y := thetaNerve.{u} ((fromMultisimplex N).obj m.unop)) (G := splitIndex N ⋙ C)
      (initialOpOfTerminal (IsTerminal.ofUniqueHom toZero
        fun _ _ => funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _))
      (fun e => hC.isEssentiallyConstant_curry_zero e.unop) (fun _ => hK _)
      (fun e => hC.isSegalSpace_curry_comp_evaluation e)
      (fun _ => ⟨⟨(nonempty_hom _ _).some.op⟩⟩) (ULift.up (𝟙 _)) fun k =>
        ih (C := C.curry.obj k) (hC.curry_obj k.unop) (fun _ => hK _) m

/-- On the products of simplices, the presheaf on `Θ_N` of an `N`-fold Segal space `C` is `C`. -/
theorem areWeaklyEquivalent_coherentRan {N : ℕ} {C : NUpleSimplicialSpace.{u} N}
    (hC : IsNFoldSegal C) (hK : ∀ k, SSet.KanComplex (C.obj k)) :
    CobordismProgram.AreWeaklyEquivalent C
      ((fromMultisimplex N).op ⋙ coherentRan (fromMultisimplex N).op C) := by
  have h₁ : CobordismProgram.AreWeaklyEquivalent C (cobar C) :=
    .rel _ _ ⟨cobar.unit C, cobar.isWeakEquivalence_unit_app C⟩
  refine h₁.trans _ _ _ (.symm _ _ (.rel _ _ ⟨(FurtherTheorems.TangleHypothesis.ranRestrict
    (fromMultisimplex N).op).app C, fun m => (cobar.isWeakEquivalence_eval C m).of_comp_right
      ((FurtherTheorems.TangleHypothesis.ranRestrict_eval (fromMultisimplex N).op C m).symm ▸
        isWeakEquivalence_evalAt_thetaNerve hC hK m)⟩))

/-- **Every `N`-fold Segal space comes from a Segal sheaf on `Θ_N`.** -/
theorem exists_isSegalSheaf {N : ℕ} {C : NUpleSimplicialSpace.{u} N} (hC : IsNFoldSegal C)
    (hK : ∀ k, SSet.KanComplex (C.obj k)) :
    ∃ F : (Theta N)ᵒᵖ ⥤ TopCat.{u}, IsSegalSheaf F ∧ CobordismProgram.AreWeaklyEquivalent C
      ((fromMultisimplex N).op ⋙ F ⋙ TopCat.toSSet) :=
  ⟨_, isSegalSheaf_coherentRan hC hK, (areWeaklyEquivalent_coherentRan hC hK).trans _ _ _
    (areWeaklyEquivalent_toTop _)⟩

end HigherCat
