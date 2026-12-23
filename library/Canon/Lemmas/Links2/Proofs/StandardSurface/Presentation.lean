import Canon.Published2.SurfacePresentation
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.StandardModel

/-!
# The presentation of the group of the standard surface

The proofs send the standard generators of a surface group to `2 g` loops on the standard surface of
genus `g`.  These loops present its fundamental group in the official sense, and the homomorphism of
the proofs is the isomorphism of the official presentation.

## Main results

* `Published2.Links.StandardSurface.isPresentation_loops`: the loops satisfy the hypothesis of the
  official presentation.
* `Published2.Links.StandardSurface.exists_presentation_eq`: the two presentations agree.
-/

open Canon Canon.SurfaceWord

namespace Published2.Links.StandardSurface

/-- The generators of a surface group, listed as pairs and as two families. -/
private def pairs (g : ℕ) : Fin g × Fin 2 ≃ Fin g ⊕ Fin g where
  toFun p := ![Sum.inl p.1, Sum.inr p.1] p.2
  invFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  left_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- The two groups with the product of commutators as the only relator are isomorphic, by the
renaming of the generators. -/
private theorem exists_equiv (g : ℕ) :
    ∃ e : PresentedGroup {orientableWord g} ≃* PresentedGroup {SurfaceGroup.relator g},
      ∀ x, e (PresentedGroup.of x) = PresentedGroup.of (pairs g x) := by
  have h : FreeGroup.freeGroupCongr (pairs g) '' {orientableWord g} =
      {SurfaceGroup.relator g} := by
    simp [pairs, orientableWord, SurfaceGroup.relator, map_list_prod, List.map_ofFn,
      Function.comp_def, commutatorElement_def]
  exact h ▸ ⟨PresentedGroup.equivPresentedGroup _ (pairs g), fun x => rfl⟩

/-- **The loops of the standard surface.**  The loops to which the proofs send the standard
generators present the fundamental group of the standard surface of genus `g`, with the product of
the commutators as the only relator. -/
theorem isPresentation_loops (g : ℕ) :
    (FreeGroup.lift (Sum.elim (fun i => StandardSurface.presentation g (.of (i, 0)))
      fun i => StandardSurface.presentation g (.of (i, 1)))).IsPresentation
        {SurfaceGroup.relator g} := by
  obtain ⟨e, he⟩ := exists_equiv g
  set f := (StandardSurface.presentation g).comp e.symm.toMonoidHom
  have hf : Function.Bijective f :=
    (StandardSurface.bijective_presentation g).comp e.symm.bijective
  have h : FreeGroup.lift (Sum.elim (fun i => StandardSurface.presentation g (.of (i, 0)))
      fun i => StandardSurface.presentation g (.of (i, 1))) = f.comp (PresentedGroup.mk _) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    have : e.symm (.of x) = .of ((pairs g).symm x) :=
      e.symm_apply_eq.2 (by rw [he, Equiv.apply_symm_apply])
    rw [FreeGroup.lift_apply_of]
    refine .trans ?_ congr(StandardSurface.presentation g $this).symm
    rcases x with i | i <;> rfl
  rw [h]
  exact ⟨hf.2.comp (QuotientGroup.mk'_surjective _),
    (MonoidHom.ker_comp_of_injective _ _ hf.1).trans (QuotientGroup.ker_mk' _)⟩

/-- **The presentations of the group of the standard surface.**  The homomorphism of the proofs is
the isomorphism of the official presentation, when the generators are named in the same way. -/
theorem exists_presentation_eq (g : ℕ) :
    ∃ e : PresentedGroup {orientableWord g} ≃* SurfaceGroup g,
      (∀ i, e (.of (i, 0)) = .of (.inl i) ∧ e (.of (i, 1)) = .of (.inr i)) ∧
      ∀ x, SurfacePresentation.presentation _ _ (isPresentation_loops g) (e x) =
        StandardSurface.presentation g x := by
  obtain ⟨e, he⟩ := exists_equiv g
  refine ⟨e, fun i => ⟨he _, he _⟩, DFunLike.congr_fun (f := (MulEquiv.toMonoidHom
    (SurfacePresentation.presentation _ _ (isPresentation_loops g))).comp e.toMonoidHom)
      (PresentedGroup.ext fun ⟨i, j⟩ => ?_)⟩
  refine congr(SurfacePresentation.presentation _ _ (isPresentation_loops g) $(he (i, j))).trans ?_
  fin_cases j
  · exact FreeGroup.lift_apply_of
  · exact FreeGroup.lift_apply_of

end Published2.Links.StandardSurface
