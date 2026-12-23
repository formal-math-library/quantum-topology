import Canon.Lemmas.Links3.Proofs.Khovanov.CircleDeath
import Canon.Other.Proofs.Lemmas.LinkHomology.MorseMoves

/-!
# The generators of a diagram with an added circle

Some proofs identify the generators of the Khovanov complex of a link diagram with one more free
circle with the pairs of a generator of the diagram and a label of the new circle. For a planar
diagram this is the effect on the generators of the official identification
`KhovanovB.circleTensor` of the chains of the larger diagram with the tensor product of the chains
of the diagram and the algebra with the basis `1`, `x`.
-/

noncomputable section

open Canon.LinkHomology KhovanovB Diagram.PD TensorProduct

namespace Published3.Links.Khovanov

variable (D : Canon.LinkDiagram) (hD : D.IsPlanar)

/-- The pair of a generator and a label is the enhanced state with this label on the added
circle. -/
theorem extendEquiv_generatorEquiv (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD))
    (ℓ : Bool) : extendEquiv D (generatorEquiv _ hD x, labelEquiv ℓ) =
      addCircleGenerator D hD (x.addLoop ℓ) := by
  obtain ⟨⟨g, m⟩, h⟩ := (extendEquiv D).surjective (addCircleGenerator D hD (x.addLoop ℓ))
  have hg : generatorEquiv _ hD x = g := (agreeOffNewCircle_extendLabel_iff _ g m).1 <| by
    rw [show extendLabel g m = _ from h, agreeOffNewCircle_generatorEquiv_iff,
      EnhancedState.removeLoop_addLoop]
  have hm : m = labelEquiv ℓ := by
    rw [← extendLabel_last g m, show extendLabel g m = _ from h]
    refine (label_generatorEquiv_inr D.addCircle.toUnorientedDiagram hD _ (Fin.last _)).trans ?_
    exact congrArg labelEquiv (EnhancedState.loopLabel_addLoop x ℓ)
  rw [hg, ← hm, h]

/-- **The generators of a diagram with an added circle.** The official identification of the
chains sends the tensor product of a generator `x` and of the element `1` or `x` of the algebra to
the generator that the pair of `x` and this label is. -/
theorem extendEquiv_agreement (R : Type*) [CommRing R]
    (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) (ℓ : Bool) :
    circleTensor R (ofUnoriented D.toUnorientedDiagram hD)
        (Pi.single x 1 ⊗ₜ[R] if ℓ = true then DualNumber.eps else 1) =
      Pi.single ((addCircleGenerator D hD).symm
        (extendEquiv D (generatorEquiv _ hD x, labelEquiv ℓ))) 1 := by
  rw [extendEquiv_generatorEquiv, Equiv.symm_apply_apply]
  funext S
  obtain ⟨⟨y, m⟩, rfl⟩ := (EnhancedState.addLoopEquiv _).surjective S
  have h : Pi.single (M := fun _ => R) (x.addLoop ℓ) 1 (y.addLoop m) =
      if y = x ∧ m = ℓ then 1 else 0 := by
    rw [Pi.single_apply]
    exact if_congr ((EnhancedState.addLoopEquiv _).injective.eq_iff (a := (y, m))
      (b := (x, ℓ)) |>.trans Prod.ext_iff) rfl rfl
  refine Eq.trans ?_ h.symm
  change circleTensor R _ _ (y.addLoop m) = _
  cases ℓ
  · rw [if_neg Bool.false_ne_true, circleTensor_tmul_one_apply, EnhancedState.removeLoop_addLoop,
      EnhancedState.loopLabel_addLoop, Pi.single_apply]
    cases m <;> simp
  · rw [if_pos rfl, circleTensor_tmul_eps_apply, EnhancedState.removeLoop_addLoop,
      EnhancedState.loopLabel_addLoop, Pi.single_apply]
    cases m <;> simp

end Published3.Links.Khovanov
