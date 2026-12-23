/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Kernel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Marks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Theory.Extends

/-!
# Marks as frames of the graph HQFT

The marks of a surface without marked points are frames, in which cobordisms without graph have the
values of fillings as matrices.

## Main definitions

* `FurtherTheory.GraphHQFT.markFrames`: these frames.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {hS : IsGCentreConstruction γ S} {hγ : γ.IsGFusion k}
  {n : G → ℕ} {J : ∀ g, Fin (n g) → C} {hJ : ∀ g, γ.IsRepresentativeSimples k g (J g)}
  [Nonempty (Reps.ofFamily hγ n J hJ).Label]

/-- **Marks are frames**, in which cobordisms without graph have the values of fillings. -/
def markFrames (hR : IsStandard hS (Reps.ofFamily hγ n J hJ)) :
    (stripKernel (T := T) hR).MarkFrames (Reps.ofFamily hγ n J hJ) where
  frame m := .ofMark S _ m
  state m := Frame.stateOfMark S _ _ m
  mat_eq {W M N} e₀ e₁ a b F := by
    have := T.isEilenbergMacLaneOne.1
    have hP : (ColouredCobordism.ofXCobordism S T.fundamentalGroupEquiv W e₀ e₁).graph.IsTied :=
      fun c => c.elim0
    refine (ColouredCobordism.fullMat_eq_mat hR hP _ _).trans (Eq.trans ?_
      (ColouredCobordism.entry_ofXCobordism S W e₀ e₁ a b hJ hS hR.categoryDim_ne_zero F))
    exact Matrix.ext fun j i => ColouredCobordism.mat_eq hR hP ⟨_, .refl _, isEmptyElim,
      isEmptyElim, ColouredCobordism.choiceOfXCobordism S _ W e₀ e₁ a b⟩ j i
  isRenamed_union {M N L} D a b := by
    have hl := Frame.isPart_ofMark_left S T.fundamentalGroupEquiv D a b
    have hr := Frame.isPart_ofMark_right S T.fundamentalGroupEquiv D a b
    have key (r : (Frame.ofMark S T.fundamentalGroupEquiv (a.union D b)).State
        (Reps.ofFamily hγ n J hJ)) {i} (h : a.unionColEquiv D b T.fundamentalGroupEquiv
          (Reps.ofFamily hγ n J hJ) (Frame.stateOfMark S _ _ _ r) = i) :
        Frame.IsPair (.ofXManifold D) ((Frame.stateOfMark S _ _ a).symm i.1)
          ((Frame.stateOfMark S _ _ b).symm i.2) r :=
      Frame.isPair_ofMark D (by simp [h])
    refine Matrix.ext fun r' r => ?_
    refine (chosenCylinder_fullMat_eq hR hl hr (Frame.isPart_union _ _ _)
      (Frame.isPart_union' _ _ _) (key r rfl) (Frame.isPair_union _ _ _ r')).trans
        (chosenCylinder_fullMat_eq hR hl hr hl hr (key r rfl) ?_).symm
    exact Frame.isPair_ofMark D ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
      (Equiv.apply_symm_apply _ _))

end FurtherTheory.GraphHQFT

end
