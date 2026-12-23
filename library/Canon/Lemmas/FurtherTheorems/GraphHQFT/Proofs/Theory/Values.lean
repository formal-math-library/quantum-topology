/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SurgeryFormula
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Kernel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.LoneValue

/-!
# The values of the graph HQFT of a state sum

The graph HQFT of a graded category over its centre has, on coloured graphs in closed manifolds, the
values of the state sums of plexuses and of the surgery formula.

## Main results

* `FurtherTheory.GraphHQFT.isStandard_ofFamily`: the standard assumptions hold for the centre.
* `FurtherTheory.GraphHQFT.isStateSum_value`: the value is the state sum.
* `FurtherTheory.GraphHQFT.value_eq_surgery`: it is given by the surgery formula.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open CategoryTheory.PivotalCategoryB (categoryDim)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Closed

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C}

/-- An empty surface is an end of a coloured graph in one way only. -/
theorem ColouredSurface.EndIso.subsingleton {φ : FundamentalGroup.Concat X x ≃* G}
    {M : ColouredSurface S φ} [IsEmpty M.M] {P : ColouredXGraph S φ} {o : Bool} :
    Subsingleton (M.EndIso P o) := by
  refine ⟨fun f g => ?_⟩
  have h : f.toDiffeomorph = g.toDiffeomorph := Diffeomorph.ext isEmptyElim
  have h' : f.tip = g.tip := funext fun a => isEmptyElim a.1
  cases f
  cases g
  subst h h'
  congr
  funext p
  exact isEmptyElim p.1.1

/-- A graph in a closed manifold without its coupons without arcs, as a cobordism. -/
theorem ColouredXGraph.tied_toCobordism {T : PointedEilenbergMacLaneOne G X x}
    (P : ColouredXGraph S T.fundamentalGroupEquiv) (h : (𝓡∂ (2 + 1)).boundary P.space.W = ∅)
    (h' : (𝓡∂ (2 + 1)).boundary P.tied.space.W = ∅) :
    (P.toCobordism h).tied = P.tied.toCobordism h' :=
  congrArg₂ (ColouredCobordism.mk P.tied) (ColouredSurface.EndIso.subsingleton.elim _ _)
    (ColouredSurface.EndIso.subsingleton.elim _ _)

end Closed

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {T : PointedEilenbergMacLaneOne G X x} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}

section Sum

variable [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {hS : IsGCentreConstruction γ S}

/-- The matrix of a graph in a closed manifold by any choice. -/
theorem ColouredXGraph.mat_toCobordism {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R)
    {P : ColouredXGraph S T.fundamentalGroupEquiv} (hP : P.graph.IsTied)
    {h : (𝓡∂ (2 + 1)).boundary P.space.W = ∅} {a b} (d : (P.toCobordism h).Choice a b) (j i) :
    (P.toCobordism h).mat hS R a b j i = d.entry hS R j i :=
  ColouredCobordism.mat_eq hR hP
    ⟨_, .refl _, fun m => isEmptyElim m.1, fun m => isEmptyElim m.1, d⟩ j i

/-- The value of the graph HQFT is an entry of the matrix. -/
theorem exists_value_eq_fullMat {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R)
    (P : ColouredXGraph S T.fundamentalGroupEquiv) (h : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) :
    ∃ a j i, (stripKernel hR).theory.value P h = (P.toCobordism h).fullMat hS R a a j i := by
  obtain ⟨a⟩ := nonempty_frame (ColouredSurface.empty S T.fundamentalGroupEquiv)
  obtain ⟨i⟩ := (Frame.nonempty_unique (R := R) a).some
  exact ⟨a, i.default, i.default, (stripKernel hR).value_theory P h a a i.default i.default⟩

/-- **The value of the graph HQFT on a coloured graph is its state sum.** -/
theorem isStateSum_value {hγ : γ.IsGFusion k} {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    {hI : ∀ a, γ.IsRepresentativeSimples k a (I a)} [Nonempty (Reps.ofFamily hγ n I hI).Label]
    (hR : IsStandard hS (Reps.ofFamily hγ n I hI)) (P : ColouredXGraph S T.fundamentalGroupEquiv)
    (Q : PlexusPresentation P.toXGraph) :
    P.IsStateSum Q hS I ((stripKernel hR).theory.value P Q.boundary_eq) := by
  have hdim : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0 := by
    rw [FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace (hI 1)]
    exact ((Reps.ofFamily hγ n I hI).categoryDim_eq_sum 1).symm.trans_ne hR.categoryDim_ne_zero
  have H : P.IsStateSum Q hS I _ := ⟨hγ, hR.isPivotalFunctor, hI, hdim, rfl⟩
  obtain ⟨Q', z, hz, h⟩ := H.exists_tied
  obtain ⟨a, j, i, e⟩ := exists_value_eq_fullMat hR P Q.boundary_eq
  have hP : P.tied.graph.IsTied := (P.toCobordism Q.boundary_eq).isTied_tied
  obtain ⟨d, hd⟩ := h.exists_entry_eq hP Q'.boundary_eq hR a a
  rw [e, ColouredCobordism.fullMat, P.tied_toCobordism Q.boundary_eq Q'.boundary_eq,
    Matrix.smul_apply, ColouredXGraph.mat_toCobordism hR hP d, hd, smul_eq_mul]
  exact hz ▸ H

end Sum

attribute [local instance] Grading.GCentre.rightRigid Grading.GCentre.pivotal

variable [IsIdempotentComplete C] {hγ : γ.IsGFusion k}

/-- The standard assumptions hold for the centre. -/
theorem isStandard_ofFamily {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a)) (hc : categoryDim k (I 1) ≠ 0)
    (hZ : IsAnomalyFree (Grading.Crossing.structure' hγ.anchor fun g A =>
      Grading.Crossing.ofAnchor (hγ.anchor g) A))
    (hS : IsGCentreConstruction γ (Grading.Crossing.structure' hγ.anchor fun g A =>
      Grading.Crossing.ofAnchor (hγ.anchor g) A)) :
    IsStandard hS (Reps.ofFamily hγ n I hI) where
  isGFusion := hγ
  categoryDim_ne_zero := hc
  isPivotalFunctor := Grading.GCentre.isPivotalFunctor_forget γ
  isPivotal_action := hZ.isModularGraded.isGRibbon.isPivotalFunctor
  B_eq _ _ _ _ := rfl
  B'_eq a b c i := ofFamily_B'_eq hγ hI a b c i

/-- **The value of the graph HQFT on an upright coloured graph is given by the surgery formula.** -/
theorem value_eq_surgery [HasFiniteBiproducts C] [IsAlgClosed k] {R : Reps k γ}
    [Nonempty R.Label]
    {hS : IsGCentreConstruction γ (Grading.Crossing.structure' hγ.anchor fun g A =>
      Grading.Crossing.ofAnchor (hγ.anchor g) A)} (hR : IsStandard hS R)
    (hZ : IsAnomalyFree (Grading.Crossing.structure' hγ.anchor fun g A =>
      Grading.Crossing.ofAnchor (hγ.anchor g) A)) (hD : hZ.canonicalRank = categoryDim k (R.S 1))
    (P : ColouredXGraph (Grading.Crossing.structure' hγ.anchor fun g A =>
      Grading.Crossing.ofAnchor (hγ.anchor g) A) T.fundamentalGroupEquiv)
    (h : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) (hP : P.graph.IsUpright)
    (Q : SurgeryPresentation P.toXGraph) (E : Q.Drawing T.fundamentalGroupEquiv) {m : G → ℕ}
    {J : ∀ a, Fin (m a) → γ.GCentre} (hJ) :
    (stripKernel hR).theory.value P h = Q.value E hZ (J := J) hJ := by
  have hT : P.graph.IsTied := fun c => ⟨false, List.ne_nil_of_length_pos (hP.2 c).2⟩
  obtain ⟨a, j, i, e⟩ := exists_value_eq_fullMat hR P h
  obtain ⟨d, hd⟩ :=
    ColouredXGraph.exists_entry_eq_value Q E ⟨isEmpty_endSurface h false, hP⟩ h hR hZ hD hJ a a
  rw [e, ColouredCobordism.fullMat_eq_mat hR hT, ColouredXGraph.mat_toCobordism hR hT d, hd]

end FurtherTheory.GraphHQFT

end
