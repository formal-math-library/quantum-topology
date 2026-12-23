/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Choice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedValue

/-!
# The matrix of a filling without surface

A filling without surface is a graph without cut arcs between any two empty surfaces.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism.ofFilling`: this graph between empty surfaces.

## Main results

* `FurtherTheorems.GraphHQFT.exists_matOf_ofFilling`: its matrix is the surgery formula.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre HQFTExterior
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section Bordism

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  (hM : IsEmpty M.M) (hN : IsEmpty N.M)

include hM hN in
theorem isEmpty_marks : IsEmpty (Marks M N) :=
  ⟨fun i => i.elim (fun a => hM.false (M.tile a 0)) fun a => hN.false (N.tile a 0)⟩

/-- A filling without surface as a graph without cut arcs between empty surfaces. -/
def CutBordism.ofFilling (P : Filling S φ) (hP : IsEmpty P.surface.M) : CutBordism M N :=
  have := isEmpty_marks hM hN
  have : IsEmpty (M.M ⊕ N.M) := isEmpty_sum.2 ⟨hM, hN⟩
  { toColouredCutGraph := .ofFilling P
    place := ⟨isEmptyElim, continuous_of_const fun m => isEmptyElim m⟩
    injective_place m := isEmptyElim m
    range_place := (range_eq_empty _).trans (ColouredCutGraph.boundary_eq_empty P hP).symm
    mark := ⟨fun i => i.1.2.elim, isEmptyElim, fun i => i.1.2.elim, isEmptyElim⟩
    mark_end i := i.1.2.elim
    tile_eq i := i.1.2.elim
    map_inl m := hM.elim m.1
    map_inr m := hN.elim m.1
    colourIso _ h := h.elim
    track_eq _ h := h.elim }

end Bordism

section Colouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} {Y I : Type} [TopologicalSpace Y]
  [IsEmpty I] {tri : I → C(stdSimplex ℝ (Fin 3), Y)} {d : I → Fin 3 → G} (c : Colouring tri d R)

theorem Colouring.norm_of_isEmpty [Fintype I] [Nonempty R.Label] : c.norm = 1 := by
  simp [norm]

theorem Region.frozen_of_isEmpty (P : Region X x) (ι : I → P.Index) (χ : P.around.W → R.Label)
    (s : P.around.W → ℕ) : P.frozen ι c χ s = 1 :=
  if_pos ⟨isEmptyElim, isEmptyElim⟩

end Colouring

attribute [local instance] leftDualPairing summandPairing

variable [PathConnectedSpace X] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  [HasFiniteBiproducts C] [IsAlgClosed k]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ} [Nonempty R.Label]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface
    (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A) φ}
  (hM : IsEmpty M.M) (hN : IsEmpty N.M)
  {P : Filling (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A) φ}

/-- **The matrix of a filling without surface is the surgery formula.** -/
theorem exists_matOf_ofFilling (hc : categoryDim k (R.S 1) ≠ 0) (hP : IsEmpty P.surface.M)
    (f : Frame M R) (g : Frame N R) (Q : SurgeryPresentation P) (n : G → ℕ)
    (J : ∀ a, Fin (n a) → γ.GCentre)
    (hJ : ∀ a, (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSimples k a (J a)) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    ∃ D : (CutBordism.ofFilling hM hN P hP).Choice f g, ∀ j i,
      (CutBordism.ofFilling hM hN P hP).matOf D j i =
        Q.value (categoryDim k (R.S 1)) n J fun a => (hJ a).mem := by
  classical
  let B := CutBordism.ofFilling hM hN P hP
  choose η h₀ h₁ h₂ using B.exists_path f g
  let dec (a : G) (A : γ.GCentre) (h) := (nonempty_colourSplit R hγ hc a A h).some
  let D : B.Choice f g := ⟨ColouredCutGraph.fillingSplits dec P, η, fun m h => h₀ _ m rfl,
    fun m h => h₁ _ m rfl, fun v => h₂ _ v rfl⟩
  have : IsEmpty f.Tri := ⟨fun t => hM.false (f.tri t stdSimplex.barycenter)⟩
  have : IsEmpty g.Tri := ⟨fun t => hN.false (g.tri t stdSimplex.barycenter)⟩
  refine ⟨D, fun j i => ?_⟩
  let _ := Fintype.ofFinite f.Tri
  refine Eq.trans ?_ (ColouredCutGraph.value_ofFilling dec hc hP
    (Sum.elim (B.inTri f) (B.outTri g)) D.path_corner (B.slits i.2 j.2) Q n J hJ)
  refine (congrArg₂ (· * ·) i.1.norm_of_isEmpty (congrArg (B.value _ _ _ _)
    (funext₂ fun χ s => ?_))).trans (one_mul _)
  exact (congrArg₂ (· * ·) (Region.frozen_of_isEmpty _ _ _ _ _)
    (Region.frozen_of_isEmpty _ _ _ _ _)).trans (one_mul 1)

end FurtherTheorems.GraphHQFT

end
