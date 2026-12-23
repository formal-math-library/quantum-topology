/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Empty
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Choices
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Marks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Same

/-!
# The matrix of the empty cobordism

A frame of an empty surface has one state, and the matrix of a coloured cobordism on an empty
manifold has the entry `1`.

## Main results

* `FurtherTheory.GraphHQFT.Frame.nonempty_unique`: a frame of an empty surface has one state.
* `FurtherTheory.GraphHQFT.ColouredCobordism.mat_of_isEmpty`: the matrix of an empty cobordism.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} {S : BraidedGCrossed k G γ.GCentre}

/-- A frame of an empty surface has no triangles. -/
theorem Frame.isEmpty_tri {φ : FundamentalGroup.Concat X x ≃* G} {M : ColouredSurface S φ}
    (a : Frame M) (h : IsEmpty M.M) : IsEmpty a.Tri :=
  ⟨fun t => h.false (a.tri t (stdSimplex.vertex 0))⟩

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [RightRigidCategory γ.GCentre] {R : Reps k γ}

/-- **A frame of an empty surface has one state.** -/
theorem Frame.nonempty_unique {φ : FundamentalGroup.Concat X x ≃* G} {M : ColouredSurface S φ}
    [h : IsEmpty M.M] (a : Frame M) : Nonempty (Unique (a.State R)) := by
  have := a.isEmpty_tri h
  have : Subsingleton (FurtherTheorems.GraphHQFT.Colouring a.tri a.degree R) :=
    ⟨fun _ _ => FurtherTheorems.GraphHQFT.Colouring.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩
  exact ⟨⟨⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim⟩,
    fun r => Sigma.ext (Subsingleton.elim _ _) (Function.hfunext rfl fun m => isEmptyElim m)⟩⟩

namespace ColouredCobordism

variable [PivotalCategoryB γ.GCentre] {T : PointedEilenbergMacLaneOne G X x}
  {M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism M N} {a : Frame M}
  {b : Frame N} (hS : IsGCentreConstruction γ S) [Nonempty R.Label]

/-- An entry of an empty cobordism. -/
theorem Choice.entry_of_isEmpty (d : P.Choice a b) (h : IsEmpty P.space.W) (j : b.State R)
    (i : a.State R) : d.entry hS R j i = 1 := by
  have h₀ : IsEmpty M.M := ⟨fun m => h.false (P.source.toFun m)⟩
  have h₁ : IsEmpty N.M := ⟨fun n => h.false (P.target.toFun n)⟩
  have := a.isEmpty_tri h₀
  have := b.isEmpty_tri h₁
  have : IsEmpty P.graph.Stratum := ⟨fun e => h.false (P.graph.copy e)⟩
  have hr : d.region.IsRegular :=
    d.isRegular_region (fun c => isEmptyElim (.inr c : P.graph.Stratum)) isEmptyElim isEmptyElim
  let _ := Fintype.ofFinite a.Tri
  have hn : (i.1.norm : k) = 1 := by simp [FurtherTheorems.GraphHQFT.Colouring.norm]
  refine (congrArg₂ (· * ·) hn (d.region.sum_of_isEmpty hr h (fun _ => Classical.arbitrary _)
    (fun _ => 0) _)).trans ((one_mul _).trans ?_)
  exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) (if_pos ⟨isEmptyElim, isEmptyElim⟩)
    (if_pos ⟨isEmptyElim, isEmptyElim⟩)) ((d.dress hS).weight_eq_one ..)).trans (by simp)

/-- **The matrix of an empty cobordism** has the entry `1`. -/
theorem mat_of_isEmpty (P : ColouredCobordism M N) (h : IsEmpty P.space.W) (j : b.State R)
    (i : a.State R) : P.mat hS R a b j i = 1 := by
  have h₀ : IsEmpty M.M := ⟨fun m => h.false (P.source.toFun m)⟩
  have h₁ : IsEmpty N.M := ⟨fun n => h.false (P.target.toFun n)⟩
  have hF : Nonempty (P.Fitted a b) :=
    ⟨⟨P, .refl P, isEmptyElim, isEmptyElim, (P.nonempty_choice a b).some⟩⟩
  obtain ⟨f, -⟩ := hF.some.same
  exact (dif_pos hF).trans (hF.some.choice.entry_of_isEmpty hS
    ⟨fun w => h.false (f.toDiffeomorph.symm w)⟩ j i)

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
