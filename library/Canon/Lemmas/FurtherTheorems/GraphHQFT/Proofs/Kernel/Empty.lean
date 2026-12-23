/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists

/-!
# The matrix of the empty graph

A frame of the empty surface has one state, and the matrix of a graph in the empty manifold has the
entry `1`.

## Main results

* `FurtherTheorems.GraphHQFT.Frame.nonempty_unique_state`: a frame of the empty surface has one state.
* `FurtherTheorems.GraphHQFT.CutBordism.matOf_of_isEmpty`: the matrix of a graph in the empty manifold.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FieldTheoryResults.RimSystem (systemSumWith)

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}

/-- The state sum of a region in the empty manifold. -/
theorem Region.sum_of_isEmpty (P : Region X x) {φ : FundamentalGroup.Concat X x ≃* G}
    [Nonempty R.Label] (hP : P.IsRegular) (h : IsEmpty P.around.W) (χ : P.around.W → R.Label)
    (s : P.around.W → ℕ) (Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) :
    P.sum φ R Ψ = Ψ χ s := by
  have hS : Nonempty (P.System φ) := (hP.exists_system φ).nonempty
  have h₀ : IsEmpty hS.some.Space := ⟨fun z => h.false (hS.some.place z)⟩
  have h₁ : IsEmpty (Fin hS.some.system.card) :=
    ⟨fun t => h₀.false (hS.some.system.cell t (stdSimplex.vertex 0))⟩
  refine (dif_pos hS).trans ?_
  rw [System.value, systemSumWith, Finset.eq_empty_of_isEmpty hS.some.system.edgeCentres,
    Finset.eq_empty_of_isEmpty hS.some.system.faceCentres,
    Finset.eq_empty_of_isEmpty hS.some.system.vertexPoints]
  simp [StateSum.assignSum, Subsingleton.elim _ χ, Subsingleton.elim _ s]

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- A frame of the empty surface has one state. -/
theorem Frame.nonempty_unique_state {S : BraidedGCrossed k G γ.GCentre}
    {φ : FundamentalGroup.Concat X x ≃* G} {M : LabelledSurface S φ} (h : IsEmpty M.M)
    (f : Frame M R) : Nonempty (Unique f.State) := by
  have h₀ : IsEmpty f.Tri := ⟨fun t => h.false (f.tri t (stdSimplex.vertex 0))⟩
  have h₁ : IsEmpty (Fin M.marks) := ⟨fun a => h.false (M.tile a (1 / 2, 0))⟩
  exact ⟨⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim⟩,
    fun r => Prod.ext (Colouring.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      (Subsingleton.elim _ _)⟩

variable {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {B : CutBordism M N} {f : Frame M R}
  {g : Frame N R}

/-- **The matrix of a graph in the empty manifold** has the entry `1`. -/
theorem CutBordism.matOf_of_isEmpty [Nonempty R.Label] (h : IsEmpty B.space.W) (D : B.Choice f g)
    (j : g.State) (i : f.State) : B.matOf D j i = 1 := by
  classical
  have h₀ : IsEmpty f.Tri := ⟨fun t => h.false (B.inTri f t (stdSimplex.vertex 0))⟩
  have h₁ : IsEmpty g.Tri := ⟨fun t => h.false (B.outTri g t (stdSimplex.vertex 0))⟩
  have h₂ : IsEmpty (Fin B.graph.coupons) := ⟨fun c => h.false (B.graph.coupon c 0)⟩
  have h₃ : IsEmpty B.graph.Strand := ⟨fun r => h₂.false r.1.1.1⟩
  let _ := Fintype.ofFinite f.Tri
  have hw : ∀ χ s, B.weight D.split (B.slits i.2 j.2) χ s = 1 := fun χ s =>
    (Fintype.sum_subsingleton _ fun r => (h₃.false r.1).elim).trans
      (by simp [ColouredCutGraph.slitWeight])
  let A := B.region (Sum.elim (B.inTri f) (B.outTri g)) D.path
  have hi : ∀ χ s, (A.frozen (.inr ∘ .inl) i.1 χ s : k) = 1 := fun _ _ =>
    if_pos ⟨isEmptyElim, isEmptyElim⟩
  have hj : ∀ χ s, (A.frozen (.inr ∘ .inr) j.1 χ s : k) = 1 := fun _ _ =>
    if_pos ⟨isEmptyElim, isEmptyElim⟩
  have hn : (i.1.norm : k) = 1 := by simp [Colouring.norm]
  refine (congrArg₂ (· * ·) hn ((congrArg (A.sum φ R) (funext₂ fun χ s => ?_)).trans
    (A.sum_of_isEmpty (B.isRegular_region f g D.path) h (fun _ => Classical.arbitrary _)
      (fun _ => 0) fun _ _ => 1))).trans (one_mul 1)
  exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hj χ s) (hi χ s)) (hw χ s)).trans (by simp)

end FurtherTheorems.GraphHQFT

end
