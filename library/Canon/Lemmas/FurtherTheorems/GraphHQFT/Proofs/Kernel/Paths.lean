/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Value

/-!
# The paths for the matrix of a graph between surfaces

The matrix of a graph between surfaces with frames does not depend on the paths to the base point.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.value_eq_of_homotopic`: the state sum of a coloured graph
  with cut arcs sees the paths at the vertices of the triangles only.
* `FurtherTheorems.GraphHQFT.CutBordism.matOf_eq_of_split`: choices with the same splittings of colours
  give the same matrix.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}

/-- The state sum of a region sees the paths to the base point at the vertices of the triangles. -/
theorem Region.sum_withPath {P : Region X x} {φ : FundamentalGroup.Concat X x ≃* G}
    [Nonempty R.Label] (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {η : ∀ q, Path (P.map q) x}
    (hη : ∀ q i l, q.1 = P.face i (stdSimplex.vertex l) → (P.path q).Homotopic (η q))
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    (P.withMap P.graph P.map η).sum φ R Ψ = P.sum φ R Ψ := by
  refine (sum_withMap (S := P.graph) (g := P.map) (η := η) hP hγ hc hP.graph_inter_subset subset_rfl
    (.refl _) (fun q i l h => ?_) hP.vertex_notMem hΨ).symm
  exact (hη _ i l h).symm.trans (Path.Homotopic.refl_trans _).symm

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C] {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G} [Nonempty R.Label]

/-- **The state sum of a coloured graph with cut arcs sees the paths at the vertices only.** -/
theorem ColouredCutGraph.value_eq_of_homotopic
    {P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} {D : P.Splits R} {m : P.CutSlits R}
    {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {η η' : ∀ q, Path (P.map q) x}
    (hP : (P.region f η).IsRegular) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hcorner : ∀ v, (η ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic (η' _))
    (hf : ∀ q t l, q.1 = f t (stdSimplex.vertex l) → (η q).Homotopic (η' q))
    {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly f Φ) :
    P.value D m f η' Φ = P.value D m f η Φ := by
  refine Region.sum_withPath hP hγ hc (η := η') ?_ fun χ χ' s s' hχ hs => congrArg₂ (· * ·)
    (hΦ (fun t => hχ (.inr t)) fun t => hs (.inr t)) (P.isWeight_weight m _ η hχ hs)
  rintro ⟨q, hq⟩ (c | t) l h
  · obtain rfl := h.trans (P.graph.cellFace_vertex c l)
    exact hcorner _
  · exact hf _ t l h

namespace CutBordism

variable {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {B : CutBordism M N}
  {f : Frame M R} {g : Frame N R}

/-- **The matrix of a graph between surfaces does not depend on the paths.** -/
theorem matOf_eq_of_split (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {D D' : B.Choice f g}
    (h : D.split = D'.split) : B.matOf D = B.matOf D' := by
  ext j i
  let _ := Fintype.ofFinite f.Tri
  refine congrArg (i.1.norm * ·) ?_
  rw [h]
  refine ColouredCutGraph.value_eq_of_homotopic (B.isRegular_region f g D'.path) hc
    (fun v => (D'.path_corner v).trans (D.path_corner v).symm) ?_ fun χ χ' s s' hχ hs => ?_
  · rintro ⟨q, hq⟩ (t | t) l h
    · obtain rfl : q = B.place (.inl (f.off t (stdSimplex.vertex l)).1) := h
      exact (D'.path_inl _ hq).trans (D.path_inl _ hq).symm
    · obtain rfl : q = B.place (.inr (g.off t (stdSimplex.vertex l)).1) := h
      exact (D'.path_inr _ hq).trans (D.path_inr _ hq).symm
  · exact congrArg₂ (· * ·)
      (Region.frozen_eq _ _ _ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (Region.frozen_eq _ _ _ (fun t => hχ (.inl t)) fun t => hs (.inl t))

end CutBordism

end FurtherTheorems.GraphHQFT

end
