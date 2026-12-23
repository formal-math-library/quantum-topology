/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Whole

/-!
# Changes of the triangles and of the map of a region

The state sum of a region does not change if the map off the graph is moved by a homotopy, if the
graph becomes larger, or if paths to the base point change away from the vertices of the triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.withTriangles`: the region with other triangles.
* `FurtherTheorems.GraphHQFT.Region.withMap`: the region with another graph, map and paths.

## Main results

* `FurtherTheorems.GraphHQFT.Region.sum_withMap`: the state sum does not change.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)

/-- The region with other triangles. -/
def withTriangles {ι : Type} (f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)) : Region X x :=
  { P with
    Index := ι
    face := f }

/-- The region with another graph, map and paths. -/
def withMap (S : Set P.around.W) (g : C(↥Sᶜ, X)) (η : ∀ q, Path (g q) x) : Region X x :=
  { P with
    graph := S
    map := g
    path := η }

variable {P} {S : Set P.around.W} {g : C(↥Sᶜ, X)} {η : ∀ q, Path (g q) x}

/-- The region with another map is regular if the graph is. -/
theorem IsRegular.withMap (hP : P.IsRegular) (h : S ∩ P.carrier ⊆ P.rim)
    (hv : ∀ i l, P.face i (stdSimplex.vertex l) ∉ S) : (P.withMap S g η).IsRegular where
  nonempty_model := hP.nonempty_model.map fun D =>
    ⟨D.cob, D.isEmpty_out, D.place, D.injective_place, D.range_place, D.image_boundary,
      D.isLocalCycleAt_iff⟩
  isClosedPattern := hP.isClosedPattern
  inner_subset := hP.inner_subset
  isOpen_inner := hP.isOpen_inner
  graph_inter_subset := h
  vertex_notMem := hv

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]

/-- **The state sum does not change along a homotopy of the map** off a larger graph. -/
theorem sum_withMap (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (h : S ∩ P.carrier ⊆ P.rim)
    (hS : P.graph ⊆ S)
    (H : ((P.withMap S g η).map.comp offInclusion).Homotopy (P.map.comp (offMap
      (Q := P.withMap S g η) (f := id) continuousOn_id fun _ _ hq hq' => hq (hS hq'))))
    (hv : ∀ (q : (P.withMap S g η).Off) i l, q.1 = P.face i (stdSimplex.vertex l) →
      ((P.withMap S g η).path (offInclusion q)).Homotopic ((H.evalAt q).trans (P.path _)))
    (hv' : ∀ i l, P.face i (stdSimplex.vertex l) ∉ S)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    P.sum φ R Ψ = (P.withMap S g η).sum φ R Ψ := by
  let f : (P.withMap S g η).Part P φ := .ofHomotopy id continuousOn_id (injOn_id _) (mapsTo_id _)
    (fun q _ c hc => hc) (fun _ _ hq hq' => hq (hS hq')) H hv
  have hf : f.IsWhole := ⟨fun q hq => ⟨q, hq, rfl⟩, fun i => ⟨i, fun _ => rfl⟩,
    fun i => ⟨i, fun _ => rfl⟩⟩
  exact hf.sum_eq (hP.withMap h hv') hP hγ hc hΨ

end FurtherTheorems.GraphHQFT.Region

end
