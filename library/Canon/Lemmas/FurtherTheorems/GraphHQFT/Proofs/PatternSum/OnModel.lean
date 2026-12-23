/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.HolonomyLoops
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change

/-!
# The state sum of a region on a model

The state sum of a regular region is that of any glued oriented system on a smooth model with the
triangles as free faces, for closing paths that are right at the vertices of the triangles.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Model.sum_eq`: the state sum on a model.
* `FurtherTheorems.GraphHQFT.Region.Model.sum_trans_loops`: the state sum with other closing paths.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open FieldTheoryResults.Orbifold (freeFaces)
open scoped Manifold

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [Nonempty R.Label]

/-- **The state sum of a region on a model**: by any glued oriented system with the triangles as
free faces, and closing paths that are right at their vertices. -/
theorem Model.sum_eq (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (D : P.Model)
    {T : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W)} (hT : T.IsGlued)
    (hTo : T.IsOriented D.cob.orientation.toOrientation)
    (hTf : ∀ f, f ∈ freeFaces T ↔ ∃ i, ∀ q, D.place (f q) = P.face i q) {g : C(D.cob.W, X)}
    {η θ : ∀ z, Path (g z) x}
    (hη : ∀ {a b : P.free D.place} (p : Path a b),
      (pathsDegree φ g η).deg (p.map continuous_subtype_val) =
        (pathsDegree φ P.map P.path).deg (p.map (P.freeMap D.place).continuous))
    (hθ : ∀ z i l, D.place z = P.face i (stdSimplex.vertex l) → (η z).Homotopic (θ z))
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    P.sum φ R Ψ = systemSumWith (pathsDegree φ g θ) T R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
      fun χ s => Ψ (extend D.place χ fun _ => Classical.arbitrary R.Label)
        (extend D.place s fun _ => 0) := by
  have hB : (𝓡∂ (2 + 1)).boundary D.cob.W = D.place ⁻¹' P.rim := Set.ext D.mem_boundary_iff
  have hloc : ∀ z, D.place z ∉ P.rim → Manifold.IsLocalCycleAt
      P.around.orientation.toOrientation (singularChainPush 3 D.place T.chain) (D.place z) :=
    fun z hz => by
      have hz' : z ∈ (𝓡∂ (2 + 1)).interior D.cob.W := by
        rwa [← ModelWithCorners.compl_boundary, mem_compl_iff, D.mem_boundary_iff]
      exact (D.isLocalCycleAt_iff z hz' _).1 (hTo.2.2 z hz')
  obtain ⟨T', hT', hloc', hf', hs⟩ : ∃ T' : TetraSystem D.cob.W (D.place ⁻¹' P.rim),
      T'.IsGlued ∧ (∀ z, D.place z ∉ P.rim → Manifold.IsLocalCycleAt
        P.around.orientation.toOrientation (singularChainPush 3 D.place T'.chain) (D.place z)) ∧
      (∀ f, f ∈ freeFaces T' ↔ ∃ i, ∀ q, D.place (f q) = P.face i q) ∧
      systemSumWith (pathsDegree φ g θ) T' R.gp R.gn R.labelsOfDegree
          (fun a b e => Finset.range (R.rank a b e)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1)) =
        systemSumWith (pathsDegree φ g θ) T R.gp R.gn R.labelsOfDegree
          (fun a b e => Finset.range (R.rank a b e)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1)) :=
    hB ▸ ⟨T, hT, hloc, hTf, rfl⟩
  let S : P.System φ :=
    { Space := D.cob.W
      place := D.place
      isEmbedding := D.isEmbedding_place
      range_place := D.range_place
      system := T'
      isGlued := hT'
      isLocalCycleAt := hloc'
      mem_freeFaces := hf'
      degree := pathsDegree φ g θ
      gauge := fun z => holonomy φ g (η z) (θ z) (Path.refl z)
      gauge_vertex := fun z i l h =>
        (holonomy_congr φ g (.refl _) (hθ z i l h).symm (.refl _)).trans (holonomy_refl φ g _)
      degree_free := fun {a b} p => (holonomy_eq_gauge φ g (η a) (θ a) (η b) (θ b) _).trans
        (congrArg (_ * · * _) (hη p)) }
  exact (sum_eq_value hP hγ hc S hΨ).trans (congrFun hs _)

/-- **The state sum with loops after the closing paths**, on a model. -/
theorem Model.sum_trans_loops (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (D : P.Model)
    {T : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W)} (hT : T.IsGlued)
    (hTo : T.IsOriented D.cob.orientation.toOrientation)
    (hTf : ∀ f, f ∈ freeFaces T ↔ ∃ i, ∀ q, D.place (f q) = P.face i q) {g : C(D.cob.W, X)}
    {η : ∀ z, Path (g z) x}
    (hη : ∀ {a b : P.free D.place} (p : Path a b),
      (pathsDegree φ g η).deg (p.map continuous_subtype_val) =
        (pathsDegree φ P.map P.path).deg (p.map (P.freeMap D.place).continuous))
    (ℓ : P.around.W → Path x x) {θ : ∀ z, Path (g z) x}
    (hθ : ∀ z i l, D.place z = P.face i (stdSimplex.vertex l) →
      ((η z).trans (ℓ (D.place z))).Homotopic (θ z))
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    (P.withMap P.graph P.map fun q => (P.path q).trans (ℓ q)).sum φ R Ψ =
      systemSumWith (pathsDegree φ g θ) T R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1))
        fun χ s => Ψ (extend D.place χ fun _ => Classical.arbitrary R.Label)
          (extend D.place s fun _ => 0) := by
  let D' : (P.withMap P.graph P.map fun q => (P.path q).trans (ℓ q)).Model :=
    ⟨D.cob, D.isEmpty_out, D.place, D.injective_place, D.range_place, D.image_boundary,
      D.isLocalCycleAt_iff⟩
  refine D'.sum_eq (hP.withMap hP.graph_inter_subset hP.vertex_notMem) hγ hc hT hTo hTf
    (η := fun z => (η z).trans (ℓ (D.place z))) (fun {a b} p => ?_) hθ hΨ
  exact (holonomy_trans_loops φ g (η a.1) (η b.1) (ℓ (D.place a.1)) (ℓ (D.place b.1)) _).trans
    ((congrArg (_ * · * _) (hη p)).trans (holonomy_trans_loops φ P.map (P.path _) (P.path _)
      (ℓ (D.place a.1)) (ℓ (D.place b.1)) _).symm)

end FurtherTheorems.GraphHQFT.Region

end
