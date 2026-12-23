/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.DualSkeleton.Sum
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# The state sum with holonomies is the state sum on skeletons

The state sum invariant of a closed 3-manifold with a map to a target with fundamental group `G`,
defined through triangulations and the model of Barrett and Westbury, is the state sum of Turaev and
Virelizier on the skeleton dual to a triangulation, for the opposite orientation of the manifold.

## Main definitions

* `HQFT.IsSkeletonSum`: the state sum of Turaev and Virelizier on dual skeletons.

## Main results

* `HQFT.isGradedStateSum_iff_skeletonSum`: the two invariants agree.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB HQFT.DualSkeleton
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- The scalar `z` is the **state sum `|M, g|_C` of Turaev and Virelizier** of the closed oriented
3-manifold `(M, o)` with the map `g`, on the skeletons dual to triangulations.

The skeleton dual to a triangulation `T` has a ball round every vertex, a region `r` for every edge,
a rim for every triangle and a vertex in every tetrahedron `σ`.  The regions have arbitrary
orientations `ε`.  The loop that crosses `r` positively has the class `α r` or its inverse, and `c`
colours `r` with a simple object `S _ (c r)` of this degree.  The contraction vectors `B c` of the
rims are the inverses of the pairings of their two orientations.  The graph on the sphere round the
vertex in `σ`, at the vectors of its four rims that `m` selects, has the number
`(B c).linkGraphValue m σ (π σ)`; so the sum over `m` contracts the graphs along the rims.  The
spheres are oriented inwards, and `π σ` numbers the vertices of `σ` in a negative order.

See more: turaev-virelizier-3-dimensional-homotopy p.40
Convention: the value is the same for every skeleton; here the skeletons are those dual to triangulations, whose regions are discs. -/
def IsSkeletonSum (γ : Grading G C) (φ : FundamentalGroup.Concat X x ≃* G) {M : Type u}
    [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (g : C(M, X)) (z : k) : Prop :=
  ∀ z' : k, (∃ (T : TriangulationB M) (oT : T.Orientation 3) (g' : C(M, X))
    (α : T.complex.OrdEdge → G) (ε : T.complex.OrdEdge → Bool)
    (π : T.complex.OrdTetrahedron → Equiv.Perm (Fin 4)) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (B : ∀ c : ∀ r, Fin (n (if ε r then α r else (α r)⁻¹)),
      (colouredRegions (fun r => S _ (c r)) ε).ContractionVectors T.complex.1 k),
      γ.IsGFusion k ∧ categoryDim k (S 1) ≠ 0 ∧ (∀ a, γ.IsRepresentativeSimples k a (S a)) ∧
      T.complex.IsSingularManifold ∧ Manifold.IsFundamentalCycle o oT.singularChain ∧
      g.Homotopic g' ∧ HasEdgeHolonomy T g' φ α ∧ (∀ σ, σ.toFun ∘ π σ ∉ oT.positiveOrderings) ∧
      z' = (categoryDim k (S 1))⁻¹ ^ T.numVertices *
        ∑ᶠ c, (∏ᶠ r, scalarDim k (S _ (c r))) * ∑ᶠ m, ∏ᶠ σ, (B c).linkGraphValue m σ (π σ)) ↔
    z' = z

variable {k} [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- **The state sum with holonomies is the state sum on skeletons** for the opposite orientation of
the manifold.  The opposite orientation arises since `HQFT.IsGradedStateSum` orients the faces of a
tetrahedron as its boundary. -/
theorem isGradedStateSum_iff_skeletonSum (γ : Grading G C) (φ : FundamentalGroup.Concat X x ≃* G)
    {M : Type u} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (g : C(M, X)) (z : k) :
    IsGradedStateSum k γ φ o g z ↔ IsSkeletonSum k γ φ (-o) g z := by
  classical
  refine forall_congr' fun z' => iff_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨T, oT, g', α, n, S, hS, hγ, hdim, hK, hc, hg, hα, rfl⟩
    let π (σ : T.complex.OrdTetrahedron) : Equiv.Perm (Fin 4) :=
      if σ.toFun ∈ oT.negSigns.positiveOrderings then Equiv.swap 0 1 else 1
    have hπ : ∀ σ, σ.toFun ∘ π σ ∉ oT.negSigns.positiveOrderings := fun σ h => by
      have h' := ((oT.negSigns.isOrientation_positiveOrderings hK).2.1 σ.toFun σ.toFun_injective
        (by simpa using σ.image_toFun_comp_mem 1) (π σ)).1 h
      by_cases hσ : σ.toFun ∈ oT.negSigns.positiveOrderings <;> simp [π, hσ] at h'
    refine ⟨T, oT.negSigns, g', α, fun _ => false, π, n, S,
      fun c => (ColouredRegions.nonempty_contractionVectors _ hγ _).some, hγ, hdim, hS, hK, ?_, hg,
      hα, hπ, gradedStateSum_eq_skeletonSum hγ hS T oT hK α _ hπ _⟩
    rw [TriangulationB.Orientation.singularChain_negSigns]
    exact hc.neg_orientation
  · rintro ⟨T, oT, g', α, ε, π, n, S, B, hγ, hdim, hS, hK, hc, hg, hα, hπ, rfl⟩
    refine ⟨T, oT.negSigns, g', α, n, S, hS, hγ, hdim, hK, ?_, hg, hα,
      (gradedStateSum_eq_skeletonSum hγ hS T oT.negSigns hK α ε ?_ B).symm⟩
    · rw [TriangulationB.Orientation.singularChain_negSigns, ← Manifold.Orientation.neg_neg o]
      exact hc.neg_orientation
    · rwa [TriangulationB.Orientation.negSigns_negSigns]

end HQFT

end
