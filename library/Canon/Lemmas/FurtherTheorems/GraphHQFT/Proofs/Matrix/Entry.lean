/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue

/-!
# The matrix of a coloured graph with cut arcs

Colourings of triangles on the two parts of the boundary of the manifold and slits for the colours
of the cut strands give a number: the state sum of the exterior of the graph with these colourings
frozen, times the factor of the first one in a gluing.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.entry`: the numbers.
-/

open Set CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.CouponRows FurtherProofs.HQFTComparison HQFT HQFT.StateSum TensorCat.Grading
open TensorCat.Grading.GCentre CenterInduction CategoryTheory.PivotalCategoryB

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  [Nonempty R.Label] (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ) (D : P.Splits R)
  (m : P.CutSlits R) {Y₀ Y₁ T₀ T₁ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y₁] [Fintype T₀]
  (f₀ : T₀ → C(stdSimplex ℝ (Fin 3), P.space.W)) (f₁ : T₁ → C(stdSimplex ℝ (Fin 3), P.space.W))
  (η : ∀ q, Path (P.map q) x) {t₀ : T₀ → C(stdSimplex ℝ (Fin 3), Y₀)} {d₀ : T₀ → Fin 3 → G}
  {t₁ : T₁ → C(stdSimplex ℝ (Fin 3), Y₁)} {d₁ : T₁ → Fin 3 → G}

/-- **An entry of the matrix** of a coloured graph with cut arcs, with triangles `f₀` and `f₁` on
the boundary of the manifold. -/
def entry (c₁ : Colouring t₁ d₁ R) (c₀ : Colouring t₀ d₀ R) : k :=
  c₀.norm * P.value D m (Sum.elim f₀ f₁) η fun χ s =>
    (P.region (Sum.elim f₀ f₁) η).frozen (.inr ∘ .inr) c₁ χ s *
      (P.region (Sum.elim f₀ f₁) η).frozen (.inr ∘ .inl) c₀ χ s

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
