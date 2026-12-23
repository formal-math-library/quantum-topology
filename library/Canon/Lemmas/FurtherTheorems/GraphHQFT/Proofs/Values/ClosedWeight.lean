/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.FillingWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Rename
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedGraph

/-!
# The weight of a filling

The weight of a filling, as a coloured graph without cut arcs, is its weight on the boundary of the
exterior.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.weight_ofFilling`.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre HQFTExterior
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  (P : Filling (Crossing.structure' hγ.anchor cr) φ)

/-- The splittings of the colours of a filling. -/
def fillingSplits : (ofFilling P).Splits R := fun r =>
  dec _ _ ((ofFilling P).colouring.colour_mem r.1)

/-- Choices of summands at the strands and at the arcs. -/
def choicesEquiv : Choices hγ R dec P ≃ ∀ r, (fillingSplits dec P r).ι where
  toFun κ r := κ (CutGraph.uncutArc P.graph r.1)
  invFun κ a := κ ⟨CutGraph.uncutStrand P.graph a, CutGraph.notMem_cut_ofUncut P.graph a⟩
  left_inv _ := rfl
  right_inv κ := funext fun r => by
    obtain ⟨⟨⟨a, e⟩, h⟩, h'⟩ := r
    cases e
    exacts [rfl, (h rfl).elim]

omit [IsAdditiveSpherical k C] in
theorem slitSide_ofFilling (a : P.graph.Arc) (u : Bool) :
    (ofFilling P).graph.slitSide a false u = slitSide P.graph a u := by
  cases u <;> exact CutGraph.sheet_ofUncut P.graph a.1 false _

variable {dec P} in
theorem slits_ofFilling (m : (ofFilling P).CutSlits R) (κ : Choices hγ R dec P) (a : P.graph.Arc) :
    (ofFilling P).slits (fillingSplits dec P) m (choicesEquiv dec P κ)
      (CutGraph.uncutStrand P.graph a) = splitMap (arcSplit hγ R dec P a) (κ a) :=
  dif_neg (CutGraph.notMem_cut_ofUncut P.graph a)

theorem weight_ofFilling (m : (ofFilling P).CutSlits R) (χ : P.bare.W → R.Label)
    (s : P.bare.W → ℕ) :
    (ofFilling P).weight (fillingSplits dec P) m χ s = rimWeight hγ R dec P χ s := by
  classical
  refine (Fintype.sum_equiv (choicesEquiv dec P) _ _ fun κ => ?_).symm
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun c _ => ?_)
  · refine Fintype.prod_equiv (CutGraph.uncutStrand P.graph) _ _ fun a => ?_
    unfold strandWeight arcFactor
    rw [slits_ofFilling]
    rw [← slitSide_ofFilling, ← slitSide_ofFilling]
    rfl
  · rw [couponFactor_eq_pageWeight]
    refine (congrArg₂ (pageWeight hγ cr _ (P.colouring.hom c) (P.graph.size_pos c))
      (funext₂ fun b z => congrArg χ (CutGraph.sheet_ofUncut P.graph c b z).symm)
      (funext₂ fun b z => congrArg s (CutGraph.sheet_ofUncut P.graph c b z).symm)).trans ?_
    exact (pageWeight_rename hγ cr (CutGraph.uncutStrand P.graph) rfl
      (fun a => heq_of_eq (slits_ofFilling m κ a)) (inputs_uncut P c) (outputs_uncut P c)
      (hom_ofFilling_heq P c) _ _ _).symm

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
