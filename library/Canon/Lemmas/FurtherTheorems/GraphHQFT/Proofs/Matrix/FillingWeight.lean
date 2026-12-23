/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.PageWeight

/-!
# The factor of a coupon of a filling

## Main results

* `FurtherTheorems.GraphHQFT.couponFactor_eq_pageWeight`: the factor of a coupon in the weight of the
  rim of a filling is the weight of its labelled pages.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction CategoryTheory.Semisimple

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  {P : Filling (Crossing.structure' hγ.anchor cr) φ} (κ : Choices hγ R dec P)

/-- **The factor of a coupon of a filling is the weight of its labelled pages.** -/
theorem couponFactor_eq_pageWeight (χ : P.bare.W → R.Label) (s : P.bare.W → ℕ)
    (c : Fin P.graph.coupons) :
    couponFactor hγ R dec P κ χ s c =
      pageWeight hγ cr (fun a => splitMap (arcSplit hγ R dec P a) (κ a)) (P.colouring.hom c)
        (P.graph.size_pos c) (fun b => χ ∘ rimSheet P.graph c b)
        fun b => s ∘ rimSheet P.graph c b := by
  classical
  have hD := slit_mem_couponDegrees hγ R dec P κ χ c
  have hin : ∀ j, (P.colouring.inElem c j)⁻¹ ∈ couponDegrees hγ R dec P κ χ c := fun j =>
    Finset.mem_union_left _ (by simp)
  have hχ : ∀ b j m l l',
      (χ (cellSide P.graph c b j m l l')).1 ∈ couponDegrees hγ R dec P κ χ c := fun b i m l l' =>
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(b, i, m, l, l'), Finset.mem_univ _, rfl⟩)))))
  set D := couponDegrees hγ R dec P κ χ c
  refine congrArg₂ (· * ·) ?_ rfl
  refine Eq.trans ?_ (couponWeight_eq hγ cr _ (E := D) hD (fun s hs => ?_) (hχ _ _ _ _ _)
    (hχ _ _ _ _ _) (fun y hy j hj => ?_)
    (lowerIn hγ R dec P κ D hD ⟨c, 0, P.graph.size_pos c⟩)).symm
  · have hmap : ∀ (b : Bool) (e : R.Label → R.FinLabel D),
        sheetCells P.graph c b (fun p => e (χ p)) s =
          (pageCells (P.graph.size_pos c) (χ ∘ rimSheet P.graph c b)
            (s ∘ rimSheet P.graph c b)).map (Cell.map e) := fun b e => by
      rw [pageCells, List.map_ofFn]
      rfl
    rw [couponPairing, hmap, hmap]
    exact segPairing_congr R.isRepresentative _ rfl rfl HEq.rfl _ _ _ _
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
    exact hin j
  · obtain ⟨b, hy⟩ : ∃ b, y ∈ pageCells (P.graph.size_pos c) (χ ∘ rimSheet P.graph c b)
        (s ∘ rimSheet P.graph c b) := (List.mem_append.1 hy).elim (⟨true, ·⟩) (⟨false, ·⟩)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simp only [Cell.labels, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hχ _ _ _ _ _

end FurtherTheorems.GraphHQFT

end
