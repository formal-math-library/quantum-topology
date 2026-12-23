/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Region

/-!
# Labels carried along to other halves of the arcs

The points of the sheets of a cut graph move to those of the sheets over other halves of the arcs.
Labels and states are carried along.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Halves.move`: the motion of the points of the sheets.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.sum_move`: the state sum over the other halves.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open FieldTheoryResults.DeltaSurface
open FieldTheoryResults.CutExterior (couponPage)
open scoped unitInterval Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph.Halves

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} (H : Γ.Halves)

theorem inter_exterior_subset : Γ.body ∩ Γ.exterior ⊆ (⋃ r, Γ.thick r '' HQFTExterior.arcOuter) ∪
    ((⋃ c, Γ.coupon c '' FieldTheoryResults.SurgeryHQFT.box) ∪ (𝓡∂ (2 + 1)).boundary W.W) :=
  body_inter_exterior_subset.trans (union_subset_union_right _ subset_union_left)

open scoped Classical in
/-- **The points of the sheets moved to other halves of the arcs**; other points stay. -/
def move (w : W.W) : W.W :=
  if h : w ∈ Γ.body ∩ Γ.exterior then
    H.motion (fun r _ => thick_mem_exterior r) inter_exterior_subset (1, ⟨w, h⟩)
  else w

theorem move_sheet (c : Fin Γ.coupons) (b : Bool) (z : couponPage (Γ.size c)) :
    H.move (Γ.sheet c b z) = H.sheet c b z := by
  have h : Γ.sheet c b z ∈ Γ.body ∩ Γ.exterior := by
    rw [← iUnion_range_sheet]
    exact mem_iUnion₂.2 ⟨c, b, mem_range_self z⟩
  exact (dif_pos h).trans (H.motion_sheet (fun r _ => thick_mem_exterior r) inter_exterior_subset
    c b z (y := ⟨_, h⟩) rfl)

theorem move_of_mem_boundary {w : W.W} (hw : w ∈ (𝓡∂ (2 + 1)).boundary W.W) : H.move w = w := by
  unfold move
  split_ifs with h
  · exact congrArg Subtype.val (H.motion_eq_self (fun r _ => thick_mem_exterior r)
      inter_exterior_subset 1 (y := ⟨w, h⟩) (.inr hw))
  · rfl

end CutGraph.Halves

namespace ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C} {hγ : γ.IsGFusion k}
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G}
  (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ) (H : P.graph.Halves)
  {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)}
  (hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) {η η' : ∀ q, Path (P.map q) x}
  (hη : ∀ v, (η ⟨_, P.graph.corner_mem v⟩).Homotopic
    (((H.way v).map P.map.continuous).trans (η' ⟨_, H.corner_mem v⟩)))
  {R : Reps k γ} [Nonempty R.Label] {Ψ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}

include hf hη in
/-- **The state sum of the exterior over other halves of the arcs**, with labels and states carried
along. -/
theorem sum_move (hP : (P.region f η).IsRegular)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hη' : ∀ t l, (η ⟨_, hP.vertex_notMem (.inr t) l⟩).Homotopic
      (η' ⟨_, hP.vertex_notMem (.inr t) l⟩)) (hw : (P.region f η).IsWeight R Ψ) :
    ((P.region f η).withFaces (Sum.elim H.cellFace f) η').sum φ R
      (fun χ s => Ψ (χ ∘ H.move) (s ∘ H.move)) = (P.region f η).sum φ R Ψ := by
  have hface : ∀ (i : P.graph.Cell ⊕ T) q, H.move ((P.region f η).face i q) =
      ((P.region f η).withFaces (Sum.elim H.cellFace f) η').face i q := by
    rintro (x | t) q
    exacts [H.move_sheet x.1 x.2.1 _, H.move_of_mem_boundary (hf t q)]
  refine P.sum_halves H hf hη hP hc hη' hw (fun χ χ' s s' hχ hs => hw
    (fun i m => (congrArg χ (hface i _)).trans ((hχ i m).trans (congrArg χ' (hface i _)).symm))
    fun i => (congrArg s (hface i _)).trans ((hs i).trans (congrArg s' (hface i _)).symm))
    fun χ χ' s s' h₁ h₂ h₃ h₄ => hw (fun i m => Eq.trans ?_ (congrArg χ' (hface i _)).symm)
      fun i => Eq.trans ?_ (congrArg s' (hface i _)).symm
  · rcases i with x | t
    exacts [h₁ x m, h₂ t m]
  · rcases i with x | t
    exacts [h₃ x, h₄ t]

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
