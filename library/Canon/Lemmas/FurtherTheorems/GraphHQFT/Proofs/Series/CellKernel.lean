/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Algebra

/-!
# The collar on weights of coupons with one slot

A weight on the outer end of the collar of a slot is a combination of weights of coupons with one
slot.  Then the collar makes of it the same combination on its inner end.

## Main results

* `FurtherTheorems.GraphHQFT.collarKernel_eq_sum_cells`
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar FieldTheoryResults.DeltaSurface
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction CategoryTheory.Semisimple DefectTQFT.SurgeryHQFT.OpenBook.Stages
open scoped Classical

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type} [Finite ι] {V : ι → γ.GCentre}
  [Nonempty R.Label] {x y : G × ι}
  (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (V x.2) ⟶
    ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (V y.2))
  {ρ : PathDegree slotPattern.Space G} {K : Type*} [Fintype K] (m : K → ∀ a, SlitMap R (V a))

/-- **The collar on weights of a coupon with one slot**, with the colouring `c` on the inner end. -/
theorem collarKernel_eq_sum_cells (hq : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hρ : colourDeg ρ (slotPattern.collarSystem id)
      ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1)
    (c : Colouring slotTri (slotDegree ρ) R) (W : K → k)
    (hx : ∀ κ, W κ ≠ 0 → c.label (true, 1) 2 = (m κ x.2).hi ∧ c.label (true, 2) 0 = (m κ x.2).lo)
    (hy : ∀ κ, W κ ≠ 0 → c.label (false, 1) 2 = (m κ y.2).hi ∧ c.label (false, 2) 0 = (m κ y.2).lo)
    {F : (slotPattern.Space → R.Label) → (slotPattern.Space → ℕ) → k}
    (hF : ∀ μ r, (∀ e t l, μ (slotFace false e t (sideMiddlePoint l)) = c.label (e, t) l) →
      (∀ e t, r (slotFace false e t stdSimplex.barycenter) = c.state (e, t)) → F μ r = ∑ κ, W κ *
        cellsWeight hγ cr (placeHom _ _ [] (strandSlit hγ cr (m κ) h) [])
          (μ (slotFace true true 0 (sideMiddlePoint 1)))
          (μ (slotFace true true 3 (sideMiddlePoint 1)))
          [annulusCell μ r true false] [annulusCell μ r true true]) :
    collarKernel (slotPattern.collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn R.labelsOfDegree
        (fun a b c => Finset.range (R.rank a b c)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) F c.labelAt c.stateAt =
      ∑ κ, W κ * cellsWeight hγ cr (placeHom _ _ [] (strandSlit hγ cr (m κ) h) [])
        (c.label (true, 0) 1) (c.label (true, 3) 1)
        [ringCell (fun t => c.label (false, t)) fun t => c.state (false, t)]
        [ringCell (fun t => c.label (true, t)) fun t => c.state (true, t)] := by
  let D : K → (slotPattern.Space → R.Label) → (slotPattern.Space → ℕ) → k := fun κ μ r =>
    pageWeight hγ cr (m κ) (placeHom (Crossing.structure' hγ.anchor cr) V [] h []) Nat.one_pos
      (fun b z => (slotPattern.collarSystem id).edgeCentres.piecewise μ
        (fun _ => Classical.arbitrary R.Label) (slotPattern.outer (doublePoint Nat.one_pos b z)))
      fun b z => (slotPattern.collarSystem id).faceCentres.piecewise r
        (fun _ => Classical.arbitrary ℕ) (slotPattern.outer (doublePoint Nat.one_pos b z))
  have hD : ∀ κ μ r, D κ μ r =
      cellsWeight hγ cr (placeHom _ _ [] (strandSlit hγ cr (m κ) h) [])
        (μ (slotFace true true 0 (sideMiddlePoint 1)))
        (μ (slotFace true true 3 (sideMiddlePoint 1)))
        [annulusCell μ r true false] [annulusCell μ r true true] := fun κ μ r => by
    refine pageWeight_outerCells hγ cr (m κ) h Nat.one_pos rfl 0 (fun b t l => ?_) fun b t => ?_
    · rw [doublePoint_stdFace]
      exact Finset.piecewise_eq_of_mem _ _ _ (slotFace_side_mem true (!b) t l)
    · rw [doublePoint_stdFace]
      exact Finset.piecewise_eq_of_mem _ _ _ (slotFace_barycenter_mem true (!b) t)
  refine ((collarKernel_eq_mul _ _ _ _ _ _ _ _ _ 1 (f' := fun μ r => ∑ κ, W κ * D κ μ r) _ _
    fun μ r _ hμ hr => ?_).trans (one_mul _)).trans ((collarKernel_sum _ _ _ _ _ _ _ _ _ _ _ _
      _).trans (Finset.sum_congr rfl fun κ _ => ?_))
  · rw [one_mul, hF μ r (fun e t l => (hμ _ rfl).trans (c.labelAt_slotFace e t l))
      fun e t => (hr _ rfl).trans (c.stateAt_slotFace e t)]
    simp only [hD]
  · rw [collarKernel_mul]
    by_cases hW : W κ = 0
    · rw [hW, zero_mul, zero_mul]
    · exact congrArg _ (collarKernel_slot hγ cr (m κ) h c hq hρ (hx κ hW) (hy κ hW))

end FurtherTheorems.GraphHQFT

end
