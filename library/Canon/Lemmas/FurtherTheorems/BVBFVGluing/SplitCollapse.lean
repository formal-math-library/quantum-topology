/-
The collapses of a boundary operator as a sum over divisions.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SubsetSplit

/-!
# Collapses as a sum over divisions

The collapses of a given number of vertices are a sum over the divisions of the list of fields into
those that collapse and the others.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- The collapses of a given number of vertices, as a sum over divisions. -/
theorem collapseTerm_eq_splitSum_collapsedValue (k' : ℕ)
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    collapseTerm V G oN k' F l = splitSum (fun S T => ∑ inA : Bool, if IsOnPart G inA S then
      ∑ τ : Fin (k' + 1) → V.Monomial, ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA),
        collapseScalar V G inA τ S P * collapsedValue G oN inA (externalWord V G τ S P) _
          (boundaryFaceForm V G S τ P oN inA) F T
      else 0) l := by
  rw [collapseTerm, ← splitSum_finset_sum]
  refine Finset.sum_congr rfl fun inA _ => ?_
  rw [← sum_subsets_eq_splitSum, Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hiff : (∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)) ↔
      IsOnPart G inA (((List.finRange l.length).filter fun a => a ∈ A).map l.get) := by
    simp [IsOnPart]
  simp only [subsetTerm, mul_ite, mul_zero, Finset.mul_sum]
  refine if_congr hiff ?_ rfl
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun P _ => ?_
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  rw [collapseScalar, unit_mul_constantCoefficient]
  refine congrArg (fun c => constantCoefficient c _) ?_
  simp only [Units.val_mul, Int.cast_mul]
  ring

end FurtherTheorems.BVBFVGluing
