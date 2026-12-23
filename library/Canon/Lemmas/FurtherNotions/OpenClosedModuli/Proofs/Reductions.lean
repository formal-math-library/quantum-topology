/-
The surfaces without free boundaries as reductions of the categories of surfaces with D-branes.
-/
import Canon.Lemmas.CategoryTheory.Twisted.MarkedProjections
import Canon.Lemmas.FurtherNotions.CircleCapping.Labels
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.LabelProjections
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Comparison

/-!
# Surfaces without D-branes

The cellular category without D-branes consists of the cells of the cellular category with D-branes
that have no free boundaries, and a cycle between circles is a boundary if it is one after gluing
annuli to the circles that end at intervals from a given D-brane to itself.  The same holds for the
category of chains on moduli spaces.

## Main results

* `ChainFactorization.OpenClosed.isReduction`
* `FurtherNotions.OpenClosedModuli.OpenClosedChains.isReduction`
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli FurtherNotions.CircleCapping

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L L₀ : Type u} [IsEmpty L₀] (f : L₀ → L)

theorem branes_mapBoundary (α : OpenClosedBoundary L₀) : (mapBoundary f α).branes = ∅ :=
  Set.eq_empty_of_forall_notMem (by
    rintro _ (⟨i, -⟩ | ⟨i, -⟩) <;> exact isEmptyElim (α.src i))

variable [Nontrivial L]

/-- **Surfaces without D-branes** in the cellular category. -/
theorem _root_.ChainFactorization.OpenClosed.isReduction :
    MarkedCategory.IsReduction (OpenClosed.mapBranes (K := K) (d := d) f)
      OpenClosed.mk (fun i => {s | s.numClosed = 0 ∧ s.branes ⊆ {i}})
      (fun i => OpenClosed.branesProjection K d {i}) (OpenClosed.branesProjection K d ∅) where
  isImage := OpenClosed.isImage_mapBranes f
  exists_comp := by
    obtain ⟨i, j, h⟩ := exists_pair_ne L
    exact ⟨i, j, h, fun x => (branesProj_branesProj _ x).trans
      (congrArg (fun S => branesProj K d S x) (by simp [h.symm]))⟩
  app_app i V W x := (branesProj_branesProj _ x).trans
    (congrArg (fun S => branesProj K d S x) (Set.empty_inter _))
  detects a b i x hx h := by
    obtain ⟨A, hA⟩ := Opening.exists_opening K d (mapBoundary f a.boundary) i
    obtain ⟨B, hB⟩ := Opening.exists_opening K d (mapBoundary f b.boundary) i
    obtain ⟨hA₁, hA₂, -⟩ := hA {i} rfl (branes_mapBoundary f _ ▸ Set.empty_subset _)
    obtain ⟨hB₁, -, hB₂⟩ := hB {i} rfl (branes_mapBoundary f _ ▸ Set.empty_subset _)
    have h' := h A.target.1 ⟨A.target.2, hA₁⟩ B.target.1 ⟨B.target.2, hB₁⟩ A.annuli B.cap
      A.boundaryChain_annuli B.isCaps_cap.choose_spec.boundaryChain_eq_zero hA₂ hB₂
    exact (A.cells_mem_range_iff B hx).1 (glueChain_assoc A.annuli x B.cap ▸ h')

/-- **Surfaces without D-branes** in the category of chains on moduli spaces. -/
theorem OpenClosedChains.isReduction :
    MarkedCategory.IsReduction (OpenClosedChains.mapBranesMonoidal (K := K) (d := d) f)
      OpenClosedChains.mk (fun i => {s | s.numClosed = 0 ∧ s.branes ⊆ {i}})
      (fun i => labelProjection K d {i}) (labelProjection K d ∅) where
  isImage := isImage_mapBranes f
  exists_comp := by
    obtain ⟨i, j, h⟩ := exists_pair_ne L
    exact ⟨i, j, h, fun x => (labelProj_labelProj _ x).trans
      (congrArg (fun S => labelProj S x) (by simp [h.symm]))⟩
  app_app i V W x := (labelProj_labelProj _ x).trans
    (congrArg (fun S => labelProj S x) (Set.empty_inter _))
  detects a b i x hx h := by
    have hf (α : OpenClosedBoundary L₀) : (mapBoundary f α).branes ⊆ {i} :=
      branes_mapBoundary f α ▸ Set.empty_subset _
    obtain ⟨A, hA⟩ := Opening.exists_opening K d (mapBoundary f a.boundary) i
    obtain ⟨B, hB⟩ := Opening.exists_opening K d (mapBoundary f b.boundary) i
    obtain ⟨hA', -⟩ := hA {i} rfl (hf _)
    obtain ⟨hB', -⟩ := hB {i} rfl (hf _)
    obtain ⟨_, hw⟩ := A.isPrecapping_before
    obtain ⟨_, ha⟩ := B.isCapping_after
    have h' := h A.target.1 ⟨A.target.2, hA'⟩ B.target.1 ⟨B.target.2, hB'⟩ A.surfaceAnnuli
      B.surfaceCap A.boundary_surfaceAnnuli B.boundary_surfaceCap
      (labelProj_chain _ (hw.hasLabels (hf _) hA')) (labelProj_chain _ (ha.hasLabels (hf _) hB'))
    exact (A.comp_mem_range_iff B i hx).1 h'

end FurtherNotions.OpenClosedModuli

end
