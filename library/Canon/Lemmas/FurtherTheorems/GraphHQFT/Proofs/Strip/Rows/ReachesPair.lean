/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Reaches
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetSign

/-!
# Rows of two triangles

The two triangles of every sheet are a row, from the middle of a coupon to the middle of an arc.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.reaches_pair`: rows of two triangles have the state sum of
  their region.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (IsRows)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

theorem isPlaced_pairRow (l : Γ.Leg) : IsPlaced (fun a : Γ.Flank × Bool => sheetFace a.1 true a.2)
    l.tip (0, 0) (pairRow l) (1, 1) := by
  refine ⟨0, ⟨le_rfl, one_pos⟩, fun o q => congrArg (sheet (l.tip, !o)) ?_, 0, ⟨le_rfl, one_pos⟩,
    fun o q => congrArg (sheet (l.tip, !o)) ?_, rfl⟩ <;>
    exact Finset.sum_congr rfl fun i _ => congrArg (q i • ·) (by fin_cases i <;> rfl)

theorem isRows_pairRow : IsRows (pairRow (Γ := Γ)) where
  nodup l := by simp [pairRow]
  ne {l l'} hl t ht t' ht' o o' h := by
    have key : ∀ l : Γ.Leg, ∀ t ∈ pairRow l, ∀ o, (t.2 o).1.1 = l.tip := by simp [pairRow]
    exact hl (Leg.injective_tip ((key l t ht o).symm.trans
      ((congrArg (·.1.1) h).trans (key l' t' ht' o'))))

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)}

theorem isOutgoing_pairRow (η : ∀ q, Path (g q) x) (l : Γ.Leg) {t} (ht : t ∈ pairRow l) (o : Bool) :
    (pairRegion η).IsOutgoing φ (t.2 o) !o := by
  refine fun S e he h => (outgoing_sheetFace S (t.2 o).1 true (t.2 o).2 he h).trans ?_
  revert t
  simp [pairRow]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [Nonempty R.Label] {K : (Γ.Leg → List (Step R.Label)) → k}

/-- **Rows of two triangles** have the state sum of their region. -/
theorem reaches_pair (hP : ∀ η : ∀ q, Path (g q) x, (pairRegion η).IsRegular)
    (hE : ∀ h : Fin Γ.arcs × Bool, ∃ l : Γ.Leg, l.tip = h) :
    Reaches φ g K (fun η => (pairRegion η).sum φ R ((pairRegion η).rowWeight K pairRow))
      fun _ => [true, false] := by
  refine ⟨Γ.Flank × Bool, fun a => sheetFace a.1 true a.2, pairRow, fun l => rfl, isPlaced_pairRow,
    isRows_pairRow, fun ⟨⟨h, o⟩, near⟩ => ?_,
    fun η => ⟨hP η, fun l t ht => isOutgoing_pairRow η l ht, rfl⟩⟩
  obtain ⟨l, rfl⟩ := hE h
  cases near
  exacts [⟨l, _, .tail _ (.head _), !o, by simp⟩, ⟨l, _, .head _, !o, by simp⟩]

end FurtherTheory.GraphHQFT.RibbonGraph

end
