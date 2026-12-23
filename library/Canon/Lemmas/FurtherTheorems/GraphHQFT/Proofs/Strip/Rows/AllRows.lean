/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.ExistsRow
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.ReachesCut
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.ReachesPair
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Words

/-!
# The state sums of all rows of triangles

The sheets on both sides of a strip are covered by a row of triangles, which are linear in the
coordinates of the strip.  From rows of two triangles one comes to all others, with the same state
sum.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_row`: all rows have the same state sum.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FurtherTheorems.GraphHQFT (words_induction)

universe w w' v' v u

namespace FurtherTheory.GraphHQFT.RibbonGraph

/-- **All rows have the same state sum.** -/
theorem exists_row {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {k : Type w} [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsAdditiveSpherical k C] {G : Type w'} [Group G] {γ : Grading G C} {R : Reps k γ}
    {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
    {g : C(↥Γ.supportᶜ, X)} [Nonempty R.Label] {K : (Γ.Leg → List (Step R.Label)) → k}
    (hγ : γ.IsGFusion k) (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hK : IsRowWeight R K)
    (hP : ∀ η : ∀ q, Path (g q) x, (pairRegion η).IsRegular)
    (hE : ∀ h : Fin Γ.arcs × Bool, ∃ l : Γ.Leg, l.tip = h)
    {n : Γ.Leg → ℕ} {t : ∀ l, Fin (n l) → Bool} (ht : ∀ l b, ∃ i, t l i = b) :
    ∃ y : ∀ l, Row (t l), ∀ η, (Γ.region g η (rowTri y)).IsRegular ∧
      (Γ.region g η (rowTri y)).sum φ R (fun χ s => K fun l => List.ofFn fun i =>
        ⟨t l i, fun o j => χ (rowTri y (⟨l, i⟩, o) (sideMiddlePoint j)),
          fun o => s (rowTri y (⟨l, i⟩, o) stdSimplex.barycenter)⟩) =
        (pairRegion η).sum φ R ((pairRegion η).rowWeight K pairRow) := by
  classical
  refine Reaches.exists_row hγ hd (words_induction (reaches_pair hP hE)
    (fun m l Y Y' h => h.swap hγ hd hK) (fun m l Y b Y' h => h.cut hγ hd hK) fun l b => ?_)
  simpa [List.mem_ofFn] using ht l b

end FurtherTheory.GraphHQFT.RibbonGraph
