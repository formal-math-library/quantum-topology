/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.IsPlaced
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Numbers

/-!
# Rows of triangles with the same state sum

The sheets of a ribbon graph are covered by rows of triangles.  A region with these triangles may
have a given state sum for all paths to the base point.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Reaches`: the marks of rows with a given state sum.
* `FurtherTheory.GraphHQFT.RibbonGraph.pairRegion`: the region with two triangles on every sheet.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region IsRows)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  {G : Type w'} [Group G] {γ : Grading G C} {R : Reps k γ} {X : Type v'} [TopologicalSpace X]
  {x : X} (φ : FundamentalGroup.Concat X x ≃* G) (g : C(↥Γ.supportᶜ, X)) [Nonempty R.Label]
  (K : (Γ.Leg → List (Step R.Label)) → k) (z : (∀ q, Path (g q) x) → k)

/-- **The rows with the marks `m` have the state sum `z`**, at some places in the strips, for all
paths to the base point. -/
def Reaches (m : Γ.Leg → List Bool) : Prop :=
  ∃ (J : Type) (tri : J → C(stdSimplex ℝ (Fin 3), W.W)) (row : Γ.Leg → List (Bool × (Bool → J))),
    (∀ l, (row l).map Prod.fst = m l) ∧ (∀ l, IsPlaced tri l.tip (0, 0) (row l) (1, 1)) ∧
      IsRows row ∧ (∀ j, ∃ l, ∃ t ∈ row l, ∃ o, t.2 o = j) ∧ ∀ η, (Γ.region g η tri).IsRegular ∧
        (∀ l, ∀ t ∈ row l, ∀ o, (Γ.region g η tri).IsOutgoing φ (t.2 o) !o) ∧
          (Γ.region g η tri).sum φ R ((Γ.region g η tri).rowWeight K row) = z η

variable {g}

/-- The region with two triangles on every sheet. -/
abbrev pairRegion (η : ∀ q, Path (g q) x) : Region X x :=
  Γ.region g η fun a : Γ.Flank × Bool => sheetFace a.1 true a.2

/-- The rows of two triangles. -/
def pairRow (l : Γ.Leg) : List (Bool × (Bool → Γ.Flank × Bool)) :=
  [(true, fun o => ((l.tip, !o), true)), (false, fun o => ((l.tip, !o), false))]

end FurtherTheory.GraphHQFT.RibbonGraph

end
