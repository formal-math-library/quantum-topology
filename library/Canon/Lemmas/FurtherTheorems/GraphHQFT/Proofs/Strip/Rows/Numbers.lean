/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.FlipSide
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.RowWeight

/-!
# Rows of triangles of a region

Some triangles of a region are numbered in rows, on both sides of strips.  Their labels and states
are the values of a weight.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsRows`: rows without repetitions.
* `FurtherTheorems.GraphHQFT.cutRow`: rows where a triangle is cut in halves.
* `FurtherTheorems.GraphHQFT.Region.rowWeight`: a weight of rows for labels and states in a region.
-/

open Function Set HQFT.StateSum
open FurtherTheory.GraphHQFT (Step)

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {J H A B : Type*}

/-- **Rows of triangles**, on both sides of strips, without repetitions. -/
structure IsRows (row : H → List (Bool × (Bool → J))) : Prop where
  nodup : ∀ h, ((row h).flatMap fun t => [t.2 true, t.2 false]).Nodup
  ne : ∀ {h h'}, h ≠ h' → ∀ t ∈ row h, ∀ t' ∈ row h', ∀ o o', t.2 o ≠ t'.2 o'

open scoped Classical in
/-- The new numbers of triangles that are not cut. -/
def keep (c : Bool → J) (i : J) : {i // i ∉ range c} ⊕ Bool × Bool :=
  if h : i ∉ range c then .inl ⟨i, h⟩ else .inr (true, true)

/-- **Rows where a triangle is cut in halves**, between the rows `l` and `l'`. -/
def cutRow [DecidableEq H] (c : Bool → J) (front : Bool) (row : H → List (Bool × (Bool → J)))
    (h : H) (l l' : List (Bool × (Bool → J))) :
    H → List (Bool × (Bool → {i // i ∉ range c} ⊕ Bool × Bool)) :=
  let f (r : List (Bool × (Bool → J))) := r.map fun t => (t.1, fun o => keep c (t.2 o))
  update (fun h => f (row h)) h (f l ++ (front, fun o => .inr (o, front)) ::
    (front, fun o => .inr (o, !front)) :: f l')

/-- **A weight of rows** for the labels and states in a region. -/
def Region.rowWeight {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)
    (K : (H → List (Step A)) → B) (row : H → List (Bool × (Bool → P.Index)))
    (χ : P.around.W → A) (s : P.around.W → ℕ) : B :=
  K fun h => (row h).map fun t =>
    ⟨t.1, fun o => P.sides χ (t.2 o), fun o => P.middles s (t.2 o)⟩

end FurtherTheorems.GraphHQFT

end
