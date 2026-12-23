/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfLabels
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Strand

/-!
# Invariant weights of rows

A weight that depends on the labels and states of rows of triangles is invariant if its value for a
row is the sum of its values for rows with another diagonal, or with one more vertex, that the
tetrahedra between the rows give.

## Main definitions

* `FurtherTheory.GraphHQFT.IsRowWeight`: the invariant weights.
-/

open Function CategoryTheory MonoidalCategory TensorCat HQFT.StateSum DefectTQFT
open FurtherTheorems.GraphHQFT (cutSide)
open FurtherTheorems.GraphHQFT.Region (halfLabel halfWeight)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

open scoped Classical in
/-- **Invariant weights of rows.** -/
structure IsRowWeight {H : Type*} (K : (H → List (Step R.Label)) → k) : Prop where
  /-- The triangles `023`, `012` of a quadrilateral are replaced by `013`, `123` on both sides of a
  strip.  The labels are `a` on `23`, `b` on `01`, `l` on `12`, `c` on `03`, `d` on `02` and `z` and
  `z'` on `13`. -/
  swap (r : H → List (Step R.Label)) (h : H) (X Y : List (Step R.Label)) (a b : R.Label)
    (l c d : Bool → R.Label) (s s' : Bool → ℕ) (hX : ∀ t ∈ X.getLast?, ∀ o, t.exit o = c o) :
    K (update r h (X ++ ⟨true, fun o => ![a, c o, d o], s⟩ ::
        ⟨false, fun o => ![l o, d o, b], s'⟩ :: Y)) =
      ∑ z ∈ R.labelsOfDegree (a.1 * (l true).1), R.weight z *
        ∑ n ∈ Finset.range (R.rank z (c true) b), ∑ n' ∈ Finset.range (R.rank a z (l true)),
          R.gp b (d true) (l true) a z (c true) n' (s true) n (s' true) *
      ∑ z' ∈ R.labelsOfDegree (a.1 * (l false).1), R.weight z' *
        ∑ m ∈ Finset.range (R.rank z' (c false) b), ∑ m' ∈ Finset.range (R.rank a z' (l false)),
          R.gn b (d false) (l false) a z' (c false) m' (s false) m (s' false) *
      K (update r h (X ++
        ⟨false, fun o => ![bif o then z else z', c o, b], fun o => bif o then n else m⟩ ::
          ⟨true, fun o => ![a, bif o then z else z', l o], fun o => bif o then n' else m'⟩ :: Y))
  /-- A triangle is cut to the middle of the side in front of the strip or behind it, on both sides
  of the strip. -/
  cut (r : H → List (Step R.Label)) (h : H) (X Y : List (Step R.Label)) (front : Bool)
    (L : Bool → Fin 3 → R.Label) (hL : L true (cutSide front) = L false (cutSide front))
    (s : Bool → ℕ) (g₀ g₁ : G) (hg : (L true (cutSide front)).1 = g₁ * g₀)
    (hX : ∀ t ∈ X.getLast?, ∀ o, t.exit o = L o 1) :
    K (update r h (X ++ ⟨front, L, s⟩ :: Y)) = (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ *
      ∑ u₀ ∈ R.labelsOfDegree g₀, ∑ u₁ ∈ R.labelsOfDegree g₁,
      ∑ z₀ ∈ R.labelsOfDegree (bif front then g₀ * (L false 2).1 else (L false 0).1 * g₁),
      ∑ z₁ ∈ R.labelsOfDegree (bif front then g₀ * (L true 2).1 else (L true 0).1 * g₁),
      let u : Bool → R.Label := fun b => bif b then u₁ else u₀
      let z : Bool → R.Label := fun o => bif o then z₁ else z₀
      let L' : Bool → Bool → Fin 3 → R.Label := fun o => halfLabel front (L o) u (z o)
      R.weight u₀ * R.weight u₁ * R.weight z₀ * R.weight z₁ *
        ∑ t ∈ Finset.range (R.rank u₁ (L true (cutSide front)) u₀),
        ∑ n ∈ Fintype.piFinset fun a : Bool × Bool =>
            Finset.range (R.rank (L' a.1 a.2 0) (L' a.1 a.2 1) (L' a.1 a.2 2)),
          (∏ o, halfWeight R front (o != front) (L o) u (z o) (s o) t fun upper => n (o, upper)) *
            K (update r h (X ++ ⟨front, fun o => L' o front, fun o => n (o, front)⟩ ::
              ⟨front, fun o => L' o !front, fun o => n (o, !front)⟩ :: Y))

end FurtherTheory.GraphHQFT

end
