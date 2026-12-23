/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarCoord
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Block

/-!
# Places of rows of triangles

The sheets on both sides of a strip are covered by a row of triangles, which are linear in the
coordinates of the strip.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsPlaced`: the place of a row in the strip.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.isPlaced_append`: the place of two rows.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsPlaced.side_eq`: neighbours have a side in common.
-/

open Set RibbonGraphB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint sideMiddlePoint_apply)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {J J' : Type}
  {tri : J → C(stdSimplex ℝ (Fin 3), W.W)} {h : Fin Γ.arcs × Bool} {p p' : ℝ × ℝ}
  {r r' : List (Bool × (Bool → J))}

variable (tri h p') in
/-- **A row of triangles in a strip**, on the sheets on both sides.  It leads from the line with the
ends `(p.1, -1)` and `(p.2, 1)` to the one with the ends `(p'.1, -1)` and `(p'.2, 1)`. -/
def IsPlaced : List (Bool × (Bool → J)) → ℝ × ℝ → Prop
  | [], p => p = p'
  | t :: r, p => ∃ u ∈ Ico (0 : ℝ) (bif t.1 then p.2 else p.1), (∀ o q, tri (t.2 o) q =
      sheet (h, !o) (∑ i, q i • ![(p.1, outward false), (u, outward t.1), (p.2, outward true)] i)) ∧
        IsPlaced r (bif t.1 then (p.1, u) else (u, p.2))

/-- The place of two rows, one after the other. -/
theorem isPlaced_append : IsPlaced tri h p' (r ++ r') p ↔
    ∃ q, IsPlaced tri h q r p ∧ IsPlaced tri h p' r' q := by
  induction r generalizing p with
  | nil => simp [IsPlaced]
  | cons t r ih =>
    simp only [List.cons_append, IsPlaced, ih]
    constructor
    · rintro ⟨u, hu, ht, q, hq, hq'⟩
      exact ⟨q, ⟨u, hu, ht, hq⟩, hq'⟩
    · rintro ⟨q, ⟨u, hu, ht, hq⟩, hq'⟩
      exact ⟨u, hu, ht, q, hq, hq'⟩

/-- The triangles of a row with other names. -/
theorem IsPlaced.map (hr : IsPlaced tri h p' r p) {tri' : J' → C(stdSimplex ℝ (Fin 3), W.W)}
    {f : J → J'} (hf : ∀ t ∈ r, ∀ o, tri' (f (t.2 o)) = tri (t.2 o)) :
    IsPlaced tri' h p' (r.map fun t => (t.1, fun o => f (t.2 o))) p := by
  induction r generalizing p with
  | nil => exact hr
  | cons t r ih =>
    obtain ⟨u, hu, ht, hr⟩ := hr
    exact ⟨u, hu, fun o q => (DFunLike.congr_fun (hf t List.mem_cons_self o) q).trans (ht o q),
      ih hr fun t ht => hf t (List.mem_cons_of_mem _ ht)⟩

/-- The lines of a row are in the strip. -/
theorem IsPlaced.mem (hr : IsPlaced tri h p' r p) (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    p' ∈ Icc (0 : ℝ × ℝ) 1 := by
  induction r generalizing p with
  | nil => exact hr ▸ hp
  | cons t r ih =>
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
    obtain ⟨_ | _, c⟩ := t <;> obtain ⟨u, hu, -, hr⟩ := hr
    exacts [ih hr ⟨⟨hu.1, h₂⟩, hu.2.le.trans h₃, h₄⟩, ih hr ⟨⟨h₁, hu.1⟩, h₃, hu.2.le.trans h₄⟩]

/-- Neighbours in a row have a side in common. -/
theorem IsPlaced.side_eq {t t' : Bool × (Bool → J)} (hr : IsPlaced tri h p' (r ++ t' :: r') p)
    (ht : t ∈ r.getLast?) (o : Bool) : tri (t.2 o) (sideMiddlePoint (bif t.1 then 2 else 0)) =
      tri (t'.2 o) (sideMiddlePoint 1) := by
  obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.1 ht
  rw [List.append_assoc, isPlaced_append] at hr
  obtain ⟨q, -, u, -, ht, u', -, ht', -⟩ := hr
  refine (ht o _).trans (.trans (congrArg _ ?_) (ht' o _).symm)
  cases t.1 <;> ext <;> simp [sideMiddlePoint_apply, Fin.sum_univ_three, outward]

end FurtherTheory.GraphHQFT.RibbonGraph

end
