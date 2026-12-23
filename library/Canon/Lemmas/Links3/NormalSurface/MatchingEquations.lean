/-
The solutions of the matching equations.
-/
import Canon.Lemmas.Links3.NormalSurface.PieceCounts
import Canon.Published3.NormalSurface.MatchingEquations

/-!
# The solutions of the matching equations

They are the coordinates with equally many arcs of each type on the two sides of every face.

* `Published3.NormalSurface.solves_iff`
* `Published3.NormalSurface.solves_iff_arcSum`
-/

namespace Published3.NormalSurface

open Finset Matrix TetrahedralGluing

/-- **The solutions** have equally many arcs around each corner on the two sides of a face. -/
theorem solves_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {g : TetrahedralGluing τ}
    {x : τ × Fin 10 → ℕ} : matchingEquations g *ᵥ (fun k => (x k : ℤ)) = 0 ↔ ∀ f b, b ≠ f.2 →
      arcCount x f.1 f.2 b = arcCount x (g.partner f).1 (g.partner f).2 (g.vertexMap f b) := by
  have h : ∀ t a b, ∑ k, arcCount (Pi.single k (1 : ℤ)) t a b * x k = (arcCount x t a b : ℕ) := by
    intro t a b
    simp only [arcCount, sum_mul]
    rw [sum_comm, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [Pi.single_apply]
  rw [funext_iff, Subtype.forall, Prod.forall]
  refine forall₃_congr fun f b hb => ?_
  simp only [mulVec, dotProduct, matchingEquations, of_apply, sub_mul, sum_sub_distrib, h]
  simp [sub_eq_zero]

/-- The solutions in terms of the sums of arcs. -/
theorem solves_iff_arcSum {τ : Type} [Fintype τ] [DecidableEq τ] {g : TetrahedralGluing τ}
    {x : τ × Fin 10 → ℕ} : matchingEquations g *ᵥ (fun k => (x k : ℤ)) = 0 ↔
      ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b) := by
  rw [solves_iff]
  refine forall₂_congr fun f b => ?_
  by_cases hb : b = f.2
  · subst hb
    exact iff_of_true (absurd rfl) (g.vertexMap_self f ▸
      (arcSum_self x f.1 f.2).trans (arcSum_self x (g.partner f).1 (g.partner f).2).symm)
  · have h : g.vertexMap f b ≠ (g.partner f).2 :=
      g.vertexMap_self f ▸ (g.vertexMap f).injective.ne hb
    rw [Links.PieceCounts.arcCount_eq_arcSum x f.1 hb, Links.PieceCounts.arcCount_eq_arcSum _ _ h]
    exact ⟨fun h => h hb, fun h _ => h⟩

/-- The types of squares and octagons with an arc around the corner `b` of the face `a`. -/
def middleTypes (a b : Fin 4) : Fin 10 × Fin 10 × Fin 10 :=
  if b = a.rev then (6, 7, 8)
  else if (a + b).val = 1 ∨ (a + b).val = 5 then (4, 8, 9)
  else (5, 7, 9)

/-- The arcs around the corner `b` of the face `a`. -/
theorem arcSum_eq {τ : Type} (x : τ × Fin 10 → ℕ) (t : τ) {a b : Fin 4} (h : a ≠ b) :
    arcSum x (t, a) b = x (t, b.castLE (by norm_num)) + (x (t, (middleTypes a b).1) +
      (x (t, (middleTypes a b).2.1) + x (t, (middleTypes a b).2.2))) := by
  have key : ∀ a b : Fin 4, a ≠ b → ∀ k, _root_.NormalSurface.arcNumber k a b =
      (if k = b.castLE (by norm_num) then 1 else 0) + ((if k = (middleTypes a b).1 then 1 else 0) +
        ((if k = (middleTypes a b).2.1 then 1 else 0) +
          if k = (middleTypes a b).2.2 then 1 else 0)) := by
    decide
  simp [arcSum, key a b h, add_mul, sum_add_distrib]

/-- **A matching equation**, written out. -/
theorem arcs_eq {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (f : τ × Fin 4)
    {b : Fin 4} (h : f.2 ≠ b) : x (f.1, b.castLE (by norm_num)) + (x (f.1, (middleTypes f.2 b).1) +
      (x (f.1, (middleTypes f.2 b).2.1) + x (f.1, (middleTypes f.2 b).2.2))) =
    x ((g.partner f).1, (g.vertexMap f b).castLE (by norm_num)) +
      (x ((g.partner f).1, (middleTypes (g.partner f).2 (g.vertexMap f b)).1) +
        (x ((g.partner f).1, (middleTypes (g.partner f).2 (g.vertexMap f b)).2.1) +
          x ((g.partner f).1, (middleTypes (g.partner f).2 (g.vertexMap f b)).2.2))) := by
  rw [← arcSum_eq x f.1 h, hx, ← arcSum_eq]
  exact g.vertexMap_self f ▸ (g.vertexMap f).injective.ne h

end Published3.NormalSurface
