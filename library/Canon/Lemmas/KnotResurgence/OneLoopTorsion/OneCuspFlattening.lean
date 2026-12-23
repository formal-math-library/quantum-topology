/-
Flattenings are the integer solutions of the Neumann–Zagier equation of one cusp.
-/
import Canon.KnotResurgence.OneLoopInvariant
import Canon.KnotResurgence.ThreeDIndex

/-!
# The Neumann–Zagier equation of one peripheral curve

An ideal triangulation with one torus cusp has as many edges as tetrahedra.  Any one of the edge
equations follows from the others, so the row of one edge can be given to a peripheral curve.  With
these rows the integer solutions of `A f + B f'' = η` are exactly the combinatorial flattenings.

## Main result

* `TuraevViro.GluedTetrahedra.isCombinatorialFlattening_iff_mulVec`
-/

open Finset Matrix

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- Let an oriented ideal triangulation have as many edges as tetrahedra, as with one torus cusp,
and let the equation of the peripheral curve `L` replace the one of the edge `e r`.  Integers `f`,
`f'`, `f''` are a combinatorial flattening along `L` exactly if they have sum one in each
tetrahedron and solve `A f + B f'' = η`, where `A = G - G'`, `B = G'' - G'`, and `η` is `2 - ∑ G'`
in the rows of the edges and `- ∑ G'` in the row of `L`. -/
theorem isCombinatorialFlattening_iff_mulVec (hT : T.IsOrientedIdeal) (e : T.Tet ≃ T.Edge)
    (r : T.Tet) (L : T.CuspLoop) {G : Fin 3 → Matrix T.Tet T.Tet ℤ}
    (hG : G = T.gluingMatrix e (.punit r) fun _ : Unit => L) (F : T.Tet → Fin 3 → ℤ) :
    T.IsCombinatorialFlattening L F ↔
      (∀ t, F t 0 + F t 1 + F t 2 = 1) ∧
      (G 0 - G 1) *ᵥ (F · 0) + (G 2 - G 1) *ᵥ (F · 2) =
        fun i => (if i = r then 0 else 2) - ∑ t, G 1 i t := by
  subst hG
  have hr : ∀ j i t, T.gluingMatrix e (.punit r) (fun _ : Unit => L) j i t =
      if i = r then L.cornerCount t j else (T.edgeCount (e i) t j : ℤ) := fun j i t => by
    rw [gluingMatrix]
    split_ifs with h
    · exact h ▸ congrFun ((Function.Embedding.punit r).injective.extend_apply _ _ ()) t
    · rw [Function.extend_apply' _ _ _ fun ⟨_, ha⟩ => h ha.symm]
  have key : ∀ c : T.Tet → Fin 3 → ℤ, (∀ t, F t 0 + F t 1 + F t 2 = 1) →
      ∑ t, (c t 0 - c t 1) * F t 0 + ∑ t, (c t 2 - c t 1) * F t 2 + ∑ t, c t 1 =
        ∑ t, ∑ j, c t j * F t j := fun c h => by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_three]
    linear_combination -c t 1 * h t
  simp only [IsCombinatorialFlattening, hT, true_and, Fin.sum_univ_three (F _)]
  refine and_congr_right fun h => ?_
  simp only [funext_iff, eq_sub_iff_add_eq, Pi.add_apply, mulVec, dotProduct, Matrix.sub_apply, hr]
  constructor
  · rintro ⟨he, hl⟩ i
    split_ifs
    exacts [(key _ h).trans hl, (key _ h).trans (he (e i))]
  · intro hi
    have he : ∀ i, i ≠ r → ∑ t, ∑ j, (T.edgeCount (e i) t j : ℤ) * F t j - 2 = 0 := fun i h' => by
      rw [← key (fun t j => T.edgeCount (e i) t j) h, sub_eq_zero]
      simpa only [if_neg h'] using hi i
    have h2 : ∑ i, (∑ t, ∑ j, (T.edgeCount (e i) t j : ℤ) * F t j - 2) = 0 := by
      rw [sum_sub_distrib, e.sum_comp fun x => ∑ t, ∑ j, (T.edgeCount x t j : ℤ) * F t j, sum_comm,
        sub_eq_zero]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      simp only [← sum_mul, ← Nat.cast_sum, T.sum_edgeCount, ← mul_sum, Fin.sum_univ_three, h t]
      rfl
    rw [sum_eq_single r (fun i _ => he i) (by simp)] at h2
    refine ⟨fun x => ?_, by simpa only [if_pos, key _ h] using hi r⟩
    obtain ⟨i, rfl⟩ := e.surjective x
    by_cases h' : i = r
    exacts [h' ▸ sub_eq_zero.1 h2, sub_eq_zero.1 (he i h')]

end TuraevViro.GluedTetrahedra
