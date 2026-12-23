/-
Lines at the discs dual to the edges of a tetrahedron.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualShape
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismSystem

/-!
# The front of a disc as a determinant

A vector on a dual line points to the front of the disc dual to the longest edge exactly when the
velocity of the line, a direction in the disc and the vector have a positive determinant.

## Main results

* `FurtherNotions.DualGraph.det3_pos_of_isInFront`: the determinant of a vector in front of a disc.
* `FurtherNotions.DualGraph.eq_of_face_eq`: a triangle has at most two tetrahedra.
* `FurtherNotions.DualGraph.sum_tetraDeriv`: barycentric coordinates change with total rate zero.
-/

open scoped Manifold ContDiff
open BordismB RibbonGraphB Set DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  FurtherTheory.Orbifold FieldTheoryResults.Orbifold

noncomputable section

namespace FurtherNotions.DualGraph

/-- The direction from `b` to the middle of `ac` in a face `a < b < c`. -/
theorem insertNth_eq (i : Fin 4) : i.insertNth (α := fun _ => ℝ) 0 ![1, -2, 1] =
    (![![0, 1, -2, 1], ![1, 0, -2, 1], ![1, -2, 0, 1], ![1, -2, 1, 0]] : Fin 4 → Fin 4 → ℝ) i := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

/-- A vector in front of a disc has a positive determinant with the velocity of the line and the
direction in the disc. -/
theorem det3_pos_of_isInFront {i : Fin 4} {δ n : Fin 4 → ℝ} (h : IsInFront i δ n) {e : ℝ}
    (hδ : 0 < e * (-1) ^ (i : ℕ) * δ i) (hsum : ∑ j, δ j = 0) :
    let r : Fin 4 → ℝ := i.insertNth (α := fun _ => ℝ) 0 ![1, -2, 1]
    0 < e * det3 (δ 1, δ 2, δ 3) (r 1, r 2, r 3) (n 1, n 2, n 3) := by
  obtain ⟨x, hx, y, z, rfl⟩ := h
  have h0 : δ 0 = -(δ 1 + δ 2 + δ 3) := by
    rw [Fin.sum_univ_four] at hsum
    linarith
  refine lt_of_lt_of_eq (mul_pos (mul_pos two_pos hx) hδ) ?_
  rw [insertNth_eq]
  fin_cases i <;> simp [det3, h0, Fin.succAbove, Fin.ext_iff] <;> ring

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}

/-- At a triangle there is at most one tetrahedron other than a given one. -/
theorem eq_of_face_eq {s p q : t.toTriangulation.Simplex 3}
    {i j l : Fin 4} (hp : p ≠ s) (hq : q ≠ s) (hj : p.face j = s.face i)
    (hl : q.face l = s.face i) : p = q := by
  have key : ∀ {p : t.toTriangulation.Simplex 3} {j : Fin 4}, p ≠ s → p.face j = s.face i →
      (orbifoldSystem t).mate ((orbifoldTet t).symm s, i.rev) =
        some ((orbifoldTet t).symm p, j.rev) := fun hp hj => by
    rw [mate_orbifoldSystem]
    simpa using ⟨hp, hj⟩
  have h := (key hp hj).symm.trans (key hq hl)
  simpa using congrArg (fun a => Option.map (fun b => orbifoldTet t b.1) a) h

/-- The coordinates of a tetrahedron change with total rate zero. -/
theorem sum_tetraDeriv (s : t.toTriangulation.Simplex 3) {x : W.carrier}
    (hx : x ∈ t.toTriangulation.simplex s.1) (v : TangentSpace (𝓡∂ (2 + 1)) x) :
    ∑ j, tetraDeriv t s x v j = 0 := by
  obtain ⟨h1, h2⟩ := coordDeriv_mem t.isOfClass s.2.1 (by rw [s.2.2]; simp) hx v
  rw [← h2, ← Finset.sum_subset (Finset.subset_univ s.1) fun a _ ha => h1 a ha]
  exact (Finset.sum_map _ s.vertex.toEmbedding _).symm.trans
    (congrArg (fun S => Finset.sum S _) (Finset.map_orderEmbOfFin_univ s.1 s.2.2))

end FurtherNotions.DualGraph
