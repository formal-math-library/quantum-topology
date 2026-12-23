/-
The numbers of arcs at the corners of a triangle are corner numbers.
-/
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FaceArcs
import Canon.Published2.Triangulation.CornerNumber

/-!
# The numbers of arcs at the corners

`Canon.cornerArcCount u n` is the number of arcs of a family `u` in a triangle that run between the
side `n` and the next one.  It is the official corner number
`Published2.Triangulation.cornerNumber` of the weights that count the ends of the arcs on the sides.
For the arcs of a diagram in the faces of an ideal triangulation the weights are the numbers of
points in which the diagram meets the edges.

## Main results

* `Published2.Links.IdealTriangulation.cornerArcCount_eq`: arcs in one triangle.
* `Published2.Links.IdealTriangulation.cornerArcCount_eq_crossingCount`: arcs of a diagram in a face
  of an ideal triangulation.
-/

open Canon Function Set

namespace Published2.Links.IdealTriangulation

/-- **The number of arcs at a corner is the corner number.**  For every finite family of arcs in a
triangle, each between two different sides, the number of arcs at the corner between the sides `n`
and `n + 1` is the official corner number of the weights that count the ends on the sides. -/
theorem cornerArcCount_eq {N : ℕ} {u : Fin N → ℝ → EuclideanPlane} (hu : ∀ i, IsFaceArc (u i))
    (n : Fin 3) : (cornerArcCount u n : ℚ) =
      Triangulation.cornerNumber (fun _ : Unit => id)
        (fun m => {p : Fin N × Bool | u p.1 (Skein.endTime p.2) ∈ stdTriangleSide m}.ncard) ()
        n := by
  classical
  have huniq : ∀ {z : EuclideanPlane} {k l : Fin 3}, z ∈ stdTriangleSide k →
      z ∈ stdTriangleSide l → k = l := fun hk hl => by_contra fun hne =>
      (disjoint_stdTriangleSide hne).notMem_of_mem_left hk hl
  choose k l hkl h0 h1 using fun i => (hu i).exists_sides
  have hk : ∀ i m, u i 0 ∈ stdTriangleSide m ↔ k i = m := fun i m =>
    ⟨fun h => huniq (h0 i) h, fun h => h ▸ h0 i⟩
  have hl : ∀ i m, u i 1 ∈ stdTriangleSide m ↔ l i = m := fun i m =>
    ⟨fun h => huniq (h1 i) h, fun h => h ▸ h1 i⟩
  have hends : ∀ m, ({p : Fin N × Bool | u p.1 (Skein.endTime p.2) ∈ stdTriangleSide m}.ncard : ℤ) =
      ∑ i, ((if k i = m then 1 else 0) + if l i = m then 1 else 0) := fun m => by
    rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, add_comm]
    simp only [Skein.endTime, cond_true, cond_false, hk, hl]
  have hcount : (cornerArcCount u n : ℤ) =
      ∑ i, if k i = n ∧ l i = n + 1 ∨ k i = n + 1 ∧ l i = n then 1 else 0 := by
    simp only [cornerArcCount, hk, hl]
    rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter]
    push_cast
    rfl
  have key : ∀ n k l : Fin 3, k ≠ l →
      (((if k = n then 1 else 0) + if l = n then 1 else 0) +
        ((if k = n + 1 then 1 else 0) + if l = n + 1 then 1 else 0) -
        ((if k = n + 2 then 1 else 0) + if l = n + 2 then 1 else 0) : ℤ) =
        2 * if k = n ∧ l = n + 1 ∨ k = n + 1 ∧ l = n then 1 else 0 := by decide
  rw [Triangulation.cornerNumber, id, id, id, hends, hends, hends, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => key n (k i) (l i) (hkl i),
    ← Finset.mul_sum, ← hcount]
  push_cast
  ring

variable {S : MarkedSurface} {T : Canon.IdealTriangulation S}

/-- **The arcs of a diagram in a face.**  If a diagram meets the face `f` of an ideal triangulation
in disjoint arcs, each between two different sides, then the number of these arcs at a corner of `f`
is the official corner number of the numbers of points in which the diagram meets the edges. -/
theorem cornerArcCount_eq_crossingCount {α : Skein.Tangle S.punctured} {f : Fin T.numFaces} {N : ℕ}
    {u : Fin N → ℝ → EuclideanPlane} (hu : ∀ i, IsFaceArc (u i))
    (hd : Pairwise (Disjoint on fun i => u i '' Icc 0 1))
    (hcov : stdTriangle ∩ T.face f ⁻¹' α.surfaceShadow = ⋃ i, u i '' Icc 0 1) (n : Fin 3) :
    (cornerArcCount u n : ℚ) =
      Triangulation.cornerNumber T.side (fun e => (T.crossingCount α e : ℤ)) f n := by
  have h := fun m => T.crossingCount_eq_cornerArcCount hu hd hcov m
  have h3 : n + 1 + 2 = n ∧ n + 2 + 2 = n + 1 := by revert n; decide
  simp only [Triangulation.cornerNumber, h, h3.1, h3.2]
  push_cast
  ring

end Published2.Links.IdealTriangulation
