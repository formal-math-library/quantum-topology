/-
The closed triangle with its three corners marked.
-/
import Canon.Lemmas.Links2.IdealTriangulation.Points

/-!
# The closed triangle with its three corners marked

The closed triangle, a disc with three marked points on its boundary, triangulated by itself.
-/

open Surface Set

namespace Published2.IdealTriangulation

/-- The closed triangle with its three corners marked, triangulated by itself. -/
noncomputable def triangle : PuncturedIdealTriangulation (stdSimplex ℝ (Fin 3))
    (range triangleCorner) Unit (Fin 3) :=
  .ofFaceMaps (fun _ k => k) (fun k => ⟨(), k, rfl⟩)
    (fun p q _ h _ => Or.inl (Prod.ext rfl h)) (fun _ x => x) (fun _ => continuous_id)
    (fun x => ⟨(), x, rfl⟩)
    (fun _ _ ⟨_, _, hne, h, _⟩ => (hne (Prod.ext rfl h)).elim)
    (fun p q h => by
      obtain ⟨⟨⟩, x⟩ := p
      obtain ⟨⟨⟩, y⟩ := q
      obtain rfl : x = y := h
      exact Relation.EqvGen.refl _)
    (by
      ext x
      simp)

/-- The characteristic map of the one face of the triangle is the identity. -/
@[simp]
theorem faceMap_triangle (f : Unit) (x : stdSimplex ℝ (Fin 3)) : triangle.faceMap f x = x :=
  rfl

/-- The one face of the triangle has the side `k` on the edge `k`. -/
@[simp]
theorem side_triangle (f : Unit) (k : Fin 3) : triangle.side f k = k :=
  rfl

/-- The midpoint of the side `k` of the triangle. -/
noncomputable def midpoint (k : Fin 3) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => if i = k + 2 then 0 else 1 / 2, fun i => by dsimp only; split_ifs <;> norm_num, by
    fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num⟩

/-- The coordinates of the midpoint of a side. -/
theorem midpoint_apply (k i : Fin 3) : midpoint k i = if i = k + 2 then 0 else 1 / 2 :=
  rfl

end Published2.IdealTriangulation
