/-
The triangles of a combinatorial sphere.
-/
import Canon.Lemmas.Geometry.CirclePattern.Euler
import Canon.Lemmas.Geometry.CirclePattern.Sphere

/-!
# The triangulation given by a combinatorial sphere

The faces of a combinatorial sphere without repeated edges, as triples of vertices, form a
triangulation of the sphere in the sense of `CirclePattern.IsSphereTriangulation`, and every edge
of that triangulation is a dart.

## Main results

* `CirclePattern.Sphere.isSphereTriangulation`.
* `CirclePattern.Sphere.mem_edgeSet`.
-/

namespace CirclePattern

namespace Sphere

variable {V F : Type*} [Fintype V] [Fintype F] (S : Sphere V F)

/-- The corners of a face as a triple. -/
def triangle (f : F) : V × V × V := (S.corner f 0, S.corner f 1, S.corner f 2)

/-- The two faces at a dart are different. -/
theorem face_mate_ne (d : F × Fin 3) : (S.mate d).1 ≠ d.1 := fun h => by
  obtain ⟨f, i⟩ := d
  have h1 : S.corner f (S.mate (f, i)).2 = S.corner f (i + 1) := by
    simpa only [h] using S.corner_mate (f, i)
  have h2 : S.corner f ((S.mate (f, i)).2 + 1) = S.corner f i := by
    have := S.head_mate (f, i)
    simpa only [head, tail, h] using this
  have e1 := S.corner_injective f h1
  have e2 := S.corner_injective f h2
  rw [e1] at e2
  revert e2
  fin_cases i <;> decide

variable [DecidableEq V]

/-- The triangles of the sphere. -/
def triangles : Finset (V × V × V) := Finset.univ.image S.triangle

/-- The vertices of a face. -/
theorem mem_vertices_triangle {f : F} {v : V} :
    v ∈ vertices (S.triangle f) ↔ ∃ i, S.corner f i = v := by
  simp only [vertices, triangle, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, eq_comm (a := v)]
  rfl

/-- The sides of a face are its darts. -/
theorem mem_sides_triangle {f : F} {e : Sym2 V} :
    e ∈ sides (S.triangle f) ↔ ∃ i : Fin 3, s(S.tail (f, i), S.head (f, i)) = e := by
  have h : s(S.corner f 0, S.corner f 2) = s(S.corner f 2, S.corner f 0) := Sym2.eq_swap
  simp only [sides, triangle, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, eq_comm (a := e), h]
  rfl

variable (hsimple : Function.Injective fun d => (S.tail d, S.head d))
include hsimple

omit [DecidableEq V] in
/-- Different faces are different triples. -/
theorem triangle_injective : Function.Injective S.triangle := fun f g h => by
  simp only [triangle, Prod.mk.injEq] at h
  exact congrArg Prod.fst (hsimple (a₁ := (f, 0)) (a₂ := (g, 0)) (Prod.ext h.1 h.2.1))

omit [DecidableEq V] in
/-- Darts with the same ends are equal or reverse to each other. -/
theorem eq_or_eq_mate {d e : F × Fin 3} (h : s(S.tail d, S.head d) = s(S.tail e, S.head e)) :
    d = e ∨ d = S.mate e := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (hsimple (Prod.ext h1 h2))
  · exact Or.inr (hsimple (Prod.ext (h1.trans (S.tail_mate e).symm) (h2.trans (S.head_mate e).symm)))

/-- The faces of a sphere without repeated edges triangulate the sphere. -/
theorem isSphereTriangulation : IsSphereTriangulation S.triangles where
  distinct t ht := by
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨?_, ?_, ?_⟩ <;> exact fun h => absurd (S.corner_injective f h) (by decide)
  card_side t ht e he := by
    classical
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨i, rfl⟩ := S.mem_sides_triangle.1 he
    rw [Finset.card_eq_two]
    refine ⟨S.triangle f, S.triangle (S.mate (f, i)).1,
      fun h => S.face_mate_ne (f, i) (S.triangle_injective hsimple h).symm, ?_⟩
    ext s
    simp only [triangles, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨g, rfl⟩, hg⟩
      obtain ⟨j, hj⟩ := S.mem_sides_triangle.1 hg
      rcases S.eq_or_eq_mate hsimple hj with h | h
      · exact Or.inl (congrArg S.triangle (congrArg Prod.fst h))
      · exact Or.inr (congrArg S.triangle (congrArg Prod.fst h))
    · rintro (rfl | rfl)
      · exact ⟨⟨f, rfl⟩, he⟩
      · refine ⟨⟨_, rfl⟩, S.mem_sides_triangle.2 ⟨(S.mate (f, i)).2, ?_⟩⟩
        rw [Prod.mk.eta, S.tail_mate, S.head_mate, Sym2.eq_swap]
  eq_of_closed R hR hne hclosed := by
    have key : ∀ d, (S.triangle (S.mate d).1 ∈ R) = (S.triangle d.1 ∈ R) := fun d => propext <| by
      have hmem : ∀ g, S.triangle g ∈ S.triangles := fun g =>
        Finset.mem_image_of_mem _ (Finset.mem_univ g)
      have h1 : s(S.tail d, S.head d) ∈ sides (S.triangle d.1) :=
        S.mem_sides_triangle.2 ⟨d.2, rfl⟩
      have h2 : s(S.tail d, S.head d) ∈ sides (S.triangle (S.mate d).1) :=
        S.mem_sides_triangle.2 ⟨(S.mate d).2, by
          rw [Prod.mk.eta, S.tail_mate, S.head_mate, Sym2.eq_swap]⟩
      exact ⟨fun h => hclosed _ h _ (hmem _) _ h2 h1, fun h => hclosed _ h _ (hmem _) _ h1 h2⟩
    obtain ⟨t, ht⟩ := hne
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 (hR ht)
    refine Finset.Subset.antisymm hR fun s hs => ?_
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hs
    exact (S.eq_of_forall_mate (fun g => S.triangle g ∈ R) key f g) ▸ ht
  exists_mem v := by
    obtain ⟨⟨f, i⟩, hd⟩ := S.exists_corner v
    exact ⟨S.triangle f, Finset.mem_image_of_mem _ (Finset.mem_univ f),
      S.mem_vertices_triangle.2 ⟨i, hd⟩⟩
  euler := by
    rw [triangles, Finset.card_image_of_injective _ (S.triangle_injective hsimple),
      Finset.card_univ, S.euler]

omit hsimple in
/-- The edges of the triangulation are the pairs of ends of darts. -/
theorem mem_edgeSet {u v : V} :
    s(u, v) ∈ edgeSet S.triangles ↔ ∃ d, S.tail d = u ∧ S.head d = v := by
  simp only [edgeSet, triangles, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    exists_exists_eq_and, mem_sides_triangle, Sym2.eq_iff]
  constructor
  · rintro ⟨f, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨(f, i), h1, h2⟩
    · exact ⟨S.mate (f, i), (S.tail_mate _).trans h2, (S.head_mate _).trans h1⟩
  · rintro ⟨⟨f, i⟩, h1, h2⟩
    exact ⟨f, i, Or.inl ⟨h1, h2⟩⟩

end Sphere

end CirclePattern
