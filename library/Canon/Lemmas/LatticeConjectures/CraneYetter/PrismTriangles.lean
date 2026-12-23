/-
The triangles of the prism over a triangulation.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismCount

/-!
# The triangles of the prism over a triangulation

Over a triangle `a < b < c` of `T` the prism has four triangles, `a⁰b⁰c⁰`, `a⁰b⁰c¹`, `a⁰b¹c¹` and
`a¹b¹c¹`, and over an edge `a < b` two, `a⁰b⁰b¹` and `a⁰a¹b¹`.  In the Crane–Yetter state sum of
the prism the first and last carry the states of the two ends, the middle two the partial lifts of
a dual edge, and the two over an edge the loops of the two plaquette projectors of that edge.

## Main results

* `LatticeConjectures.prismTriangle`, `LatticeConjectures.prismTriangle_surjective`: the triangles
  of the prism.
-/

open PreAbstractSimplicialComplex TriangulationB

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- A set of vertices of the prism over a face of `T` with every bottom vertex at most every top
vertex is a face of the prism. -/
theorem mem_prismFaces_of {s : Finset (Fin (T.numVertices + T.numVertices))}
    {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces)
    (him : s.image (prismProj T.numVertices) = t)
    (hord : ∀ x ∈ s, ∀ y ∈ s, (x : ℕ) < T.numVertices → T.numVertices ≤ (y : ℕ) →
      prismProj T.numVertices x ≤ prismProj T.numVertices y) : s ∈ T.prismFaces := by
  refine ⟨him ▸ ht, fun a b ha hb => ?_⟩
  have h := hord _ hb _ ha b.isLt (Nat.le_add_right _ _)
  rwa [prismProj_castAdd, prismProj_natAdd] at h

/-- The vertices of a triangle of the prism with a given index. -/
def prismTriangleVerts :
    T.complex.toPreAbstractSimplicialComplex.OrdTriangle × Fin 4 ⊕
      T.complex.toPreAbstractSimplicialComplex.OrdEdge × Bool →
      Fin (T.numVertices + T.numVertices) × Fin (T.numVertices + T.numVertices) ×
        Fin (T.numVertices + T.numVertices)
  | .inl (t, j) => ![(Fin.natAdd _ t.1.1, Fin.natAdd _ t.1.2.1, Fin.natAdd _ t.1.2.2),
      (Fin.castAdd _ t.1.1, Fin.natAdd _ t.1.2.1, Fin.natAdd _ t.1.2.2),
      (Fin.castAdd _ t.1.1, Fin.castAdd _ t.1.2.1, Fin.natAdd _ t.1.2.2),
      (Fin.castAdd _ t.1.1, Fin.castAdd _ t.1.2.1, Fin.castAdd _ t.1.2.2)] j
  | .inr (e, false) => (Fin.castAdd _ e.1.1, Fin.natAdd _ e.1.1, Fin.natAdd _ e.1.2)
  | .inr (e, true) => (Fin.castAdd _ e.1.1, Fin.castAdd _ e.1.2, Fin.natAdd _ e.1.2)

/-- Three increasing vertices of the prism over a face of `T` span a triangle of the prism when no
top copy lies below a bottom copy. -/
theorem triple_spec {x y z : Fin (T.numVertices + T.numVertices)} {t : Finset (Fin T.numVertices)}
    (ht : t ∈ T.faces) (hxy : x < y) (hyz : y < z)
    (him : ({prismProj T.numVertices x, prismProj T.numVertices y, prismProj T.numVertices z} :
      Finset _) = t)
    (hp1 : prismProj T.numVertices x ≤ prismProj T.numVertices y)
    (hp2 : prismProj T.numVertices y ≤ prismProj T.numVertices z) :
    x < y ∧ y < z ∧ ({x, y, z} : Finset _) ∈ T.prismFaces := by
  refine ⟨hxy, hyz, mem_prismFaces_of T ht ?_ ?_⟩
  · rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, him]
  · intro u hu v hv hun hvn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have h1 : (x : ℕ) < y := hxy
    have h2 : (y : ℕ) < z := hyz
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      omega

/-- These vertices are increasing and span a simplex of the prism. -/
theorem prismTriangleVerts_spec (p) :
    (prismTriangleVerts T p).1 < (prismTriangleVerts T p).2.1 ∧
      (prismTriangleVerts T p).2.1 < (prismTriangleVerts T p).2.2 ∧
      ({(prismTriangleVerts T p).1, (prismTriangleVerts T p).2.1,
        (prismTriangleVerts T p).2.2} : Finset _) ∈ T.prismFaces := by
  have hl := castAdd_lt_natAdd (n := T.numVertices)
  have hc : ∀ {x y : Fin T.numVertices}, x < y →
      Fin.castAdd T.numVertices x < Fin.castAdd T.numVertices y := fun h => h
  have hn : ∀ {x y : Fin T.numVertices}, x < y →
      Fin.natAdd T.numVertices x < Fin.natAdd T.numVertices y := fun h => Nat.add_lt_add_left h _
  obtain ⟨⟨⟨a, b, c⟩, hab, hbc, h⟩, j⟩ | ⟨⟨⟨a, b⟩, hab, h⟩, j⟩ := p
  · fin_cases j <;>
      refine triple_spec T h ?_ ?_ ?_ ?_ ?_ <;>
      first
        | exact hc hab | exact hn hab | exact hc hbc | exact hn hbc | exact hl _ _
        | (simp [prismTriangleVerts, prismProj_castAdd, prismProj_natAdd,
              -Fin.natAdd_eq_addNat]; done)
        | simpa [prismTriangleVerts, prismProj_castAdd, prismProj_natAdd,
              -Fin.natAdd_eq_addNat] using hab.le
        | simpa [prismTriangleVerts, prismProj_castAdd, prismProj_natAdd,
              -Fin.natAdd_eq_addNat] using hbc.le
  · cases j <;>
      refine triple_spec T h ?_ ?_ ?_ ?_ ?_ <;>
      first
        | exact hc hab | exact hn hab | exact hl _ _
        | (simp [prismTriangleVerts, prismProj_castAdd, prismProj_natAdd,
              -Fin.natAdd_eq_addNat]; done)
        | simpa [prismTriangleVerts, prismProj_castAdd, prismProj_natAdd,
              -Fin.natAdd_eq_addNat] using hab.le

/-- The triangle of the prism with a given index. -/
def prismTriangle (p : T.complex.toPreAbstractSimplicialComplex.OrdTriangle × Fin 4 ⊕
      T.complex.toPreAbstractSimplicialComplex.OrdEdge × Bool) :
    T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  ⟨prismTriangleVerts T p, prismTriangleVerts_spec T p⟩

/-- Different indices give different triangles of the prism. -/
theorem prismTriangleVerts_injective : Function.Injective (prismTriangleVerts T) := by
  rintro (⟨⟨⟨a, b, c⟩, hab, hbc, h⟩, i⟩ | ⟨⟨⟨a, b⟩, hab, h⟩, i⟩)
    (⟨⟨⟨a', b', c'⟩, hab', hbc', h'⟩, j⟩ | ⟨⟨⟨a', b'⟩, hab', h'⟩, j⟩) heq <;>
    have ha := a.isLt <;> have hb := b.isLt <;> have ha' := a'.isLt <;> have hb' := b'.isLt <;>
    (try have hc := c.isLt) <;> (try have hc' := c'.isLt) <;>
    have hab1 : (a : ℕ) < b := hab <;> have hab2 : (a' : ℕ) < b' := hab' <;>
    (try have hbc1 : (b : ℕ) < c := hbc) <;> (try have hbc2 : (b' : ℕ) < c' := hbc') <;>
    fin_cases i <;> fin_cases j <;>
    simp [prismTriangleVerts, Prod.ext_iff, Fin.ext_iff] at heq <;>
    first
    | omega
    | (obtain rfl : a = a' := Fin.ext (by omega)
       obtain rfl : b = b' := Fin.ext (by omega)
       first | rfl | (obtain rfl : c = c' := Fin.ext (by omega); rfl))

/-- Every triangle of the prism is one of them. -/
theorem prismTriangle_surjective : Function.Surjective (prismTriangle T) := by
  rintro ⟨⟨x, y, z⟩, hxy, hyz, hm⟩
  suffices h : ∀ {x y z : Fin (T.numVertices + T.numVertices)}, x < y → y < z →
      ({x, y, z} : Finset _) ∈ T.prismFaces → ∃ p, prismTriangleVerts T p = (x, y, z) by
    obtain ⟨p, hp⟩ := h hxy hyz hm
    exact ⟨p, Subtype.ext hp⟩
  intro x y z hxy hyz hm
  obtain ⟨himg, hord⟩ := hm
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton] at himg
  have hc : ∀ {a b : Fin T.numVertices},
      Fin.castAdd T.numVertices a < Fin.castAdd T.numVertices b ↔ a < b := Iff.rfl
  have hn : ∀ {a b : Fin T.numVertices},
      Fin.natAdd T.numVertices a < Fin.natAdd T.numVertices b ↔ a < b :=
    fun {a b} => Nat.add_lt_add_iff_left
  induction x using Fin.addCases with
  | left a =>
    induction y using Fin.addCases with
    | left b =>
      induction z using Fin.addCases with
      | left c =>
        rw [prismProj_castAdd, prismProj_castAdd, prismProj_castAdd] at himg
        exact ⟨.inl (⟨(a, b, c), hc.1 hxy, hc.1 hyz, himg⟩, 3), rfl⟩
      | right c =>
        rw [prismProj_castAdd, prismProj_castAdd, prismProj_natAdd] at himg
        have hbc : b ≤ c := hord c b (by simp) (by simp)
        rcases hbc.lt_or_eq with h | h
        · exact ⟨.inl (⟨(a, b, c), hc.1 hxy, h, himg⟩, 2), rfl⟩
        · subst h
          rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at himg
          exact ⟨.inr (⟨(a, b), hc.1 hxy, himg⟩, true), rfl⟩
    | right b =>
      induction z using Fin.addCases with
      | left c => exact absurd hyz (castAdd_lt_natAdd c b).not_gt
      | right c =>
        rw [prismProj_castAdd, prismProj_natAdd, prismProj_natAdd] at himg
        have hab : a ≤ b := hord b a (by simp) (by simp)
        rcases hab.lt_or_eq with h | h
        · exact ⟨.inl (⟨(a, b, c), h, hn.1 hyz, himg⟩, 1), rfl⟩
        · subst h
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at himg
          exact ⟨.inr (⟨(a, c), hn.1 hyz, himg⟩, false), rfl⟩
  | right a =>
    induction y using Fin.addCases with
    | left b => exact absurd hxy (castAdd_lt_natAdd b a).not_gt
    | right b =>
      induction z using Fin.addCases with
      | left c => exact absurd hyz (castAdd_lt_natAdd c b).not_gt
      | right c =>
        rw [prismProj_natAdd, prismProj_natAdd, prismProj_natAdd] at himg
        exact ⟨.inl (⟨(a, b, c), hn.1 hxy, hn.1 hyz, himg⟩, 0), rfl⟩

end LatticeConjectures
