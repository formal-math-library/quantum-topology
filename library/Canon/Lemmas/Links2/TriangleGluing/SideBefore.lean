import Canon.Published2.TriangleGluing.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Operations

/-!
# Three triangles replaced by one

The triangles `t 0`, `t 1`, `t 2` among the triangles `τ` are replaced by one triangle, called
`none`, whose side `k` comes from a side of `t k`.

* `sideBefore`: the old side that is a given side of the new triangles.
* `vertexBefore`: the vertices of a new triangle, seen in the old triangle at one of its sides.
* `exists_sideBefore`: if the other sides of the three triangles are glued to each other, then the
  sides that remain are glued among themselves.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} (t : Fin 3 → τ) (e : Fin 3 → Equiv.Perm (Fin 3))

/-- The bijection from the vertices of the new triangle with the side `s` to the vertices of the old
triangle with this side: `e k` for the side `k` of the triangle `none`, and the identity for the
triangles that stay. -/
def vertexBefore (s : Option {x // x ∉ Set.range t} × Fin 3) : Equiv.Perm (Fin 3) :=
  s.1.elim (e s.2) fun _ => 1

/-- The side of the old triangles that is the side `s` of the new ones: for the side `k` of the
triangle `none` it is a side of `t k`. -/
def sideBefore (s : Option {x // x ∉ Set.range t} × Fin 3) : τ × Fin 3 :=
  (s.1.elim (t s.2) Subtype.val, vertexBefore t e s s.2)

variable {t e}

/-- Different new sides come from different old sides. -/
theorem sideBefore_injective (ht : Function.Injective t) : Function.Injective (sideBefore t e) := by
  rintro ⟨_ | ⟨x, hx⟩, i⟩ ⟨_ | ⟨y, hy⟩, j⟩ hij
  · exact congrArg (Prod.mk none) (ht (congrArg Prod.fst hij))
  · exact (hy ⟨i, congrArg Prod.fst hij⟩).elim
  · exact (hx ⟨j, (congrArg Prod.fst hij).symm⟩).elim
  · obtain rfl : x = y := congrArg Prod.fst hij
    obtain rfl : i = j := congrArg Prod.snd hij
    rfl

/-- An old side is a new side, or it is one of the sides `e k l` of `t k`, `l ≠ k`. -/
theorem exists_sideBefore_eq_or (s : τ × Fin 3) :
    (∃ s', sideBefore t e s' = s) ∨ ∃ k l, k ≠ l ∧ s = (t k, e k l) := by
  by_cases hs : s.1 ∈ Set.range t
  · obtain ⟨k, hk⟩ := hs
    obtain ⟨l, hl⟩ := (e k).surjective s.2
    by_cases hkl : k = l
    · exact .inl ⟨(none, k), Prod.ext hk (hkl ▸ hl)⟩
    · exact .inr ⟨k, l, hkl, Prod.ext hk.symm hl.symm⟩
  · exact .inl ⟨(some ⟨_, hs⟩, s.2), rfl⟩

/-- If the sides `e k l` and `e l k` of `t k` and `t l` are glued to each other, then the new sides
are glued among themselves. -/
theorem exists_sideBefore {g : TriangleGluing τ} (ht : Function.Injective t)
    (he : ∀ k l, k ≠ l → g.partner (t k, e k l) = (t l, e l k))
    (s : Option {x // x ∉ Set.range t} × Fin 3) :
    ∃ s', sideBefore t e s' = g.partner (sideBefore t e s) := by
  obtain h | ⟨k, l, hkl, h⟩ :=
    exists_sideBefore_eq_or (t := t) (e := e) (g.partner (sideBefore t e s))
  · exact h
  · have h1 : sideBefore t e s = (t l, e l k) := by rw [← he k l hkl, ← h, g.partner_partner]
    obtain ⟨_ | x, i⟩ := s
    · obtain rfl : i = l := ht (congrArg Prod.fst h1)
      exact (hkl ((e i).injective (congrArg Prod.snd h1)).symm).elim
    · exact (x.2 ⟨l, (congrArg Prod.fst h1).symm⟩).elim

end Published2.TriangleGluing
