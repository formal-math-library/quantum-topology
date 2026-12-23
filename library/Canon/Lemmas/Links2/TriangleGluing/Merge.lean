import Canon.Published2.TriangleGluing.Merge
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# The vertices after the 3-1 move

* `sideBefore_partner`, `vertexBefore_vertexMap`: the sides that remain are glued as before.
* `CanMerge.vertexEquiv`: the vertices before the move are those after it and the removed one.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} {g : TriangleGluing τ} {t : Fin 3 → τ} {e : Fin 3 → Equiv.Perm (Fin 3)}

/-- The partner of a side after the move is its partner before the move. -/
theorem sideBefore_partner (h : g.CanMerge t e) (s : Option {x // x ∉ Set.range t} × Fin 3) :
    sideBefore t e ((merge h).partner s) = g.partner (sideBefore t e s) :=
  Function.invFun_eq (exists_sideBefore h.injective h.partner_eq s)

/-- The ends of a side after the move are glued as before the move. -/
theorem vertexBefore_vertexMap (h : g.CanMerge t e) (s : Option {x // x ∉ Set.range t} × Fin 3)
    (a : Fin 3) : vertexBefore t e ((merge h).partner s) ((merge h).vertexMap s a) =
      g.vertexMap (sideBefore t e s) (vertexBefore t e s a) :=
  Equiv.apply_symm_apply _ _

/-- Along the segment from the inner point to the third vertex, the parts `t k` and `t l` are glued
by the identity of the segment. -/
theorem CanMerge.vertexMap_apply (h : g.CanMerge t e) {k l : Fin 3} (hkl : k ≠ l) (a : Fin 3) :
    g.vertexMap (t k, e k l) (e k a) = e l (Equiv.swap k l a) := by
  have key : ∀ π ρ : Equiv.Perm (Fin 3), ∀ k l, k ≠ l → π k = ρ k → π l = ρ l → π = ρ := by decide
  refine congrArg (· a) (key (g.vertexMap (t k, e k l) * e k) (e l * Equiv.swap k l) k l hkl ?_ ?_)
  · simpa using h.vertexMap_eq k l hkl
  · simpa [h.partner_eq k l hkl] using g.vertexMap_self (t k, e k l)

/-- The old corner at the vertex `a` of a new triangle `x` does not depend, as a vertex of the
surface, on the side that leads to it. -/
theorem CanMerge.vertexAt_before (h : g.CanMerge t e) (x : Option {x // x ∉ Set.range t})
    {a i j : Fin 3} (hi : i ≠ a) (hj : j ≠ a) :
    g.vertexAt ((sideBefore t e (x, i)).1, vertexBefore t e (x, i) a) =
      g.vertexAt ((sideBefore t e (x, j)).1, vertexBefore t e (x, j) a) := by
  obtain _ | x := x
  · obtain rfl | hij := eq_or_ne i j
    · rfl
    refine Quot.sound ⟨e i j, fun h => hj ((e i).injective h), ?_⟩
    change (t j, e j a) = ((g.partner (t i, e i j)).1, g.vertexMap (t i, e i j) (e i a))
    rw [h.partner_eq i j hij, h.vertexMap_apply hij, Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
  · rfl

/-- The ends of the partner of a side are different from the vertex opposite the partner. -/
theorem partner_snd_ne (g : TriangleGluing τ) {s : τ × Fin 3} {a : Fin 3} (h : s.2 ≠ a) :
    (g.partner s).2 ≠ g.vertexMap s a := fun h' =>
  h ((g.vertexMap s).injective ((g.vertexMap_self s).trans h'))

/-- The vertex of the old surface that is the vertex of the new one at a corner. -/
def CanMerge.vertexMk (h : g.CanMerge t e) : (merge h).Vertex → g.Vertex :=
  Quot.lift (fun c => g.vertexAt ((sideBefore t e (c.1, c.2 + 1)).1,
    vertexBefore t e (c.1, c.2 + 1) c.2)) (by
    rintro ⟨x, a⟩ _ ⟨i, hi, rfl⟩
    have hne (b : Fin 3) : b + 1 ≠ b := by simp
    refine (h.vertexAt_before x (hne a) hi).trans (.trans (Quot.sound ?_)
      (h.vertexAt_before _ (partner_snd_ne (s := (x, i)) _ hi) (hne _)))
    exact ⟨(sideBefore t e (x, i)).2, fun h' => hi ((vertexBefore t e (x, i)).injective h'),
      Prod.ext (congrArg (·.1) (sideBefore_partner h (x, i)) :)
        (vertexBefore_vertexMap h (x, i) a)⟩)

/-- The vertex of the old surface at a corner, found from any side that ends there. -/
theorem CanMerge.vertexMk_vertexAt (h : g.CanMerge t e) (x : Option {x // x ∉ Set.range t})
    {a i : Fin 3} (hi : i ≠ a) : h.vertexMk ((merge h).vertexAt (x, a)) =
      g.vertexAt ((sideBefore t e (x, i)).1, vertexBefore t e (x, i) a) :=
  h.vertexAt_before x (by simp) hi

open Classical in
/-- The vertex of the new surface at a corner of the old triangles, and `none` at the vertex that
the move removes. -/
noncomputable def CanMerge.newVertexAt (h : g.CanMerge t e) (c : τ × Fin 3) :
    Option (merge h).Vertex :=
  if hc : ∃ k, t k = c.1 then
    if (e hc.choose).symm c.2 = hc.choose then none
    else some ((merge h).vertexAt (none, (e hc.choose).symm c.2))
  else some ((merge h).vertexAt (some ⟨c.1, hc⟩, c.2))

theorem CanMerge.newVertexAt_part (h : g.CanMerge t e) (k a : Fin 3) :
    h.newVertexAt (t k, e k a) = if a = k then none else some ((merge h).vertexAt (none, a)) := by
  have hc : ∃ l, t l = t k := ⟨k, rfl⟩
  have hk : hc.choose = k := h.injective hc.choose_spec
  rw [newVertexAt, dif_pos hc, hk, Equiv.symm_apply_apply]

theorem CanMerge.newVertexAt_before (h : g.CanMerge t e) (x : Option {x // x ∉ Set.range t})
    {a i : Fin 3} (hi : i ≠ a) :
    h.newVertexAt ((sideBefore t e (x, i)).1, vertexBefore t e (x, i) a) =
      some ((merge h).vertexAt (x, a)) := by
  obtain _ | x := x
  · exact (h.newVertexAt_part i a).trans (if_neg hi.symm)
  · exact dif_neg x.2

theorem CanMerge.newVertexAt_eq (h : g.CanMerge t e) {c d : τ × Fin 3} (hcd : g.CornerGlued c d) :
    h.newVertexAt c = h.newVertexAt d := by
  obtain ⟨x, a⟩ := c
  obtain ⟨i, hi, rfl⟩ := hcd
  obtain ⟨⟨y, j⟩, hs⟩ | ⟨k, l, hkl, hs⟩ := exists_sideBefore_eq_or (t := t) (e := e) (x, i)
  · obtain ⟨b, rfl⟩ := (vertexBefore t e (y, j)).surjective a
    obtain rfl : _ = x := congrArg Prod.fst hs
    obtain rfl : _ = i := congrArg Prod.snd hs
    have hj : j ≠ b := fun hj => hi (congrArg (vertexBefore t e (y, j)) hj)
    refine (h.newVertexAt_before y hj).trans (.trans (congrArg some (Quot.sound ⟨j, hj, rfl⟩)) ?_)
    rw [← vertexAt, ← h.newVertexAt_before _ (partner_snd_ne (s := (y, j)) _ hj)]
    exact congrArg h.newVertexAt (Prod.ext (congrArg (·.1) (sideBefore_partner h (y, j)) :)
      (vertexBefore_vertexMap h (y, j) b))
  · obtain rfl : x = t k := congrArg Prod.fst hs
    obtain rfl : i = e k l := congrArg Prod.snd hs
    obtain ⟨b, rfl⟩ := (e k).surjective a
    have hb : b ≠ l := fun hb => hi (congrArg _ hb.symm)
    rw [h.partner_eq k l hkl, h.vertexMap_apply hkl, newVertexAt_part, newVertexAt_part]
    obtain rfl | hk := eq_or_ne b k
    · rw [if_pos rfl, Equiv.swap_apply_left, if_pos rfl]
    · rw [Equiv.swap_apply_of_ne_of_ne hk hb, if_neg hk, if_neg hb]

/-- The three corners of the parts at the inner point form one vertex. -/
theorem CanMerge.vertexAt_centre (h : g.CanMerge t e) (k l : Fin 3) :
    g.vertexAt (t k, e k k) = g.vertexAt (t l, e l l) := by
  obtain rfl | hkl := eq_or_ne k l
  · rfl
  refine Quot.sound ⟨e k l, fun h => hkl ((e k).injective h).symm, ?_⟩
  change (t l, e l l) = ((g.partner (t k, e k l)).1, g.vertexMap (t k, e k l) (e k k))
  rw [h.partner_eq k l hkl, h.vertexMap_eq k l hkl]

/-- **The vertices before the 3-1 move** are those after the move and the removed vertex. -/
noncomputable def CanMerge.vertexEquiv (h : g.CanMerge t e) :
    Option (merge h).Vertex ≃ g.Vertex where
  toFun v := v.elim (g.vertexAt (t 0, e 0 0)) h.vertexMk
  invFun := Quot.lift h.newVertexAt fun _ _ => h.newVertexAt_eq
  left_inv v := by
    obtain _ | ⟨x, a⟩ := v
    · exact h.newVertexAt_part 0 0
    · exact h.newVertexAt_before x (by simp)
  right_inv v := by
    obtain ⟨x, a⟩ := v
    by_cases hx : x ∈ Set.range t
    · obtain ⟨k, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := (e k).surjective a
      change (h.newVertexAt (t k, e k b)).elim _ _ = _
      rw [h.newVertexAt_part]
      split_ifs with hb
      · exact hb ▸ h.vertexAt_centre 0 b
      · exact h.vertexMk_vertexAt none (Ne.symm hb)
    · have h1 := h.newVertexAt_before (some ⟨x, hx⟩) (a := a) (i := a + 1) (by simp)
      exact congrArg
        (fun v : Option (merge h).Vertex => v.elim (g.vertexAt (t 0, e 0 0)) h.vertexMk) h1

end Published2.TriangleGluing
