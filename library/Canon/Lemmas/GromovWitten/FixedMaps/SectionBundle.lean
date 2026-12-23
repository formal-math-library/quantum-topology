/-
The bundles of the sections of pulled back line bundles over the spaces of fixed stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DefBundle
import Canon.Lemmas.GromovWitten.FixedMaps.LineAction

/-!
# Sections of pulled back line bundles

The fixed stable maps with a numbered graph are given by the curves at its vertices.  Let `f` be
such a map from a curve `C`.  A section of the pull back of the line bundle `O(l)` is given by its
values at the vertices and by its inner coefficients on the covers.  We write `t` for the weight of
the torus on the tangent line of the sphere at `0`, and `w` for that on the fibre of `O(l)` there.

## Main definitions

* `GromovWitten.FixedMaps.sectionBundle`: the bundle of the spaces `H⁰(C, f^*O(l))`.
* `GromovWitten.FixedMaps.tangentObstruction`: the bundle of the spaces `H¹(C, f^*O(2))`.
* `GromovWitten.FixedMaps.markBundle`: the tangent lines of `C` at a marked point.
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

/-- The curve at a vertex is stable. -/
theorem two_lt_numPoints (v : Fin a ⊕ Fin b) : 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ m v := by
  rw [numPoints]
  split_ifs with hv
  · omega
  · exact not_le.1 hv

/-- The vertices that are curves. -/
abbrev CurveVertex : Type :=
  {v : Fin a ⊕ Fin b // ¬ IsPoint Γ m v}

/-- The **bundle of the sections `H⁰(C, f^*O(l))`**, if `l` is positive or the maps are constant:
the values at the vertices and the coefficients of `z ^ r` on a cover of degree `d`, for
`0 < r < l d`.  For `l < 0` there are no sections on a cover. -/
def sectionBundle (t w : ℂ) (l : ℤ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .sum (.pi fun v => .line v (frameWeight t w l v.isRight))
    (.pi fun k => .pi fun r : Finset.Ioo (0 : ℤ) (l * Γ.degree k) =>
      .line (.inl (Γ.ends k).1) (w - (r : ℤ) * (t / (Γ.degree k : ℕ))))

/-- The **bundle of the spaces `H¹(C, f^*O(2))`**, for the tangent bundle `O(2)` of the sphere: the
spaces `H¹(C_v, 𝒪)` of the curves at the vertices, with the weights of the tangent lines. -/
def tangentObstruction (t : ℂ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .pi fun v : CurveVertex Γ m => .single v.1 (hodgeBundle _ _).dual (frameWeight t t 2 v.1.isRight)

/-- The place of an end of a cover or a marked point among those at its vertex. -/
def place (y : Fin e × Bool ⊕ Fin (h + n)) : ℕ :=
  (exists_getElem?_slots (Γ := Γ) (m := m) y).choose

theorem place_lt {y : Fin e × Bool ⊕ Fin (h + n)} (hy : ¬ IsPoint Γ m (slotVertex Γ m y)) :
    place Γ m y < numPoints Γ m (slotVertex Γ m y) := by
  rw [numPoints, if_neg hy]
  exact (exists_getElem?_slots (Γ := Γ) (m := m) y).choose_spec.1

theorem place_eq {v : Fin a ⊕ Fin b} {j : ℕ} {y : Fin e × Bool ⊕ Fin (h + n)}
    (hy : (slots Γ m v)[j]? = some y) : place Γ m y = j := by
  obtain rfl := slotVertex_of_getElem? hy
  obtain ⟨hj, h1⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨hk, h2⟩ := List.getElem?_eq_some_iff.1
    (exists_getElem?_slots (Γ := Γ) (m := m) y).choose_spec.2
  exact nodup_slots.getElem_inj_iff.1 (h2.trans h1.symm)

/-- The bundle of the **tangent lines of `C` at a marked point**.  If it does not lie on the curve
of a vertex, it is the end of a cover. -/
def markBundle (t : ℂ) (y : Fin (h + n)) :
    TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  if hy : IsPoint Γ m (slotVertex Γ m (.inr y)) then
    .line (slotVertex Γ m (.inr y)) (∑ s ∈ coverEnds Γ m (slotVertex Γ m (.inr y)), endWeight Γ t s)
  else .single (slotVertex Γ m (.inr y)) (tangentBundle ⟨_, place_lt Γ m hy⟩) 0

end GromovWitten.FixedMaps
