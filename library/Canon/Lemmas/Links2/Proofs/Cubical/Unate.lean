/-
Unate vertices of a set of cubes and unate truth functions.
-/
import Canon.Lemmas.FloerLinks.Detection.Sampling.Unate
import Canon.Published2.Unate

/-!
# Unate vertices

Eight cubes of the lattice meet at a vertex, one for each choice of a side on the three axes.  So a
set of cubes gives a truth function of three variables at every vertex: whether the cube on the
given sides belongs to the set.  The proofs call the set unate at the vertex exactly when this truth
function is unate in the official sense.

## Main results

* `Published2.Links.Unate.isUnateAt_iff`: the equivalence, for every set of cubes and every vertex.
-/

open Grid.Cubical

namespace Published2.Links.Unate

/-- The number of the axis along the normal of a coordinate plane. -/
def axis : Plane → Fin 3
  | .yz => 0
  | .xz => 1
  | .xy => 2

/-- The cube round a vertex on the given sides of the three axes. -/
def cubeAt (v : Vertex) (s : Fin 3 → Bool) : Vertex := cubeAround v (s 0, s 1, s 2)

/-- Two neighbouring cubes along an axis, both with the corner `v`, are the cubes on the lower and
on the upper side of this axis, for the same sides of the other axes. -/
theorem exists_cubeAt {v : Vertex} {p : Plane} {c : Vertex} (h : HasCorner c v)
    (h' : HasCorner (p.shift c) v) :
    ∃ s : Fin 3 → Bool, s (axis p) = false ∧ cubeAt v s = c ∧
      cubeAt v (Function.update s (axis p) true) = p.shift c := by
  refine ⟨![decide (c.x = v.x), decide (c.y = v.y), decide (c.z = v.z)], ?_⟩
  obtain ⟨x, y, z⟩ := v
  obtain ⟨a, b, e⟩ := c
  cases p <;>
  · simp only [HasCorner, Plane.shift, Plane.normal, Vertex.translate] at h h'
    simp [axis, cubeAt, cubeAround, cubeCorner, Plane.shift, Plane.normal, Vertex.translate,
      Function.update]
    split_ifs <;> omega

/-- The cubes on the two sides of an axis, for the same sides of the other axes, are neighbours. -/
theorem cubeAt_update {v : Vertex} {p : Plane} {s : Fin 3 → Bool} (h : s (axis p) = false) :
    cubeAt v (Function.update s (axis p) true) = p.shift (cubeAt v s) := by
  cases p <;>
  · simp only [axis] at h
    simp [axis, cubeAt, cubeAround, cubeCorner, Plane.shift, Plane.normal, Vertex.translate,
      Function.update, h]

/-- Two different choices of sides that differ at most at the axis `i`, the first one not above the
second, are the lower and the upper side of this axis. -/
theorem eq_update_of_ne {i : Fin 3} {x y : Fin 3 → Bool} (h : ∀ j, j ≠ i → x j = y j)
    (hi : x i ≤ y i) (hne : x ≠ y) : x i = false ∧ y = Function.update x i true := by
  have hxy : x i ≠ y i := fun e => hne (funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    exacts [e, h j hj])
  obtain ⟨h₁, h₂⟩ := Bool.lt_iff.1 (hi.lt_of_ne hxy)
  refine ⟨h₁, funext fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, h₂]
  · rw [Function.update_of_ne hj, h j hj]

/-- A set `P` of cubes is unate at the lattice vertex `v` in the proofs' sense exactly when the
truth function of three variables that says whether the cube round `v` on the given sides of the
axes belongs to `P` is unate in the official sense. -/
theorem isUnateAt_iff {P : Set Vertex} {v : Vertex} :
    IsUnateAt P v ↔ Published2.Unate.IsUnate fun s : Fin 3 → Bool => cubeAt v s ∈ P := by
  constructor
  · intro H i
    obtain ⟨p, rfl⟩ : ∃ p, axis p = i := by
      fin_cases i
      exacts [⟨.yz, rfl⟩, ⟨.xz, rfl⟩, ⟨.xy, rfl⟩]
    by_contra h
    simp only [not_or, not_forall] at h
    obtain ⟨⟨x, y, hxy, hi, h₁⟩, x', y', hxy', hi', h₂⟩ := h
    have h₁ := Classical.not_imp.1 h₁
    have h₂ := Classical.not_imp.1 h₂
    obtain ⟨hx, rfl⟩ := eq_update_of_ne hxy hi fun e => h₁.2 (e ▸ h₁.1)
    obtain ⟨hx', rfl⟩ := eq_update_of_ne hxy' hi' fun e => h₂.2 (e ▸ h₂.1)
    rw [cubeAt_update hx] at h₁
    rw [cubeAt_update hx'] at h₂
    have hc : ∀ s : Fin 3 → Bool, HasCorner (cubeAt v s) v := fun s => hasCorner_cubeAround v _
    exact H p _ _ (hc x) (cubeAt_update hx ▸ hc _) (hc x') (cubeAt_update hx' ▸ hc _) h₁.1 h₁.2
      h₂.2 h₂.1
  · intro H p c d hc hc' hd hd' h₁ h₂ h₃ h₄
    obtain ⟨s, hs, rfl, hs'⟩ := exists_cubeAt hc hc'
    obtain ⟨t, ht, rfl, ht'⟩ := exists_cubeAt hd hd'
    have hle : ∀ s : Fin 3 → Bool, s (axis p) = false →
        s (axis p) ≤ Function.update s (axis p) true (axis p) := fun s hs => by
      rw [hs]
      exact Bool.false_le _
    have hoff : ∀ (s : Fin 3 → Bool) (j), j ≠ axis p → s j = Function.update s (axis p) true j :=
      fun s j hj => (Function.update_of_ne hj _ _).symm
    rcases H (axis p) with h | h
    · exact h₂ (hs' ▸ h _ _ (hoff s) (hle s hs) h₁)
    · exact h₃ (h _ _ (hoff t) (hle t ht) (ht' ▸ h₄ : cubeAt v (Function.update t _ true) ∈ P))

end Published2.Links.Unate
