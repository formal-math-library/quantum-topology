/-
The sets of slopes of trees of pairs of pants times the circle and solid tori.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.SlopeSets

/-!
# The sets of slopes of codes

The slopes on the boundary torus of a rooted tree form a non-empty closed set whose irrational
points are interior points.  If the tree has a node, the rational slopes along which the boundary
torus can be filled are dense in it, up to the fibre of the node.

## Main results

* `Code.isSlopeSet_slopes`, `Code.nonempty_slopes`.
* `Code.mem_closure_slopes`: the rational slopes along which the torus can be filled are dense.
-/

open Set
open scoped OnePoint

namespace FurtherProofs.GraphManifold

/-- The entries of the matrix of a gluing are integers. -/
theorem Gluing.exists_toGL_apply_eq (A : Gluing) (i j : Fin 2) : ∃ n : ℤ, A.toGL i j = n :=
  ⟨A.1 j i, rfl⟩

/-- The slopes of a node are those that fit together with the slopes of the subtrees. -/
theorem Code.slopes_node (A B : Gluing) (s t : Code) (p : Prop) :
    (Code.node A s B t).slopes p =
      fittingSlopes {j | j = 0 ∧ p ∨ j = 1 ∧ s = .solid ∨ j = 2 ∧ t = .solid}
        {x | A.toGL • x ∈ s.slopes False} {y | B.toGL • y ∈ t.slopes False} := by
  ext r
  exact ⟨fun ⟨x, y, hx, hy, h⟩ => ⟨x, hx, y, hy, h⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨x, y, hx, hy, h⟩⟩

/-- The slopes of a solid torus. -/
theorem Code.subsingleton_slopes {s : Code} (h : s = .solid) (A : Gluing) :
    {x | A.toGL • x ∈ s.slopes False}.Subsingleton := by
  subst h
  intro x hx y hy
  exact MulAction.injective A.toGL (hx.trans hy.symm)

/-- The slopes of a rooted tree are a closed set with interior irrational points. -/
theorem Code.isSlopeSet_slopes : ∀ c : Code, IsSlopeSet (c.slopes False)
  | .solid => by
    have h := isSlopeSet_singleton 0
    rwa [Rat.cast_zero] at h
  | .node A s B t => by
    rw [Code.slopes_node]
    refine (s.isSlopeSet_slopes.preimage_smul _ A.exists_toGL_apply_eq).fittingSlopes
      (t.isSlopeSet_slopes.preimage_smul _ B.exists_toGL_apply_eq) ?_ ?_ ?_
    · simp
    · exact fun h => Code.subsingleton_slopes (by simpa using h) A
    · exact fun h => Code.subsingleton_slopes (by simpa using h) B

/-- Every rooted tree has a slope. -/
theorem Code.nonempty_slopes : ∀ c : Code, (c.slopes False).Nonempty
  | .solid => singleton_nonempty _
  | .node A s B t => by
    obtain ⟨x, hx⟩ := s.nonempty_slopes
    obtain ⟨y, hy⟩ := t.nonempty_slopes
    have hx' : A.toGL • A.toGL⁻¹ • x ∈ s.slopes False := by rwa [smul_inv_smul]
    have hy' : B.toGL • B.toGL⁻¹ • y ∈ t.slopes False := by rwa [smul_inv_smul]
    rcases h : A.toGL⁻¹ • x with _ | a
    · exact ⟨∞, _, _, hx', hy', Or.inl ⟨0, 1, by decide, rfl, h⟩⟩
    rcases h' : B.toGL⁻¹ • y with _ | b
    · exact ⟨∞, _, _, hx', hy', Or.inl ⟨0, 2, by decide, rfl, h'⟩⟩
    have hsum : ∑ j, ![-a - b, a, b] j = 0 := by
      rw [Fin.sum_univ_three]
      exact (by ring : -a - b + a + b = 0)
    refine ⟨((-a - b : ℝ) : OnePoint ℝ), _, _, hx', hy', Or.inr ⟨![-a - b, a, b], fun j => ?_,
      fun h0 => (h0.ne' hsum).elim, fun h0 => (h0.ne hsum).elim⟩⟩
    fin_cases j
    · rfl
    · exact h
    · exact h'

/-- The slopes along which the boundary torus of a tree with a node can be filled are dense in its
slopes, up to the fibre of the node. -/
theorem Code.mem_closure_slopes (A B : Gluing) (s t : Code) {r : ℝ}
    (h : (r : OnePoint ℝ) ∈ (Code.node A s B t).slopes False) :
    r ∈ closure {x : ℝ | (∃ q : ℚ, (q : ℝ) = x) ∧
      (x : OnePoint ℝ) ∈ (Code.node A s B t).slopes True} := by
  have hF : {j : Fin 3 | j = 0 ∧ True ∨ j = 1 ∧ s = .solid ∨ j = 2 ∧ t = .solid} =
      insert 0 {j | j = 0 ∧ False ∨ j = 1 ∧ s = .solid ∨ j = 2 ∧ t = .solid} := by
    ext j
    simp
  rw [Code.slopes_node] at h ⊢
  rw [hF]
  exact mem_closure_of_mem_fittingSlopes
    (s.isSlopeSet_slopes.preimage_smul _ A.exists_toGL_apply_eq)
    (t.isSlopeSet_slopes.preimage_smul _ B.exists_toGL_apply_eq) h

/-- A slope along which the boundary torus can be filled is a slope of the tree. -/
theorem Code.slopes_mono (c : Code) {p q : Prop} (h : q → p) : c.slopes p ⊆ c.slopes q := by
  cases c with
  | solid => exact subset_rfl
  | node A s B t =>
    rintro r ⟨x, y, hx, hy, hr⟩
    exact ⟨x, y, hx, hy, hr.mono fun j hj => hj.imp_left fun h' => ⟨h'.1, h h'.2⟩⟩

end FurtherProofs.GraphManifold
