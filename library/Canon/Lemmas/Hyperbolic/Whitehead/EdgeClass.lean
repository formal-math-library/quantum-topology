/-
The class of a point of an edge of the regular ideal octahedron under the gluing of the Whitehead
link complement.
-/
import Canon.Lemmas.Hyperbolic.Whitehead.Gluing
import Canon.Lemmas.Hyperbolic.Whitehead.FacePoints

/-!
# The edges of the octahedron are glued in fours

The gluing `Hyperbolic.IsWhiteheadStructure.Gluing` of the faces of the regular ideal octahedron
identifies its twelve edges in three classes of four.  This file computes the class of one point
of an edge: the point `(1, 1)` of the edge from `1` to `∞` is identified with the point `(i, 1)`
of the edge from `i` to `∞`, the point `(-i/2, 1/2)` of the edge from `-i` to `0` and the point
`(1/2, 1/2)` of the edge from `1` to `0`, and with no other point.

* `Hyperbolic.Whitehead.eq_of_kleinCoord_eq`: a point is determined by its three Klein
  coordinates.
* `Hyperbolic.Whitehead.gluing_of_kleinCoord_eq`: the gluing of two points with given Klein
  coordinates.
* `Hyperbolic.Whitehead.edgePoint_of_gluing`: the four points form a set that the gluing does not
  leave.
* `Hyperbolic.Whitehead.eqvGen_gluing_edge`: the class of the point `(1, 1)`.
-/

noncomputable section

namespace Hyperbolic.Whitehead

open Complex UpperHalfSpace

open IsBorromeanStructure (kleinCoord idealOctahedron idealOctahedronFace)

open IsWhiteheadStructure (Gluing)

open Borromean (sign_cast)

/-- A point whose three Klein coordinates are those of the point `q` is the point `q`. -/
theorem eq_of_kleinCoord_eq {p q : UpperHalfSpace} {k₀ k₁ k₂ : ℝ}
    (hq : kleinCoord q = ![k₀, k₁, k₂]) (h0 : kleinCoord p 0 = k₀) (h1 : kleinCoord p 1 = k₁)
    (h2 : kleinCoord p 2 = k₂) : p = q := by
  refine kleinCoord_injective ?_
  rw [hq]
  funext j
  fin_cases j
  exacts [h0, h1, h2]

/-- The three Klein coordinates of a point, from the vector of its Klein coordinates. -/
theorem kleinCoord_apply_of_eq {p : UpperHalfSpace} {k₀ k₁ k₂ : ℝ}
    (h : kleinCoord p = ![k₀, k₁, k₂]) :
    kleinCoord p 0 = k₀ ∧ kleinCoord p 1 = k₁ ∧ kleinCoord p 2 = k₂ := by
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- The gluing of two points with given Klein coordinates: the point with the coordinates `k` on
the plane of the face `(e₀, e₁, e₂)` is glued to the point with the coordinates
`(e₂ k₁, -e₀ e₁ k₀, -e₀ e₁ e₂ k₂)`. -/
theorem gluing_of_kleinCoord_eq {x y : ↥idealOctahedron} {k₀ k₁ k₂ l₀ l₁ l₂ : ℝ}
    (hx : kleinCoord x = ![k₀, k₁, k₂]) (hy : kleinCoord y = ![l₀, l₁, l₂]) (e₀ e₁ e₂ : ℤˣ)
    (hs : ((e₀ : ℤ) : ℝ) * k₀ + ((e₁ : ℤ) : ℝ) * k₁ + ((e₂ : ℤ) : ℝ) * k₂ = 1)
    (h0 : l₀ = ((e₂ : ℤ) : ℝ) * k₁)
    (h1 : l₁ = -(((e₀ : ℤ) : ℝ) * ((e₁ : ℤ) : ℝ)) * k₀)
    (h2 : l₂ = -(((e₀ : ℤ) : ℝ) * ((e₁ : ℤ) : ℝ) * ((e₂ : ℤ) : ℝ)) * k₂) : Gluing x y := by
  refine (gluing_iff x y).2 ⟨![e₀, e₁, e₂], ?_, ?_, ?_, ?_⟩
  · rw [hx]
    exact hs
  · rw [hx, hy]
    exact h0
  · rw [hx, hy]
    exact h1
  · rw [hx, hy]
    exact h2

/-- **The four points of the edges form a set that the gluing does not leave**: a point glued to
one of the points `(1, 1)`, `(i, 1)`, `(-i/2, 1/2)`, `(1/2, 1/2)` is one of them.  Each of the
four points lies on two faces, and the rule of either face leads to another of the four. -/
theorem edgePoint_of_gluing {x y : ↥idealOctahedron} (hxy : Gluing x y)
    (hx : (x : UpperHalfSpace) = mk 1 1 one_pos ∨ (x : UpperHalfSpace) = mk I 1 one_pos ∨
      (x : UpperHalfSpace) = mk (-1 / 2 * I) (1 / 2) (by norm_num) ∨
      (x : UpperHalfSpace) = mk (1 / 2) (1 / 2) (by norm_num)) :
    (y : UpperHalfSpace) = mk 1 1 one_pos ∨ (y : UpperHalfSpace) = mk I 1 one_pos ∨
      (y : UpperHalfSpace) = mk (-1 / 2 * I) (1 / 2) (by norm_num) ∨
      (y : UpperHalfSpace) = mk (1 / 2) (1 / 2) (by norm_num) := by
  obtain ⟨k0, k2, k1, k3⟩ := kleinCoord_edgePoints
  obtain ⟨ε, hs, h0, h1, h2⟩ := (gluing_iff x y).1 hxy
  have hk : (kleinCoord (x : UpperHalfSpace) 0 = 2 / 3 ∧ kleinCoord (x : UpperHalfSpace) 1 = 0 ∧
        kleinCoord (x : UpperHalfSpace) 2 = 1 / 3) ∨
      (kleinCoord (x : UpperHalfSpace) 0 = 0 ∧ kleinCoord (x : UpperHalfSpace) 1 = 2 / 3 ∧
        kleinCoord (x : UpperHalfSpace) 2 = 1 / 3) ∨
      (kleinCoord (x : UpperHalfSpace) 0 = 0 ∧ kleinCoord (x : UpperHalfSpace) 1 = -2 / 3 ∧
        kleinCoord (x : UpperHalfSpace) 2 = -1 / 3) ∨
      (kleinCoord (x : UpperHalfSpace) 0 = 2 / 3 ∧ kleinCoord (x : UpperHalfSpace) 1 = 0 ∧
        kleinCoord (x : UpperHalfSpace) 2 = -1 / 3) := by
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    exacts [Or.inl (kleinCoord_apply_of_eq k0), Or.inr (Or.inl (kleinCoord_apply_of_eq k2)),
      Or.inr (Or.inr (Or.inl (kleinCoord_apply_of_eq k1))),
      Or.inr (Or.inr (Or.inr (kleinCoord_apply_of_eq k3)))]
  rcases hk with ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ <;>
    rcases sign_cast (ε 0) with e0 | e0 <;> rcases sign_cast (ε 1) with e1 | e1 <;>
    rcases sign_cast (ε 2) with e2 | e2 <;> rw [x0, x1, x2, e0, e1, e2] at hs <;>
    rw [x1, e2] at h0 <;> rw [x0, e0, e1] at h1 <;> rw [x2, e0, e1, e2] at h2 <;>
    first
    | (exfalso; linarith)
    | (refine Or.inl (eq_of_kleinCoord_eq k0 ?_ ?_ ?_) <;> linarith)
    | (refine Or.inr (Or.inl (eq_of_kleinCoord_eq k2 ?_ ?_ ?_)) <;> linarith)
    | (refine Or.inr (Or.inr (Or.inl (eq_of_kleinCoord_eq k1 ?_ ?_ ?_))) <;> linarith)
    | (refine Or.inr (Or.inr (Or.inr (eq_of_kleinCoord_eq k3 ?_ ?_ ?_))) <;> linarith)

/-- (EDGE) **The edges of the octahedron are glued in fours**: the class of the point `(1, 1)`
of the edge from `1` to `∞` consists of four points, one on each edge of a class of four
edges. -/
theorem eqvGen_gluing_edge (h : mk 1 1 one_pos ∈ idealOctahedron) (c : ↥idealOctahedron) :
    Relation.EqvGen IsWhiteheadStructure.Gluing ⟨mk 1 1 one_pos, h⟩ c ↔
      (c : UpperHalfSpace) = mk 1 1 one_pos ∨ (c : UpperHalfSpace) = mk I 1 one_pos ∨
        (c : UpperHalfSpace) = mk (-1 / 2 * I) (1 / 2) (by norm_num) ∨
        (c : UpperHalfSpace) = mk (1 / 2) (1 / 2) (by norm_num) := by
  obtain ⟨k0, k2, k1, k3⟩ := kleinCoord_edgePoints
  obtain ⟨-, m2, m1, m3⟩ := edgePoints_mem
  constructor
  · intro hc
    have hC : ∀ x y : ↥idealOctahedron, Gluing x y →
        (x ∈ {c : ↥idealOctahedron | (c : UpperHalfSpace) = mk 1 1 one_pos ∨
            (c : UpperHalfSpace) = mk I 1 one_pos ∨
            (c : UpperHalfSpace) = mk (-1 / 2 * I) (1 / 2) (by norm_num) ∨
            (c : UpperHalfSpace) = mk (1 / 2) (1 / 2) (by norm_num)} ↔
          y ∈ {c : ↥idealOctahedron | (c : UpperHalfSpace) = mk 1 1 one_pos ∨
            (c : UpperHalfSpace) = mk I 1 one_pos ∨
            (c : UpperHalfSpace) = mk (-1 / 2 * I) (1 / 2) (by norm_num) ∨
            (c : UpperHalfSpace) = mk (1 / 2) (1 / 2) (by norm_num)}) :=
      fun x y hxy => ⟨edgePoint_of_gluing hxy, edgePoint_of_gluing (gluing_symm hxy)⟩
    exact (mem_iff_of_eqvGen hC hc).1 (Or.inl rfl)
  · have g01 : Gluing ⟨mk 1 1 one_pos, h⟩ ⟨mk (-1 / 2 * I) (1 / 2) (by norm_num), m1⟩ :=
      gluing_of_kleinCoord_eq k0 k1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have g02 : Gluing ⟨mk 1 1 one_pos, h⟩ ⟨mk I 1 one_pos, m2⟩ :=
      gluing_of_kleinCoord_eq k0 k2 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have g13 : Gluing ⟨mk (-1 / 2 * I) (1 / 2) (by norm_num), m1⟩
        ⟨mk (1 / 2) (1 / 2) (by norm_num), m3⟩ :=
      gluing_of_kleinCoord_eq k1 k3 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    rintro (hc | hc | hc | hc)
    · obtain rfl : c = ⟨mk 1 1 one_pos, h⟩ := Subtype.ext hc
      exact Relation.EqvGen.refl _
    · obtain rfl : c = ⟨mk I 1 one_pos, m2⟩ := Subtype.ext hc
      exact Relation.EqvGen.rel _ _ g02
    · obtain rfl : c = ⟨mk (-1 / 2 * I) (1 / 2) (by norm_num), m1⟩ := Subtype.ext hc
      exact Relation.EqvGen.rel _ _ g01
    · obtain rfl : c = ⟨mk (1 / 2) (1 / 2) (by norm_num), m3⟩ := Subtype.ext hc
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ g01) (Relation.EqvGen.rel _ _ g13)

end Hyperbolic.Whitehead

end
