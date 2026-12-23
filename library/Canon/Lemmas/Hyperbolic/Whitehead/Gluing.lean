/-
The gluing of the faces of the regular ideal octahedron for the Whitehead link complement.
-/
import Canon.Hyperbolic.WhiteheadStructure
import Canon.Lemmas.Hyperbolic.Borromean.OctahedraGluing

/-!
# The gluing of the faces of the octahedron for the Whitehead link complement

Properties of the relation `Hyperbolic.IsWhiteheadStructure.Gluing` on the regular ideal
octahedron, in the coordinates of the Klein model.

* `Hyperbolic.Whitehead.gluing_iff`: the gluing in coordinates.
* `Hyperbolic.Whitehead.pairFace`, `gluing_mem_face`: the face `ε` is glued to the face
  `(ε₁ ε₂, -ε₁, -ε₀ ε₁)`.
* `Hyperbolic.Whitehead.gluing_symm`, `not_gluing_self`: the gluing is symmetric and glues no
  point to itself.
* `Hyperbolic.Whitehead.eq_of_mem_face_of_mem_face`, `gluing_unique`: a point of the boundary
  with no vanishing coordinate lies on one face and is glued to one point.
* `Hyperbolic.Whitehead.eqvGen_gluing_iff_eq`, `eqvGen_gluing_iff_of_ne_zero`: the classes of the
  interior points and of the points with no vanishing coordinate.
-/

noncomputable section

namespace Hyperbolic.Whitehead

open UpperHalfSpace

open IsBorromeanStructure (kleinCoord idealOctahedron idealOctahedronFace)

open IsWhiteheadStructure (Gluing)

open Borromean (sign_cast sign_mul_self abs_sign_mul)

/-- The face to which the gluing maps the face `ε`: the face `(ε₁ ε₂, -ε₁, -ε₀ ε₁)`. -/
def pairFace (ε : Fin 3 → ℤˣ) : Fin 3 → ℤˣ :=
  ![ε 1 * ε 2, -ε 1, -(ε 0 * ε 1)]

/-- The sign of a product of two signs. -/
theorem sign_cast_mul (e f : ℤˣ) : (((e * f : ℤˣ) : ℤ) : ℝ) = ((e : ℤ) : ℝ) * ((f : ℤ) : ℝ) := by
  rw [Units.val_mul, Int.cast_mul]

/-- The sign of the opposite of a sign. -/
theorem sign_cast_neg (e : ℤˣ) : (((-e : ℤˣ) : ℤ) : ℝ) = -((e : ℤ) : ℝ) := by
  rw [Units.val_neg, Int.cast_neg]

/-- **The gluing in coordinates**: for a vector `ε` of three signs, the point `a` lies on the
plane of the face `ε` and the Klein coordinates of `b` are
`(ε₂ k₁, -ε₀ ε₁ k₀, -ε₀ ε₁ ε₂ k₂)`, for the Klein coordinates `k` of `a`. -/
theorem gluing_iff (a b : ↥idealOctahedron) :
    Gluing a b ↔ ∃ ε : Fin 3 → ℤˣ,
      ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 + ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 +
        ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 = 1 ∧
      kleinCoord b 0 = ((ε 2 : ℤ) : ℝ) * kleinCoord a 1 ∧
      kleinCoord b 1 = -(((ε 0 : ℤ) : ℝ) * ((ε 1 : ℤ) : ℝ)) * kleinCoord a 0 ∧
      kleinCoord b 2 = -(((ε 0 : ℤ) : ℝ) * ((ε 1 : ℤ) : ℝ) * ((ε 2 : ℤ) : ℝ)) * kleinCoord a 2 := by
  constructor
  · rintro ⟨ε, ⟨-, hs⟩, hk⟩
    rw [Fin.sum_univ_three] at hs
    refine ⟨ε, hs, ?_, ?_, ?_⟩
    · rw [hk]
      rfl
    · rw [hk, ← sign_cast_mul]
      rfl
    · rw [hk, ← sign_cast_mul, ← sign_cast_mul]
      rfl
  · rintro ⟨ε, hs, h0, h1, h2⟩
    refine ⟨ε, ⟨a.2, by rw [Fin.sum_univ_three]; exact hs⟩, ?_⟩
    funext j
    fin_cases j
    · exact h0
    · change kleinCoord b 1 = -(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord a 0
      rw [sign_cast_mul]
      exact h1
    · change kleinCoord b 2 = -(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord a 2
      rw [sign_cast_mul, sign_cast_mul]
      exact h2

/-- A point of the octahedron lies on the face `ε` exactly when `ε₀ k₀ + ε₁ k₁ + ε₂ k₂ = 1`. -/
theorem mem_face_iff (a : ↥idealOctahedron) (ε : Fin 3 → ℤˣ) :
    (a : UpperHalfSpace) ∈ idealOctahedronFace ε ↔
      ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 + ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 +
        ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 = 1 := by
  constructor
  · rintro ⟨-, hs⟩
    rwa [Fin.sum_univ_three] at hs
  · intro hs
    exact ⟨a.2, by rw [Fin.sum_univ_three]; exact hs⟩

/-- **The faces are glued in pairs**: if the gluing identifies `a` with `b`, then for some `ε`
the point `a` lies on the face `ε` and `b` on the face `(ε₁ ε₂, -ε₁, -ε₀ ε₁)`. -/
theorem gluing_mem_face {a b : ↥idealOctahedron} (h : Gluing a b) :
    ∃ ε : Fin 3 → ℤˣ, (a : UpperHalfSpace) ∈ idealOctahedronFace ε ∧
      (b : UpperHalfSpace) ∈ idealOctahedronFace (pairFace ε) := by
  obtain ⟨ε, hs, h0, h1, h2⟩ := (gluing_iff a b).1 h
  refine ⟨ε, (mem_face_iff a ε).2 hs, (mem_face_iff b _).2 ?_⟩
  have e0 := sign_mul_self (ε 0)
  have e1 := sign_mul_self (ε 1)
  have e2 := sign_mul_self (ε 2)
  change (((ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord b 0 + (((-ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord b 1 +
    (((-(ε 0 * ε 1) : ℤˣ) : ℤ) : ℝ) * kleinCoord b 2 = 1
  rw [sign_cast_mul, sign_cast_neg, sign_cast_neg, sign_cast_mul, h0, h1, h2]
  linear_combination hs + ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 * e2 +
    ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 * e1 +
    ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 * (((ε 0 : ℤ) : ℝ) * ((ε 0 : ℤ) : ℝ) * e1 + e0)

/-- **The gluing is symmetric**: the rule for the face `(ε₁ ε₂, -ε₁, -ε₀ ε₁)` is the inverse of
the rule for the face `ε`. -/
theorem gluing_symm {a b : ↥idealOctahedron} (h : Gluing a b) : Gluing b a := by
  obtain ⟨ε, hs, h0, h1, h2⟩ := (gluing_iff a b).1 h
  have e0 := sign_mul_self (ε 0)
  have e1 := sign_mul_self (ε 1)
  have e2 := sign_mul_self (ε 2)
  have hb : ((((ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord b 0 +
      (((-ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord b 1 +
      (((-(ε 0 * ε 1) : ℤˣ) : ℤ) : ℝ) * kleinCoord b 2 = 1) := by
    rw [sign_cast_mul, sign_cast_neg, sign_cast_neg, sign_cast_mul, h0, h1, h2]
    linear_combination hs + ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 * e2 +
      ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 * e1 +
      ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 * (((ε 0 : ℤ) : ℝ) * ((ε 0 : ℤ) : ℝ) * e1 + e0)
  refine (gluing_iff b a).2 ⟨pairFace ε, hb, ?_, ?_, ?_⟩
  · change kleinCoord a 0 = (((-(ε 0 * ε 1) : ℤˣ) : ℤ) : ℝ) * kleinCoord b 1
    rw [sign_cast_neg, sign_cast_mul, h1]
    linear_combination (-(kleinCoord a 0) * ((ε 0 : ℤ) : ℝ) * ((ε 0 : ℤ) : ℝ)) * e1 -
      kleinCoord a 0 * e0
  · change kleinCoord a 1 = -((((ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * (((-ε 1 : ℤˣ) : ℤ) : ℝ)) *
      kleinCoord b 0
    rw [sign_cast_mul, sign_cast_neg, h0]
    linear_combination (-(kleinCoord a 1) * ((ε 2 : ℤ) : ℝ) * ((ε 2 : ℤ) : ℝ)) * e1 -
      kleinCoord a 1 * e2
  · change kleinCoord a 2 = -((((ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * (((-ε 1 : ℤˣ) : ℤ) : ℝ) *
      (((-(ε 0 * ε 1) : ℤˣ) : ℤ) : ℝ)) * kleinCoord b 2
    rw [sign_cast_mul, sign_cast_neg, sign_cast_neg, sign_cast_mul, h2]
    have e01 : (((ε 0 : ℤ) : ℝ) * ((ε 1 : ℤ) : ℝ)) * (((ε 0 : ℤ) : ℝ) * ((ε 1 : ℤ) : ℝ)) = 1 := by
      linear_combination ((ε 0 : ℤ) : ℝ) * ((ε 0 : ℤ) : ℝ) * e1 + e0
    linear_combination (-(kleinCoord a 2) * ((ε 2 : ℤ) : ℝ) * ((ε 2 : ℤ) : ℝ) *
      (((ε 0 : ℤ) : ℝ) * ((ε 1 : ℤ) : ℝ)) * (((ε 0 : ℤ) : ℝ) * ((ε 1 : ℤ) : ℝ))) * e1 -
      kleinCoord a 2 * ((ε 2 : ℤ) : ℝ) * ((ε 2 : ℤ) : ℝ) * e01 - kleinCoord a 2 * e2

/-- **No point is glued to itself.** -/
theorem not_gluing_self (a : ↥idealOctahedron) : ¬ Gluing a a := by
  intro h
  obtain ⟨ε, hs, h0, h1, h2⟩ := (gluing_iff a a).1 h
  have hlt := sum_sq_kleinCoord_lt_one (a : UpperHalfSpace)
  rw [Fin.sum_univ_three] at hlt
  rcases sign_cast (ε 0) with e0 | e0 <;> rcases sign_cast (ε 1) with e1 | e1 <;>
    rcases sign_cast (ε 2) with e2 | e2 <;> simp only [e0, e1, e2] at hs h0 h1 h2 <;>
    first
    | linarith
    | (have h3 : kleinCoord (a : UpperHalfSpace) 2 = 1 := by linarith
       rw [h3] at hlt
       nlinarith [sq_nonneg (kleinCoord (a : UpperHalfSpace) 0),
         sq_nonneg (kleinCoord (a : UpperHalfSpace) 1)])
    | (have h3 : kleinCoord (a : UpperHalfSpace) 2 = -1 := by linarith
       rw [h3] at hlt
       nlinarith [sq_nonneg (kleinCoord (a : UpperHalfSpace) 0),
         sq_nonneg (kleinCoord (a : UpperHalfSpace) 1)])

/-- A Klein coordinate with a sign is at most its absolute value. -/
theorem sign_mul_le_abs (e : ℤˣ) (x : ℝ) : ((e : ℤ) : ℝ) * x ≤ |x| := by
  rw [← abs_sign_mul e x]
  exact le_abs_self _

/-- On the face `ε` each Klein coordinate with its sign `ε j` is its absolute value, and the
absolute values add up to `1`. -/
theorem sign_mul_eq_abs_of_mem_face {a : ↥idealOctahedron} {ε : Fin 3 → ℤˣ}
    (h : (a : UpperHalfSpace) ∈ idealOctahedronFace ε) :
    (∀ j, ((ε j : ℤ) : ℝ) * kleinCoord a j = |kleinCoord a j|) ∧
      |kleinCoord a 0| + |kleinCoord a 1| + |kleinCoord a 2| = 1 := by
  have hs := (mem_face_iff a ε).1 h
  have ha : |kleinCoord a 0| + |kleinCoord a 1| + |kleinCoord a 2| ≤ 1 := by
    have := a.2
    change ∑ j, |kleinCoord a j| ≤ 1 at this
    rwa [Fin.sum_univ_three] at this
  have l0 := sign_mul_le_abs (ε 0) (kleinCoord a 0)
  have l1 := sign_mul_le_abs (ε 1) (kleinCoord a 1)
  have l2 := sign_mul_le_abs (ε 2) (kleinCoord a 2)
  have h0 : ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 = |kleinCoord a 0| := le_antisymm l0 (by linarith)
  have h1 : ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 = |kleinCoord a 1| := le_antisymm l1 (by linarith)
  have h2 : ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 = |kleinCoord a 2| := le_antisymm l2 (by linarith)
  refine ⟨fun j => ?_, by linarith⟩
  fin_cases j
  exacts [h0, h1, h2]

/-- A point of the interior of the octahedron, one with `|k₀| + |k₁| + |k₂| < 1`, is glued to no
point, and no point is glued to it. -/
theorem not_gluing_of_sum_abs_lt_one {a : ↥idealOctahedron}
    (ha : ∑ j, |kleinCoord a j| < 1) (b : ↥idealOctahedron) : ¬ Gluing a b ∧ ¬ Gluing b a := by
  have key : ∀ c : ↥idealOctahedron, ¬ Gluing a c := fun c h => by
    obtain ⟨ε, hε, -⟩ := gluing_mem_face h
    have := (sign_mul_eq_abs_of_mem_face hε).2
    rw [Fin.sum_univ_three] at ha
    linarith
  exact ⟨key b, fun h => key b (gluing_symm h)⟩

/-- A point of the octahedron none of whose Klein coordinates vanishes lies on at most one
face. -/
theorem eq_of_mem_face_of_mem_face {a : ↥idealOctahedron} (ha : ∀ j, kleinCoord a j ≠ 0)
    {ε ε' : Fin 3 → ℤˣ} (h : (a : UpperHalfSpace) ∈ idealOctahedronFace ε)
    (h' : (a : UpperHalfSpace) ∈ idealOctahedronFace ε') : ε = ε' := by
  funext j
  have e := ((sign_mul_eq_abs_of_mem_face h).1 j).trans ((sign_mul_eq_abs_of_mem_face h').1 j).symm
  have e2 : ((ε j : ℤ) : ℝ) = ((ε' j : ℤ) : ℝ) := mul_right_cancel₀ (ha j) e
  exact Units.ext (by exact_mod_cast e2)

/-- A point of the octahedron none of whose Klein coordinates vanishes is glued to at most one
point. -/
theorem gluing_unique {a b b' : ↥idealOctahedron} (ha : ∀ j, kleinCoord a j ≠ 0)
    (h : Gluing a b) (h' : Gluing a b') : b = b' := by
  obtain ⟨ε, hε, hk⟩ := h
  obtain ⟨ε', hε', hk'⟩ := h'
  have e := eq_of_mem_face_of_mem_face ha hε hε'
  subst e
  exact Subtype.ext (kleinCoord_injective (hk.trans hk'.symm))

/-- If a set is closed under a relation in both directions, the equivalence relation that the
relation generates does not lead out of the set. -/
theorem mem_iff_of_eqvGen {α : Type*} {r : α → α → Prop} {C : Set α}
    (hC : ∀ x y, r x y → (x ∈ C ↔ y ∈ C)) {a b : α} (h : Relation.EqvGen r a b) :
    a ∈ C ↔ b ∈ C := by
  induction h with
  | rel x y h => exact hC x y h
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- **An interior point of the octahedron is identified with no other point.** -/
theorem eqvGen_gluing_iff_eq {a : ↥idealOctahedron} (ha : ∑ j, |kleinCoord a j| < 1)
    (b : ↥idealOctahedron) : Relation.EqvGen Gluing a b ↔ a = b := by
  constructor
  · intro h
    have hC : ∀ x y : ↥idealOctahedron, Gluing x y → (x ∈ ({a} : Set ↥idealOctahedron) ↔
        y ∈ ({a} : Set ↥idealOctahedron)) := by
      intro x y hxy
      constructor
      · rintro rfl
        exact absurd hxy (not_gluing_of_sum_abs_lt_one ha y).1
      · rintro rfl
        exact absurd hxy (not_gluing_of_sum_abs_lt_one ha x).2
    exact ((mem_iff_of_eqvGen hC h).1 rfl).symm
  · rintro rfl
    exact Relation.EqvGen.refl _

/-- The Klein coordinates of the partner of a point none of whose coordinates vanishes do not
vanish. -/
theorem kleinCoord_ne_zero_of_gluing {a b : ↥idealOctahedron} (ha : ∀ j, kleinCoord a j ≠ 0)
    (h : Gluing a b) : ∀ j, kleinCoord b j ≠ 0 := by
  obtain ⟨ε, -, h0, h1, h2⟩ := (gluing_iff a b).1 h
  have n0 := Borromean.sign_cast_ne_zero (ε 0)
  have n1 := Borromean.sign_cast_ne_zero (ε 1)
  have n2 := Borromean.sign_cast_ne_zero (ε 2)
  intro j
  fin_cases j
  · change kleinCoord b 0 ≠ 0
    rw [h0]
    exact mul_ne_zero n2 (ha 1)
  · change kleinCoord b 1 ≠ 0
    rw [h1]
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero n0 n1)) (ha 0)
  · change kleinCoord b 2 ≠ 0
    rw [h2]
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero n0 n1) n2)) (ha 2)

/-- **A point in the interior of a face is identified with one other point**: if none of the
Klein coordinates of `a` vanishes and the gluing identifies `a` with `b`, the class of `a`
consists of `a` and `b`. -/
theorem eqvGen_gluing_iff_of_ne_zero {a b : ↥idealOctahedron} (ha : ∀ j, kleinCoord a j ≠ 0)
    (hab : Gluing a b) (c : ↥idealOctahedron) :
    Relation.EqvGen Gluing a c ↔ c = a ∨ c = b := by
  have hb := kleinCoord_ne_zero_of_gluing ha hab
  have hba := gluing_symm hab
  constructor
  · intro h
    have hC : ∀ x y : ↥idealOctahedron, Gluing x y → (x ∈ ({a, b} : Set ↥idealOctahedron) ↔
        y ∈ ({a, b} : Set ↥idealOctahedron)) := by
      have key : ∀ x y : ↥idealOctahedron, Gluing x y → x ∈ ({a, b} : Set ↥idealOctahedron) →
          y ∈ ({a, b} : Set ↥idealOctahedron) := by
        rintro x y hxy (rfl | rfl)
        · exact Or.inr (gluing_unique ha hxy hab)
        · exact Or.inl (gluing_unique hb hxy hba)
      exact fun x y hxy => ⟨key x y hxy, key y x (gluing_symm hxy)⟩
    exact (mem_iff_of_eqvGen hC h).1 (Or.inl rfl)
  · rintro (rfl | rfl)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hab

end Hyperbolic.Whitehead

end
