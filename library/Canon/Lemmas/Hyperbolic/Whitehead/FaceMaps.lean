/-
The gluing maps of the faces of the regular ideal octahedron as isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.Whitehead.FacePoints
import Canon.Lemmas.Hyperbolic.Whitehead.Gluing
import Mathlib.Analysis.Complex.Isometry

/-!
# The gluing maps of the Whitehead link complement are isometries

The gluing of the face `ε` of the regular ideal octahedron in
`Hyperbolic.IsWhiteheadStructure.Gluing` is the restriction of an isometry of hyperbolic 3-space:
the reflection in the plane `k₀ = k₁` of the Klein model followed by changes of sign of the
coordinates.

* `Hyperbolic.Whitehead.diagRefl`: the reflection `(z, t) ↦ (i z̄, t)`, which exchanges the first
  two Klein coordinates.
* `Hyperbolic.Whitehead.faceMap`: the isometry that restricts to the gluing of the face `ε`.
* `Hyperbolic.Whitehead.gluing_faceMap`: the gluing identifies a point of the face `ε` with its
  image.
* `Hyperbolic.Whitehead.translation_eq_faceMap`: on the face `(-1, 1, 1)` the gluing is the
  translation `z ↦ z + 1 - i`.
* `Hyperbolic.Whitehead.quarterTurn`, `Hyperbolic.Whitehead.halfTurn`: the turns of the
  octahedron about its axis through the ideal vertices `0` and `∞`.
-/

noncomputable section

namespace Hyperbolic.Whitehead

open Complex ComplexConjugate UpperHalfSpace

open scoped Real

open IsBorromeanStructure (kleinCoord idealOctahedron idealOctahedronFace)

open IsWhiteheadStructure (Gluing IsOctahedronGluing)

open Borromean (sign_cast sign_mul_self abs_sign_mul signFlip kleinCoord_signFlip)

/-- The reflection of the plane `ℂ` in the line `Re z = Im z`. -/
def diagReflPlane : ℂ ≃ᵢ ℂ where
  toFun z := I * conj z
  invFun z := I * conj z
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, ← map_sub, norm_mul, norm_I, one_mul,
      norm_conj]

/-- The reflection `(z, t) ↦ (i z̄, t)` of hyperbolic 3-space in the vertical plane over the line
`Re z = Im z`. -/
def diagRefl : UpperHalfSpace ≃ᵢ UpperHalfSpace := planar diagReflPlane

/-- The complex coordinate of the image of a point under the reflection `diagRefl`. -/
theorem diagRefl_apply_z (p : UpperHalfSpace) : (diagRefl p).z = I * conj p.z := rfl

/-- The reflection `diagRefl` keeps heights. -/
theorem diagRefl_apply_t (p : UpperHalfSpace) : (diagRefl p).t = p.t := rfl

/-- The reflection `diagRefl` exchanges the first two Klein coordinates. -/
theorem kleinCoord_diagRefl (p : UpperHalfSpace) :
    kleinCoord (diagRefl p) = ![kleinCoord p 1, kleinCoord p 0, kleinCoord p 2] := by
  have hre : (I * conj p.z).re = p.z.im := by simp
  have him : (I * conj p.z).im = p.z.re := by simp
  have hN : normSq (I * conj p.z) = normSq p.z := by
    rw [map_mul, normSq_I, one_mul, normSq_conj]
  funext j
  fin_cases j
  · change 2 * (diagRefl p).z.re / (normSq (diagRefl p).z + (diagRefl p).t ^ 2 + 1) =
      2 * p.z.im / (normSq p.z + p.t ^ 2 + 1)
    rw [diagRefl_apply_z, diagRefl_apply_t, hre, hN]
  · change 2 * (diagRefl p).z.im / (normSq (diagRefl p).z + (diagRefl p).t ^ 2 + 1) =
      2 * p.z.re / (normSq p.z + p.t ^ 2 + 1)
    rw [diagRefl_apply_z, diagRefl_apply_t, him, hN]
  · change (normSq (diagRefl p).z + (diagRefl p).t ^ 2 - 1) /
        (normSq (diagRefl p).z + (diagRefl p).t ^ 2 + 1) =
      (normSq p.z + p.t ^ 2 - 1) / (normSq p.z + p.t ^ 2 + 1)
    rw [diagRefl_apply_z, diagRefl_apply_t, hN]

/-- The isometry of hyperbolic 3-space that restricts to the gluing of the face `ε`: in Klein
coordinates it is the linear map `k ↦ (ε₂ k₁, -ε₀ ε₁ k₀, -ε₀ ε₁ ε₂ k₂)`. -/
def faceMap (ε : Fin 3 → ℤˣ) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  signFlip ![ε 2, -(ε 0 * ε 1), -(ε 0 * ε 1 * ε 2)] * diagRefl

/-- The Klein coordinates of the image of a point under the isometry `faceMap ε`. -/
theorem kleinCoord_faceMap (ε : Fin 3 → ℤˣ) (p : UpperHalfSpace) :
    kleinCoord (faceMap ε p) = ![((ε 2 : ℤ) : ℝ) * kleinCoord p 1,
      -(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 0,
      -(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 2] := by
  funext j
  rw [faceMap, IsometryEquiv.mul_apply, kleinCoord_signFlip, kleinCoord_diagRefl]
  fin_cases j
  · rfl
  · change (((-(ε 0 * ε 1) : ℤˣ) : ℤ) : ℝ) * kleinCoord p 0 = _
    rw [sign_cast_neg]
    rfl
  · change (((-(ε 0 * ε 1 * ε 2) : ℤˣ) : ℤ) : ℝ) * kleinCoord p 2 = _
    rw [sign_cast_neg]
    rfl

/-- The isometry `faceMap ε` maps the regular ideal octahedron into itself. -/
theorem faceMap_mem_idealOctahedron (ε : Fin 3 → ℤˣ) {p : UpperHalfSpace}
    (hp : p ∈ idealOctahedron) : faceMap ε p ∈ idealOctahedron := by
  change ∑ j, |kleinCoord p j| ≤ 1 at hp
  change ∑ j, |kleinCoord (faceMap ε p) j| ≤ 1
  rw [Fin.sum_univ_three] at hp ⊢
  rw [kleinCoord_faceMap]
  change |((ε 2 : ℤ) : ℝ) * kleinCoord p 1| + |-(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 0| +
    |-(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 2| ≤ 1
  rw [neg_mul, neg_mul, abs_neg, abs_neg, abs_sign_mul, abs_sign_mul, abs_sign_mul]
  linarith

/-- **The gluing of a face is the restriction of an isometry**: the gluing identifies each point
of the face `ε` of the octahedron with its image under the isometry `faceMap ε`. -/
theorem gluing_faceMap {a : ↥idealOctahedron} {ε : Fin 3 → ℤˣ}
    (h : (a : UpperHalfSpace) ∈ idealOctahedronFace ε) :
    Gluing a ⟨faceMap ε a, faceMap_mem_idealOctahedron ε a.2⟩ :=
  ⟨ε, h, kleinCoord_faceMap ε a⟩

/-- The isometry `faceMap ε` maps the face `ε` into the face `(ε₁ ε₂, -ε₁, -ε₀ ε₁)`. -/
theorem faceMap_mem_face {a : UpperHalfSpace} {ε : Fin 3 → ℤˣ} (h : a ∈ idealOctahedronFace ε) :
    faceMap ε a ∈ idealOctahedronFace (pairFace ε) := by
  have hb := (mem_face_iff ⟨a, h.1⟩ ε).1 h
  refine (mem_face_iff ⟨faceMap ε a, faceMap_mem_idealOctahedron ε h.1⟩ _).2 ?_
  have e0 := sign_mul_self (ε 0)
  have e1 := sign_mul_self (ε 1)
  have e2 := sign_mul_self (ε 2)
  change (((ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord (faceMap ε a) 0 +
    (((-ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord (faceMap ε a) 1 +
    (((-(ε 0 * ε 1) : ℤˣ) : ℤ) : ℝ) * kleinCoord (faceMap ε a) 2 = 1
  rw [kleinCoord_faceMap]
  change (((ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * (((ε 2 : ℤ) : ℝ) * kleinCoord a 1) +
    (((-ε 1 : ℤˣ) : ℤ) : ℝ) * (-(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord a 0) +
    (((-(ε 0 * ε 1) : ℤˣ) : ℤ) : ℝ) * (-(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord a 2) = 1
  rw [sign_cast_mul, sign_cast_neg, sign_cast_neg, sign_cast_mul, sign_cast_mul, sign_cast_mul]
  change ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 + ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 +
    ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 = 1 at hb
  linear_combination hb + ((ε 1 : ℤ) : ℝ) * kleinCoord a 1 * e2 +
    ((ε 0 : ℤ) : ℝ) * kleinCoord a 0 * e1 +
    ((ε 2 : ℤ) : ℝ) * kleinCoord a 2 * (((ε 0 : ℤ) : ℝ) * ((ε 0 : ℤ) : ℝ) * e1 + e0)

/-- A point of the face `ε` none of whose Klein coordinates vanishes is glued to its image under
the isometry `faceMap ε` and to no other point. -/
theorem eq_faceMap_of_gluing {a b : ↥idealOctahedron} {ε : Fin 3 → ℤˣ}
    (ha : (a : UpperHalfSpace) ∈ idealOctahedronFace ε) (hz : ∀ j, kleinCoord a j ≠ 0)
    (h : Gluing a b) : (b : UpperHalfSpace) = faceMap ε a :=
  congrArg Subtype.val (gluing_unique hz h (gluing_faceMap ha))

/-- The isometry `faceMap ε` is a Euclidean isometry of the Klein model: it keeps the Euclidean
distances of the Klein coordinates. -/
theorem sum_sq_kleinCoord_faceMap_sub (ε : Fin 3 → ℤˣ) (p q : UpperHalfSpace) :
    ∑ j, (kleinCoord (faceMap ε p) j - kleinCoord (faceMap ε q) j) ^ 2 =
      ∑ j, (kleinCoord p j - kleinCoord q j) ^ 2 := by
  have e2 := sign_mul_self (ε 2)
  have e01 := sign_mul_self (ε 0 * ε 1)
  have e012 := sign_mul_self (ε 0 * ε 1 * ε 2)
  rw [kleinCoord_faceMap, kleinCoord_faceMap, Fin.sum_univ_three, Fin.sum_univ_three]
  change (((ε 2 : ℤ) : ℝ) * kleinCoord p 1 - ((ε 2 : ℤ) : ℝ) * kleinCoord q 1) ^ 2 +
    (-(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 0 -
      -(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord q 0) ^ 2 +
    (-(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 2 -
      -(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * kleinCoord q 2) ^ 2 = _
  linear_combination (kleinCoord p 1 - kleinCoord q 1) ^ 2 * e2 +
    (kleinCoord p 0 - kleinCoord q 0) ^ 2 * e01 + (kleinCoord p 2 - kleinCoord q 2) ^ 2 * e012

/-- On the plane of the face `(-1, 1, 1)`, the vertical plane over the line `Im z = Re z + 1`,
the isometry `faceMap (-1, 1, 1)` is the translation `z ↦ z + 1 - i`. -/
theorem translation_eq_faceMap {p : UpperHalfSpace}
    (h : p ∈ idealOctahedronFace ![-1, 1, 1]) :
    translation (1 - I) p = faceMap ![-1, 1, 1] p := by
  have hN := normSq_add_sq_pos p
  have hs := (mem_face_iff ⟨p, h.1⟩ _).1 h
  change (((-1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 0 + (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 1 +
    (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 2 = 1 at hs
  rw [kleinCoord_zero, kleinCoord_one, kleinCoord_two] at hs
  have him : p.z.im = p.z.re + 1 := by
    field_simp at hs
    push_cast at hs
    linarith
  have hre' : (p.z + (1 - I)).re = p.z.im := by
    simp [him]
  have him' : (p.z + (1 - I)).im = p.z.re := by
    simp [him]
  have hN' : normSq (p.z + (1 - I)) = normSq p.z := by
    rw [normSq_apply, normSq_apply, hre', him']
    ring
  apply kleinCoord_injective
  rw [kleinCoord_faceMap]
  funext j
  fin_cases j
  · change 2 * (translation (1 - I) p).z.re /
        (normSq (translation (1 - I) p).z + (translation (1 - I) p).t ^ 2 + 1) =
      (((1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 1
    rw [translation_apply_z, translation_apply_t, hre', hN', kleinCoord_one]
    norm_num
  · change 2 * (translation (1 - I) p).z.im /
        (normSq (translation (1 - I) p).z + (translation (1 - I) p).t ^ 2 + 1) =
      -((((-1 : ℤˣ) * 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 0
    rw [translation_apply_z, translation_apply_t, him', hN', kleinCoord_zero]
    norm_num
  · change (normSq (translation (1 - I) p).z + (translation (1 - I) p).t ^ 2 - 1) /
        (normSq (translation (1 - I) p).z + (translation (1 - I) p).t ^ 2 + 1) =
      -((((-1 : ℤˣ) * 1 * 1 : ℤˣ) : ℤ) : ℝ) * kleinCoord p 2
    rw [translation_apply_z, translation_apply_t, hN', kleinCoord_two]
    norm_num

/-! ### Glued points with rational coordinates -/

/-- A criterion for the gluing of two points in terms of their Klein coordinates. -/
theorem gluing_mk_of_kleinCoord {p q : UpperHalfSpace} {hp : p ∈ idealOctahedron}
    {hq : q ∈ idealOctahedron} {k l : Fin 3 → ℝ} (ε : Fin 3 → ℤˣ) (hk : kleinCoord p = k)
    (hl : kleinCoord q = l)
    (hs : ((ε 0 : ℤ) : ℝ) * k 0 + ((ε 1 : ℤ) : ℝ) * k 1 + ((ε 2 : ℤ) : ℝ) * k 2 = 1)
    (h0 : l 0 = ((ε 2 : ℤ) : ℝ) * k 1)
    (h1 : l 1 = -(((ε 0 : ℤ) : ℝ) * ((ε 1 : ℤ) : ℝ)) * k 0)
    (h2 : l 2 = -(((ε 0 : ℤ) : ℝ) * ((ε 1 : ℤ) : ℝ) * ((ε 2 : ℤ) : ℝ)) * k 2) :
    Gluing ⟨p, hp⟩ ⟨q, hq⟩ := by
  subst hk
  subst hl
  exact (gluing_iff _ _).2 ⟨ε, hs, h0, h1, h2⟩

/-- **Four pairs of glued points**, one for each pair of faces: the gluing identifies the points
with the Klein coordinates `(-2, 2, 1) / 5` and `(2, -2, 1) / 5`, the points `(-2, -2, 1) / 5`
and `(-2, 2, -1) / 5`, the points `(-2, -2, -1) / 5` and `(2, 2, -1) / 5`, and the points
`(2, -2, -1) / 5` and `(2, 2, 1) / 5`. -/
theorem gluing_facePoints :
    Gluing ⟨mk (-1 / 2 + 1 / 2 * I) 1 one_pos, facePoints_mem.1⟩
      ⟨mk (1 / 2 - 1 / 2 * I) 1 one_pos, facePoints_mem.2.1⟩ ∧
    Gluing ⟨mk (-1 / 2 - 1 / 2 * I) 1 one_pos, facePoints_mem.2.2.1⟩
      ⟨mk (-1 / 3 + 1 / 3 * I) (2 / 3) (by norm_num), facePoints_mem.2.2.2.1⟩ ∧
    Gluing ⟨mk (-1 / 3 - 1 / 3 * I) (2 / 3) (by norm_num), facePoints_mem.2.2.2.2.1⟩
      ⟨mk (1 / 3 + 1 / 3 * I) (2 / 3) (by norm_num), facePoints_mem.2.2.2.2.2.1⟩ ∧
    Gluing ⟨mk (1 / 3 - 1 / 3 * I) (2 / 3) (by norm_num), facePoints_mem.2.2.2.2.2.2.1⟩
      ⟨mk (1 / 2 + 1 / 2 * I) 1 one_pos, facePoints_mem.2.2.2.2.2.2.2⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := kleinCoord_facePoints
  refine ⟨gluing_mk_of_kleinCoord ![-1, 1, 1] h1 h2 ?_ ?_ ?_ ?_,
    gluing_mk_of_kleinCoord ![-1, -1, 1] h3 h4 ?_ ?_ ?_ ?_,
    gluing_mk_of_kleinCoord ![-1, -1, -1] h5 h6 ?_ ?_ ?_ ?_,
    gluing_mk_of_kleinCoord ![1, -1, -1] h7 h8 ?_ ?_ ?_ ?_⟩ <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num

/-- None of the Klein coordinates `(±2, ±2, ±1) / 5` vanishes. -/
theorem facePoints_ne_zero :
    (∀ j, kleinCoord (mk (-1 / 2 + 1 / 2 * I) 1 one_pos) j ≠ 0) ∧
    (∀ j, kleinCoord (mk (-1 / 2 - 1 / 2 * I) 1 one_pos) j ≠ 0) := by
  obtain ⟨h1, -, h3, -⟩ := kleinCoord_facePoints
  rw [h1, h3]
  constructor <;> intro j <;> fin_cases j <;> norm_num

/-! ### The quarter turn about the axis -/

/-- The quarter turn `(z, t) ↦ (i z, t)` of hyperbolic 3-space about the axis through the ideal
points `0` and `∞`. -/
def quarterTurn : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  planar (rotation (Circle.exp (π / 2))).toIsometryEquiv

/-- The complex coordinate of the image of a point under the quarter turn. -/
theorem quarterTurn_apply_z (p : UpperHalfSpace) : (quarterTurn p).z = I * p.z := by
  change (rotation (Circle.exp (π / 2))) p.z = I * p.z
  rw [rotation_apply, Circle.coe_exp, exp_mul_I, ofReal_div, ofReal_ofNat]
  simp

/-- The quarter turn keeps heights. -/
theorem quarterTurn_apply_t (p : UpperHalfSpace) : (quarterTurn p).t = p.t := rfl

/-- The quarter turn of the point `(z, t)` is the point `(i z, t)`. -/
theorem quarterTurn_mk (z : ℂ) (t : ℝ) (ht : 0 < t) : quarterTurn (mk z t ht) = mk (I * z) t ht :=
  UpperHalfSpace.ext (by rw [quarterTurn_apply_z, mk_z, mk_z])
    (by rw [quarterTurn_apply_t, mk_t, mk_t])

/-- The quarter turn in Klein coordinates: `k ↦ (-k₁, k₀, k₂)`. -/
theorem kleinCoord_quarterTurn (p : UpperHalfSpace) :
    kleinCoord (quarterTurn p) = ![-kleinCoord p 1, kleinCoord p 0, kleinCoord p 2] := by
  have hre : (I * p.z).re = -p.z.im := by simp
  have him : (I * p.z).im = p.z.re := by simp
  have hN : normSq (I * p.z) = normSq p.z := by
    rw [map_mul, normSq_I, one_mul]
  funext j
  fin_cases j
  · change 2 * (quarterTurn p).z.re / (normSq (quarterTurn p).z + (quarterTurn p).t ^ 2 + 1) =
      -(2 * p.z.im / (normSq p.z + p.t ^ 2 + 1))
    rw [quarterTurn_apply_z, quarterTurn_apply_t, hre, hN]
    ring
  · change 2 * (quarterTurn p).z.im / (normSq (quarterTurn p).z + (quarterTurn p).t ^ 2 + 1) =
      2 * p.z.re / (normSq p.z + p.t ^ 2 + 1)
    rw [quarterTurn_apply_z, quarterTurn_apply_t, him, hN]
  · change (normSq (quarterTurn p).z + (quarterTurn p).t ^ 2 - 1) /
        (normSq (quarterTurn p).z + (quarterTurn p).t ^ 2 + 1) =
      (normSq p.z + p.t ^ 2 - 1) / (normSq p.z + p.t ^ 2 + 1)
    rw [quarterTurn_apply_z, quarterTurn_apply_t, hN]

/-- The quarter turn maps the regular ideal octahedron onto itself. -/
theorem quarterTurn_mem_idealOctahedron_iff (p : UpperHalfSpace) :
    quarterTurn p ∈ idealOctahedron ↔ p ∈ idealOctahedron := by
  change ∑ j, |kleinCoord (quarterTurn p) j| ≤ 1 ↔ ∑ j, |kleinCoord p j| ≤ 1
  rw [Fin.sum_univ_three, Fin.sum_univ_three, kleinCoord_quarterTurn]
  change |-kleinCoord p 1| + |kleinCoord p 0| + |kleinCoord p 2| ≤ 1 ↔ _
  rw [abs_neg, add_comm |kleinCoord p 1|]

/-- **The gluing is not invariant under the quarter turn**: the quarter turn takes the glued
points with the Klein coordinates `(-2, 2, 1) / 5` and `(2, -2, 1) / 5` to the points
`(-2, -2, 1) / 5` and `(2, 2, 1) / 5`, which the gluing does not identify. -/
theorem not_eqvGen_gluing_quarterTurn :
    ¬ Relation.EqvGen Gluing
      ⟨mk (-1 / 2 - 1 / 2 * I) 1 one_pos, facePoints_mem.2.2.1⟩
      ⟨mk (1 / 2 + 1 / 2 * I) 1 one_pos, facePoints_mem.2.2.2.2.2.2.2⟩ := by
  intro h
  obtain ⟨-, -, h3, h4, -, -, -, h8⟩ := kleinCoord_facePoints
  rcases (eqvGen_gluing_iff_of_ne_zero facePoints_ne_zero.2 gluing_facePoints.2.1 _).1 h with
    e | e
  · have e' := congrFun (congrArg kleinCoord (congrArg Subtype.val e)) 0
    rw [h8, h3] at e'
    norm_num at e'
  · have e' := congrFun (congrArg kleinCoord (congrArg Subtype.val e)) 0
    rw [h8, h4] at e'
    norm_num at e'

/-! ### Structures obtained from the octahedron -/

section Structure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- The octahedron of a structure obtained from it may be moved by an element of the group of
the structure. -/
theorem isOctahedronGluing_mul_left (h : IsOctahedronGluing S g)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) : IsOctahedronGluing S (γ * g) := by
  refine ⟨fun x => ?_, fun a b => ?_⟩
  · obtain ⟨a, ha⟩ := h.1 x
    exact ⟨a, (S.proj_apply_of_mem hγ (g a)).trans ha⟩
  · rw [← h.2 a b]
    change S.proj (γ (g a)) = S.proj (γ (g b)) ↔ _
    rw [S.proj_apply_of_mem hγ, S.proj_apply_of_mem hγ]

/-- In a structure obtained from the octahedron, an element of the group other than the identity
maps the place of a point of a face to the place of the point to which it is glued. -/
theorem exists_mem_Γ_of_gluing (h : IsOctahedronGluing S g) {a b : ↥idealOctahedron}
    (hab : Gluing a b) : ∃ γ ∈ S.Γ, γ ≠ 1 ∧ γ (g a) = g b := by
  obtain ⟨γ, hγ, e⟩ := S.proj_eq_iff_exists_mem.1 ((h.2 a b).2 (Relation.EqvGen.rel _ _ hab))
  refine ⟨γ, hγ, ?_, e⟩
  rintro rfl
  have : a = b := Subtype.ext (g.injective e)
  rw [this] at hab
  exact not_gluing_self b hab

/-- The octahedron of a structure obtained from it, turned by a quarter turn about its axis,
does not give the structure: the pattern of the gluing is not invariant under the turn. -/
theorem not_isOctahedronGluing_mul_quarterTurn (h : IsOctahedronGluing S g) :
    ¬ IsOctahedronGluing S (g * quarterTurn) := by
  intro h'
  have e1 : quarterTurn (mk (-1 / 2 + 1 / 2 * I) 1 one_pos) =
      mk (-1 / 2 - 1 / 2 * I) 1 one_pos := by
    rw [quarterTurn_mk]
    congr 1
    linear_combination (1 / 2 : ℂ) * I_sq
  have e2 : quarterTurn (mk (1 / 2 - 1 / 2 * I) 1 one_pos) = mk (1 / 2 + 1 / 2 * I) 1 one_pos := by
    rw [quarterTurn_mk]
    congr 1
    linear_combination (-1 / 2 : ℂ) * I_sq
  have h1 := (h'.2 _ _).2 (Relation.EqvGen.rel _ _ gluing_facePoints.1)
  change S.proj (g (quarterTurn (mk (-1 / 2 + 1 / 2 * I) 1 one_pos))) =
    S.proj (g (quarterTurn (mk (1 / 2 - 1 / 2 * I) 1 one_pos))) at h1
  rw [e1, e2] at h1
  exact not_eqvGen_gluing_quarterTurn ((h.2 ⟨_, facePoints_mem.2.2.1⟩
    ⟨_, facePoints_mem.2.2.2.2.2.2.2⟩).1 h1)

/-- If the group of a structure contains the translation `z ↦ z + 1`, the octahedron in its
standard place does not give the structure: the translation maps the point `(-1/2, 2)` of the
interior of the octahedron to the point `(1/2, 2)` of the interior. -/
theorem not_isOctahedronGluing_one (hS : translation 1 ∈ S.Γ) : ¬ IsOctahedronGluing S 1 := by
  intro h
  obtain ⟨-, h2, h3⟩ := kleinCoord_innerPoints
  have e : translation 1 (mk (-1 / 2) 2 two_pos) = mk (1 / 2) 2 two_pos :=
    UpperHalfSpace.ext (by rw [translation_apply_z, mk_z, mk_z]; norm_num)
      (by rw [translation_apply_t, mk_t, mk_t])
  have h1 : S.proj ((1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) (mk (-1 / 2) 2 two_pos)) =
      S.proj ((1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) (mk (1 / 2) 2 two_pos)) :=
    S.proj_eq_iff_exists_mem.2 ⟨translation 1, hS, e⟩
  have ha : ∑ j, |kleinCoord (mk (-1 / 2) 2 two_pos) j| < 1 := by
    rw [h2, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num [abs_of_pos, abs_of_neg]
  have e' := (eqvGen_gluing_iff_eq (a := ⟨_, innerPoints_mem.2.1⟩) ha ⟨_, innerPoints_mem.2.2⟩).1
    ((h.2 ⟨_, innerPoints_mem.2.1⟩ ⟨_, innerPoints_mem.2.2⟩).1 h1)
  have e'' := congrFun (congrArg kleinCoord (congrArg Subtype.val e')) 0
  rw [h2, h3] at e''
  norm_num at e''

end Structure

end Hyperbolic.Whitehead

end
