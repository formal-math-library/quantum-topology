/-
The holonomy of an octahedral splitting has Gaussian integer entries.
-/
import Canon.KnotResurgence.OctahedralSplitting
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.Torsion.GaussianParity
import Canon.Torsion.Adjoint

/-!
# Gaussian holonomy of octahedral splittings

Put the six strands of a regular octahedron at `∞`, `0`, `1`, `(1 + I)/2`, `1 + I`, `I`, and those
of a mirrored one at the images under the reflection `x + I y ↦ x + I (1 - y)`.  These points are
lines of primitive vectors of Gaussian integers, two vertices of the octahedron are neighbours
exactly when their vectors form a basis, and the product of the three determinants of a face is
real at a truncation triangle and imaginary at a hexagon.  So two octahedra glued across a face
differ by an element of `SL(2, ℤ[I])`, and in suitable coordinates the holonomy lies there.

## Main results

* `FundamentalShadowLink.IsOctahedralSplitting.exists_gaussianPlacement`: the strands at Gaussian
  points, with transitions in `SL(2, ℤ[I])`.
* `FundamentalShadowLink.IsOctahedralSplitting.exists_gaussianHolonomy`: the adjoint of the
  holonomy is conjugate to a representation by parity triangular matrices of Gaussian integers.
-/

noncomputable section

open Matrix Equiv Hyperbolic
open scoped MatrixGroups

namespace FundamentalShadowLink.GaussianPlacement

/-- The vectors of the six strands of an octahedron of either orientation. -/
def corner : Bool → Fin 6 → Fin 2 → GaussianInt
  | true => ![![1, 0], ![0, 1], ![1, 1], ![1, ⟨1, -1⟩], ![⟨1, 1⟩, 1], ![⟨0, 1⟩, 1]]
  | false => ![![1, 0], ![⟨0, 1⟩, 1], ![⟨1, 1⟩, 1], ![1, ⟨1, -1⟩], ![1, 1], ![0, 1]]

/-- The determinant of two vectors. -/
def area {R : Type*} [CommRing R] (u v : Fin 2 → R) : R :=
  u 0 * v 1 - u 1 * v 0

/-- The product of the determinants of the sides of a triangle of vectors. -/
def colour {R : Type*} [CommRing R] (u v w : Fin 2 → R) : R :=
  area u v * area v w * area w u

/-- The vertices of the octahedron as unit vectors on three axes. -/
def axisVec : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]

/-- Six times the signed volume of four points. -/
def volume (v : Fin 4 → Fin 3 → ℤ) : ℤ :=
  (v 1 0 - v 0 0) * ((v 2 1 - v 0 1) * (v 3 2 - v 0 2) - (v 2 2 - v 0 2) * (v 3 1 - v 0 1)) -
    (v 1 1 - v 0 1) * ((v 2 0 - v 0 0) * (v 3 2 - v 0 2) - (v 2 2 - v 0 2) * (v 3 0 - v 0 0)) +
    (v 1 2 - v 0 2) * ((v 2 0 - v 0 0) * (v 3 1 - v 0 1) - (v 2 1 - v 0 1) * (v 3 0 - v 0 0))

/-- The orientation in which four strands are numbered positively. -/
def orientation (w : Fin 4 → Fin 6) : Bool :=
  decide (volume (axisVec ∘ w) < 0)

/-- The first end of a diagonal. -/
def diagonalEnd (d : Fin 3) : Fin 6 :=
  Fin.castLE (by decide) d

/-- The strands at the vertices of the tetrahedron `k` around the diagonal `d`. -/
def vertices (d : Fin 3) (k : Fin 4) : Finset (Fin 6) :=
  {diagonalEnd d, diagonalEnd d + 3, equator (diagonalEnd d) k, equator (diagonalEnd d) (k + 1)}

/-- A permutation of the points multiplies the volume by its sign. -/
theorem volume_comp (σ : Perm (Fin 4)) :
    ∀ v : Fin 4 → Fin 3 → ℤ, volume (v ∘ σ) = (Perm.sign σ : ℤ) * volume v := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    intro v
    have h : volume (v ∘ swap x y) = -volume v := by
      fin_cases x <;> fin_cases y <;> simp [volume, swap_apply_def] at hxy ⊢ <;> ring
    have := ih (v ∘ swap x y)
    rw [Function.comp_assoc] at this
    rw [Perm.coe_mul, this, h, Perm.sign_mul, Perm.sign_swap hxy]
    simp

/-- The vertices of a tetrahedron determine it. -/
theorem vertices_injective : ∀ d, Function.Injective (vertices d) := by
  unfold Function.Injective
  decide +kernel

/-- Two vertices of a tetrahedron are opposite only as ends of the diagonal. -/
theorem diagonal_of_opposite : ∀ d k, ∀ x ∈ vertices d k, x + 3 ∈ vertices d k →
    x = diagonalEnd d ∨ x = diagonalEnd d + 3 := by
  decide +kernel

/-- The vertex beyond a side through the diagonal is opposite to the one before it. -/
theorem eq_add_three_of_beside : ∀ d k k', ∀ x ∈ vertices d k, x ≠ diagonalEnd d →
    x ≠ diagonalEnd d + 3 → ∀ y ∈ vertices d k', y ∉ vertices d k →
      (vertices d k).erase x ⊆ vertices d k' → y = x + 3 := by
  decide +kernel

/-- The strands at a corner are pairwise neighbours. -/
theorem not_opposite_strandsAt : ∀ i, ∀ x ∈ strandsAt i, x + 3 ∉ strandsAt i := by
  decide +kernel

/-- The strands at a corner are three. -/
theorem card_strandsAt : ∀ i, (strandsAt i).card = 3 := by
  decide +kernel

/-- **Reflection in a square through the diagonal reverses the orientation.** -/
theorem volume_update_aux : ∀ d k, ∀ x₀ ∈ vertices d k, ∀ x₁ ∈ vertices d k, x₁ ≠ x₀ →
    ∀ x₂ ∈ vertices d k, x₂ ≠ x₀ → x₂ ≠ x₁ → ∀ x₃ ∈ vertices d k, x₃ ≠ x₀ → x₃ ≠ x₁ → x₃ ≠ x₂ →
      ∀ a : Fin 4, ![x₀, x₁, x₂, x₃] a ≠ diagonalEnd d →
        ![x₀, x₁, x₂, x₃] a ≠ diagonalEnd d + 3 →
          volume (axisVec ∘ Function.update ![x₀, x₁, x₂, x₃] a (![x₀, x₁, x₂, x₃] a + 3)) =
            -volume (axisVec ∘ ![x₀, x₁, x₂, x₃]) ∧ volume (axisVec ∘ ![x₀, x₁, x₂, x₃]) ≠ 0 := by
  decide +kernel

/-- The numerators of the three shapes with a right angle. -/
def shapeNum : Fin 3 → GaussianInt :=
  ![⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]

/-- The denominators of the three shapes with a right angle. -/
def shapeDen : Fin 3 → GaussianInt :=
  ![1, 1, 2]

/-- **The strands have the cross-ratio of the shape** in their orientation. -/
theorem shape_aux : ∀ d k, ∀ x₀ ∈ vertices d k, ∀ x₁ ∈ vertices d k, x₁ ≠ x₀ →
    ∀ x₂ ∈ vertices d k, x₂ ≠ x₀ → x₂ ≠ x₁ → ∀ x₃ ∈ vertices d k, x₃ ≠ x₀ → x₃ ≠ x₁ → x₃ ≠ x₂ →
      ∀ (a b : Fin 4) (hab : a ≠ b), ![x₀, x₁, x₂, x₃] a = diagonalEnd d →
        ![x₀, x₁, x₂, x₃] b = diagonalEnd d + 3 →
          let u := corner (orientation ![x₀, x₁, x₂, x₃]) ∘ ![x₀, x₁, x₂, x₃]
          let j := TuraevViro.TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair hab⟩
          shapeDen j * (area (u 3) (u 1) * area (u 0) (u 2)) =
            shapeNum j * (area (u 0) (u 3) * area (u 2) (u 1)) := by
  decide +kernel

/-- Different strands have independent vectors. -/
theorem area_ne_zero : ∀ e x y, x ≠ y → area (corner e x) (corner e y) ≠ 0 := by
  decide +kernel

open Classical in
/-- **The colour of a face** is real at a truncation triangle and imaginary at a hexagon. -/
theorem colour_sq : ∀ e x y w, x ≠ y → x ≠ w → y ≠ w → y ≠ x + 3 → w ≠ x + 3 → w ≠ y + 3 →
    colour (corner e x) (corner e y) (corner e w) ^ 2 =
      if ∃ i, ({x, y, w} : Finset (Fin 6)) = strandsAt i then 1 else -1 := by
  intro e x y w
  have key : ∀ e x y w, x ≠ y → x ≠ w → y ≠ w → y ≠ x + 3 → w ≠ x + 3 → w ≠ y + 3 →
      (({x, y, w} : Finset (Fin 6)) ∈ Finset.univ.image strandsAt →
        colour (corner e x) (corner e y) (corner e w) ^ 2 = 1) ∧
      (({x, y, w} : Finset (Fin 6)) ∉ Finset.univ.image strandsAt →
        colour (corner e x) (corner e y) (corner e w) ^ 2 = -1) := by
    decide +kernel
  intro h₁ h₂ h₃ h₄ h₅ h₆
  have h := key e x y w h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Finset.mem_image, Finset.mem_univ, true_and, @eq_comm _ (strandsAt _)] at h
  split_ifs with hi
  exacts [h.1 hi, h.2 hi]

/-- A vector of Gaussian integers as a complex vector. -/
def castVec (u : Fin 2 → GaussianInt) : Fin 2 → ℂ :=
  fun i => (u i : ℂ)

/-- The point at infinity on the line of a vector. -/
def linePoint (v : Fin 2 → ℂ) : OnePoint ℂ :=
  DecoratedSimplex.pointOf (v 0, v 1)

/-- Determinants of Gaussian vectors are those of the complex ones. -/
theorem area_castVec (u v : Fin 2 → GaussianInt) :
    area (castVec u) (castVec v) = ((area u v : GaussianInt) : ℂ) := by
  simp [area, castVec]

/-- Vectors on one line have one point. -/
theorem linePoint_eq_of_area {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : area u v = 0) :
    linePoint u = linePoint v := by
  simp only [area, sub_eq_zero] at h
  simp only [linePoint, DecoratedSimplex.pointOf]
  by_cases hu1 : u 1 = 0
  · rw [if_pos hu1, if_pos]
    rw [hu1, zero_mul, mul_eq_zero] at h
    refine h.resolve_left fun h0 => hu (funext fun i => ?_)
    fin_cases i <;> assumption
  · by_cases hv1 : v 1 = 0
    · rw [hv1, mul_zero, eq_comm, mul_eq_zero] at h
      refine absurd (funext fun i => ?_) hv
      fin_cases i
      exacts [h.resolve_left hu1, hv1]
    · rw [if_neg hu1, if_neg hv1, (div_eq_div_iff hu1 hv1).2 (h.trans (mul_comm _ _))]

/-- Vectors with one point are on one line. -/
theorem area_eq_of_linePoint {u v : Fin 2 → ℂ} (h : linePoint u = linePoint v) :
    area u v = 0 := by
  by_contra h0
  exact DecoratedSimplex.pointOf_ne (u := (u 0, u 1)) (v := (v 0, v 1)) h0 h

/-- The action at infinity on the points of vectors. -/
theorem moebius_linePoint (g : SL(2, ℂ)) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    moebiusAtInfinity g (linePoint v) = linePoint ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  classical
  have hg := g.2
  rw [Matrix.det_fin_two] at hg
  simp only [linePoint, DecoratedSimplex.pointOf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> assumption)
    rw [if_pos h1]
    simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_infty_eq_ite, h1, h0,
      mul_div_mul_right]
  · rw [if_neg h1]
    simp only [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_some_eq_ite]
    have e : ∀ a b : ℂ, a * (v 0 / v 1) + b = (a * v 0 + b * v 1) / v 1 := fun a b => by
      field_simp
    simp [e, div_eq_zero_iff, h1, div_div_div_cancel_right₀]

/-- An invertible matrix takes no vector but zero to zero. -/
theorem mulVec_ne_zero (g : SL(2, ℂ)) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ≠ 0 := fun e => hv <| by
  have h := congrArg (((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ·) e
  simp only [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact h

/-- A transformation that fixes three points is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_fixes {g : SL(2, ℂ)} {u v w : Fin 2 → ℂ} (huv : area u v ≠ 0)
    (hvw : area v w ≠ 0) (hwu : area w u ≠ 0) (h : ∀ x, x = u ∨ x = v ∨ x = w →
      moebiusAtInfinity g (linePoint x) = linePoint x) :
    g = 1 ∨ g = -1 := by
  have hne : ∀ x y : Fin 2 → ℂ, area x y ≠ 0 → x ≠ 0 ∧ y ≠ 0 := fun x y h =>
    ⟨fun e => h (by simp [e, area]), fun e => h (by simp [e, area])⟩
  have hfix : ∀ x, x = u ∨ x = v ∨ x = w →
      area ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) x = 0 := fun x hx => by
    refine area_eq_of_linePoint ((moebius_linePoint g ?_).symm.trans (h x hx))
    rcases hx with rfl | rfl | rfl
    exacts [(hne _ _ huv).1, (hne _ _ huv).2, (hne _ _ hvw).2]
  have e : ∀ x, area ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) x =
      -g 1 0 * x 0 * x 0 + (g 0 0 - g 1 1) * x 0 * x 1 + g 0 1 * x 1 * x 1 := fun x => by
    simp only [area, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hu := (e u).symm.trans (hfix u (Or.inl rfl))
  have hv := (e v).symm.trans (hfix v (Or.inr (Or.inl rfl)))
  have hw := (e w).symm.trans (hfix w (Or.inr (Or.inr rfl)))
  have hd := mul_ne_zero (mul_ne_zero huv hvw) hwu
  simp only [area] at hd
  have hc : g 1 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination (v 1 * w 1 * (v 0 * w 1 - v 1 * w 0)) * hu +
      (w 1 * u 1 * (w 0 * u 1 - w 1 * u 0)) * hv + (u 1 * v 1 * (u 0 * v 1 - u 1 * v 0)) * hw
  have hb : g 0 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination (-(v 0 * w 0 * (v 0 * w 1 - v 1 * w 0))) * hu +
      (-(w 0 * u 0 * (w 0 * u 1 - w 1 * u 0))) * hv +
      (-(u 0 * v 0 * (u 0 * v 1 - u 1 * v 0))) * hw
  have ha : g 0 0 = g 1 1 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hd)
    linear_combination ((v 0 * w 1 + v 1 * w 0) * (v 0 * w 1 - v 1 * w 0)) * hu +
      ((w 0 * u 1 + w 1 * u 0) * (w 0 * u 1 - w 1 * u 0)) * hv +
      ((u 0 * v 1 + u 1 * v 0) * (u 0 * v 1 - u 1 * v 0)) * hw
  have hg := g.2
  rw [Matrix.det_fin_two, hc, hb, ha, mul_zero, sub_zero] at hg
  rcases mul_self_eq_one_iff.1 hg with h1 | h1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, h1]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, h1]

/-- A transformation carries three lines with a basis of vectors to three others of one colour. -/
theorem exists_special_mulVec {R : Type*} [CommRing R] (u u' : Fin 3 → Fin 2 → R) (c qi : R)
    (hq : colour (u 0) (u 1) (u 2) * qi = 1)
    (hc : c ^ 2 * colour (u' 0) (u' 1) (u' 2) = colour (u 0) (u 1) (u 2)) :
    ∃ N : Matrix.SpecialLinearGroup (Fin 2) R,
      ∀ j, area ((N : Matrix (Fin 2) (Fin 2) R) *ᵥ u j) (u' j) = 0 := by
  let s := qi * c * area (u' 2) (u' 1) * area (u 0) (u 2)
  let t := qi * c * area (u' 0) (u' 2) * area (u 2) (u 1)
  let A : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i => ![s * u' 0 i * u 1 1 - t * u' 1 i * u 0 1,
      t * u' 1 i * u 0 0 - s * u' 0 i * u 1 0]
  have hdet : A.det = 1 := by
    simp only [colour, area] at hq hc
    rw [Matrix.det_fin_two]
    simp only [A, s, t, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, area]
    linear_combination ((u 0 0 * u 1 1 - u 0 1 * u 1 0) * (u 1 0 * u 2 1 - u 1 1 * u 2 0) *
      (u 2 0 * u 0 1 - u 2 1 * u 0 0) * qi + 1) * hq +
      (qi * qi * ((u 0 0 * u 1 1 - u 0 1 * u 1 0) * (u 1 0 * u 2 1 - u 1 1 * u 2 0) *
        (u 2 0 * u 0 1 - u 2 1 * u 0 0))) * hc
  have h : area (A *ᵥ u 0) (u' 0) = 0 ∧ area (A *ᵥ u 1) (u' 1) = 0 ∧
      area (A *ᵥ u 2) (u' 2) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [A, s, t, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, area] <;> ring
  refine ⟨⟨A, hdet⟩, fun j => ?_⟩
  fin_cases j
  exacts [h.1, h.2.1, h.2.2]

/-- The adjoint matrix over a ring. -/
def adjointMatrix {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![g 0 0 ^ 2, -2 * g 0 0 * g 0 1, -g 0 1 ^ 2;
    -(g 0 0 * g 1 0), g 0 0 * g 1 1 + g 0 1 * g 1 0, g 0 1 * g 1 1;
    -g 1 0 ^ 2, 2 * g 1 0 * g 1 1, g 1 1 ^ 2]

/-- The map of Gaussian to complex matrices of determinant one. -/
abbrev castSL : SL(2, GaussianInt) →* SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map GaussianInt.toComplex

/-- The adjoint matrix of a Gaussian matrix is the adjoint of the complex one. -/
theorem map_adjointMatrix (N : SL(2, GaussianInt)) :
    (adjointMatrix (N : Matrix (Fin 2) (Fin 2) GaussianInt)).map GaussianInt.toComplex =
      adjointMatrixHom (castSL N) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjointMatrix, adjointMatrixHom, castSL, map_ofNat]

/-- **The adjoint matrices of `SL(2, ℤ[I])` are parity triangular.** -/
theorem isParityTriangular_adjointMatrix (N : SL(2, GaussianInt)) :
    Torsion.IsParityTriangular ![false, true, false] ![false, true, false]
      (adjointMatrix (N : Matrix (Fin 2) (Fin 2) GaussianInt)) := by
  have hN := N.2
  rw [Matrix.det_fin_two] at hN
  set g := (N : Matrix (Fin 2) (Fin 2) GaussianInt)
  have hsq : ∀ x : GaussianInt, x ^ 2 ∈ Torsion.evenImSubring := fun x =>
    Torsion.mem_evenImSubring.2 ⟨x.re * x.im, by rw [sq, Zsqrtd.im_mul]; ring⟩
  have hbc : g 0 0 * g 1 1 + g 0 1 * g 1 0 ∈ Torsion.evenImSubring := by
    rw [show g 0 0 * g 1 1 + g 0 1 * g 1 0 = 1 + 2 * (g 0 1 * g 1 0) by
      linear_combination hN]
    exact add_mem (one_mem _) (Torsion.mem_evenImSubring_of_two_dvd (dvd_mul_right 2 _))
  constructor
  · intro a b ha hb
    fin_cases a <;> fin_cases b <;> simp at ha hb <;>
      simp [adjointMatrix, mul_assoc]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp [adjointMatrix, g, hsq, hbc]

/-- The shape of four strands around a diagonal in the cross-ratio of their vectors. -/
theorem shape_mul_area {d : Fin 3} {k : Fin 4} {w : Fin 4 → Fin 6} (hw : Function.Injective w)
    (himage : Finset.univ.image w = vertices d k) {z : ℂ}
    (hz : ∀ a b (hab : a ≠ b), w a = diagonalEnd d → w b = diagonalEnd d + 3 →
      z = rightAngleShape (TuraevViro.TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair hab⟩)) :
    let P := fun a => castVec (corner (orientation w) (w a))
    z * (area (P 2) (P 1) * area (P 0) (P 3)) = area (P 3) (P 1) * area (P 0) (P 2) := by
  intro P
  have hmem : ∀ a, w a ∈ vertices d k := fun a =>
    himage ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hne : ∀ {a b}, a ≠ b → w a ≠ w b := fun h => hw.ne h
  have heta : ![w 0, w 1, w 2, w 3] = w := funext fun a => by fin_cases a <;> rfl
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1
    (show diagonalEnd d ∈ Finset.univ.image w by rw [himage]; simp [vertices])
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1
    (show diagonalEnd d + 3 ∈ Finset.univ.image w by rw [himage]; simp [vertices])
  have hab : a ≠ b := fun e =>
    (by decide : ∀ x : Fin 6, x ≠ x + 3) _ ((ha.symm.trans (congrArg w e)).trans hb)
  have hs := shape_aux _ _ _ (hmem 0) _ (hmem 1) (hne (by decide)) _ (hmem 2) (hne (by decide))
    (hne (by decide)) _ (hmem 3) (hne (by decide)) (hne (by decide)) (hne (by decide)) a b hab
    (by rw [heta]; exact ha) (by rw [heta]; exact hb)
  simp only [heta] at hs
  replace hz := hz a b hab ha hb
  generalize TuraevViro.TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair hab⟩ = j at hs hz
  have h := congrArg GaussianInt.toComplex hs
  simp only [map_mul, Function.comp_apply, ← area_castVec] at h
  fin_cases j <;>
    simp [shapeNum, shapeDen, rightAngleShape, GaussianInt.toComplex_def', P, map_ofNat]
      at h hz ⊢ <;>
    rw [hz] <;> first | linear_combination -h | linear_combination (-1 / 2 : ℂ) * h

/-- A transformation carries `∞, 0, 1, z` to four points of the same cross-ratio. -/
theorem exists_frame {z : ℂ} {P : Fin 4 → Fin 2 → ℂ} (hP : ∀ a b, a ≠ b → area (P a) (P b) ≠ 0)
    (hz : z * (area (P 2) (P 1) * area (P 0) (P 3)) = area (P 3) (P 1) * area (P 0) (P 2)) :
    ∃ k : SL(2, ℂ), ∀ a,
      moebiusAtInfinity k (TuraevViro.GluedTetrahedra.idealVertices z a) = linePoint (P a) := by
  have hP0 : ∀ a, P a ≠ 0 := fun a e => by
    obtain ⟨b, hb⟩ := exists_ne a
    exact hP a b hb.symm (by simp [e, area])
  let la := area (P 2) (P 1)
  let mu := area (P 0) (P 2)
  have hdet : la * mu * area (P 0) (P 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hP _ _ (by decide)) (hP _ _ (by decide))) (hP _ _ (by decide))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (la * mu * area (P 0) (P 1))⁻¹ two_pos
  let k : SL(2, ℂ) := ⟨!![s * la * P 0 0, s * mu * P 1 0; s * la * P 0 1, s * mu * P 1 1], by
    rw [Matrix.det_fin_two_of]
    calc _ = s ^ 2 * (la * mu * area (P 0) (P 1)) := by simp only [area]; ring
      _ = 1 := by rw [hs, inv_mul_cancel₀ hdet]⟩
  refine ⟨k, fun a => ?_⟩
  let V : Fin 4 → Fin 2 → ℂ := ![![1, 0], ![0, 1], ![1, 1], ![z, 1]]
  have hV : TuraevViro.GluedTetrahedra.idealVertices z a = linePoint (V a) := by
    fin_cases a <;>
      simp [V, TuraevViro.GluedTetrahedra.idealVertices, linePoint, DecoratedSimplex.pointOf]
  have hV0 : V a ≠ 0 := fun e => by
    have h0 := congrFun e 0
    have h1 := congrFun e 1
    fin_cases a <;> simp [V] at h0 h1
  have harea : area ((k : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ V a) (P a) = 0 := by
    have ek : (k : Matrix (Fin 2) (Fin 2) ℂ) =
      !![s * la * P 0 0, s * mu * P 1 0; s * la * P 0 1, s * mu * P 1 1] := rfl
    fin_cases a <;>
      simp only [ek, V, area, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', la, mu,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hz ⊢
    · ring
    · ring
    · ring
    · linear_combination s * hz
  rw [hV, moebius_linePoint k hV0, linePoint_eq_of_area (mulVec_ne_zero k hV0) (hP0 a) harea]

/-- Two faces of one kind differ by an element of `SL(2, ℤ[I])`. -/
theorem exists_special_of_faces (e e' : Bool) {x y : Fin 3 → Fin 6} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxopp : ∀ i j, x i ≠ x j + 3) (hyopp : ∀ i j, y i ≠ y j + 3)
    (hsame : (∃ i, ({x 0, x 1, x 2} : Finset (Fin 6)) = strandsAt i) ↔
      ∃ i, ({y 0, y 1, y 2} : Finset (Fin 6)) = strandsAt i) :
    ∃ N : SL(2, GaussianInt), ∀ j,
      linePoint (((castSL N : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ castVec (corner e (x j))) =
        linePoint (castVec (corner e' (y j))) := by
  classical
  let u : Fin 3 → Fin 2 → GaussianInt := fun j => corner e (x j)
  let u' : Fin 3 → Fin 2 → GaussianInt := fun j => corner e' (y j)
  have hu := colour_sq e _ _ _ (hx.ne (by decide : (0 : Fin 3) ≠ 1))
    (hx.ne (by decide : (0 : Fin 3) ≠ 2)) (hx.ne (by decide : (1 : Fin 3) ≠ 2)) (hxopp _ _)
    (hxopp _ _) (hxopp _ _)
  have hu' := colour_sq e' _ _ _ (hy.ne (by decide : (0 : Fin 3) ≠ 1))
    (hy.ne (by decide : (0 : Fin 3) ≠ 2)) (hy.ne (by decide : (1 : Fin 3) ≠ 2)) (hyopp _ _)
    (hyopp _ _) (hyopp _ _)
  obtain ⟨qi, hqi⟩ : ∃ qi, colour (u 0) (u 1) (u 2) * qi = 1 := by
    refine ⟨colour (u 0) (u 1) (u 2) ^ 3, ?_⟩
    rw [← pow_succ', show 3 + 1 = 2 * 2 from rfl, pow_mul, hu]
    split_ifs <;> simp
  obtain ⟨c, hc⟩ : ∃ c, c ^ 2 * colour (u' 0) (u' 1) (u' 2) = colour (u 0) (u 1) (u 2) := by
    have hsq : colour (u' 0) (u' 1) (u' 2) ^ 2 = colour (u 0) (u 1) (u 2) ^ 2 := by
      rw [hu, hu']
      exact if_congr hsame.symm rfl rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact ⟨1, by rw [one_pow, one_mul, h]⟩
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [h, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide +kernel, neg_one_mul, neg_neg]
  obtain ⟨N, hN⟩ := exists_special_mulVec u u' c qi hqi hc
  have h0 : ∀ e n, castVec (corner e n) ≠ 0 := fun e n h => by
    obtain ⟨m, hm⟩ := exists_ne n
    have h' : area (castVec (corner e n)) (castVec (corner e m)) = 0 := by simp [h, area]
    rw [area_castVec] at h'
    exact area_ne_zero e n m hm.symm (by simpa using h')
  refine ⟨N, fun j => linePoint_eq_of_area (mulVec_ne_zero _ (h0 _ _)) (h0 _ _) ?_⟩
  rw [show ((castSL N : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ castVec (corner e (x j)) =
      castVec ((N : Matrix (Fin 2) (Fin 2) GaussianInt) *ᵥ u j) from
    funext fun i => by simp [castVec, u, Matrix.mulVec, dotProduct, castSL]]
  exact (area_castVec _ _).trans (by rw [hN j, map_zero])

/-- The side opposite to an end of the diagonal has no opposite strands. -/
theorem ne_add_three_of_diagonal {d : Fin 3} {k : Fin 4} {w : Fin 4 → Fin 6}
    (hw : Function.Injective w) (himage : Finset.univ.image w = vertices d k) {a : Fin 4}
    (ha : w a = diagonalEnd d ∨ w a = diagonalEnd d + 3) (i j : Fin 3) :
    w (a.succAbove i) ≠ w (a.succAbove j) + 3 := fun e => by
  have hmem : ∀ b, w b ∈ vertices d k := fun b =>
    himage ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hj := diagonal_of_opposite _ _ _ (hmem (a.succAbove j)) (e ▸ hmem _)
  have hi := diagonal_of_opposite _ _ _ (hmem (a.succAbove i)) (by
    rw [show w (a.succAbove i) + 3 = w (a.succAbove j) from
      e ▸ (by decide : ∀ z : Fin 6, z + 3 + 3 = z) _]
    exact hmem _)
  have key : ∀ p v w u : Fin 6, (v = p ∨ v = p + 3) → (w = p ∨ w = p + 3) →
      (u = p ∨ u = p + 3) → v = w + 3 → u = v ∨ u = w := by decide +kernel
  rcases key _ _ _ _ hi hj ha e with e' | e'
  exacts [hw.ne (Fin.succAbove_ne a i) e'.symm, hw.ne (Fin.succAbove_ne a j) e'.symm]

/-- The tetrahedron beside one across a side through the diagonal has the same orientation. -/
theorem orientation_eq_of_beside {d : Fin 3} {k k' : Fin 4} {w w' : Fin 4 → Fin 6}
    (hw : Function.Injective w) (himage : Finset.univ.image w = vertices d k)
    (hw' : Function.Injective w') (himage' : Finset.univ.image w' = vertices d k')
    {a : Fin 4} (ha : w a ≠ diagonalEnd d) (ha' : w a ≠ diagonalEnd d + 3)
    {σ : Perm (Fin 4)} (hσ : Perm.sign σ = -1) (hlab : ∀ b ≠ a, w' (σ b) = w b)
    (hne : w' ∘ σ ≠ w) : orientation w' = orientation w := by
  have hmem : ∀ b, w b ∈ vertices d k := fun b =>
    himage ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hmem' : ∀ b, w' b ∈ vertices d k' := fun b =>
    himage' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hW : w' ∘ σ = Function.update w a (w' (σ a)) := funext fun b => by
    by_cases e : b = a
    · subst e; simp
    · simp [Function.update_of_ne e, hlab b e]
  have hWa : w' (σ a) = w a + 3 := by
    refine eq_add_three_of_beside _ _ _ _ (hmem a) ha ha' _ (hmem' _) (fun hy => ?_) ?_
    · rw [← himage] at hy
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hy
      rcases eq_or_ne b a with rfl | hba
      · exact hne (by rw [hW, ← hb, Function.update_eq_self])
      · exact hba (σ.injective (hw' ((hlab b hba).trans hb)))
    · rw [← himage, ← Finset.image_erase hw]
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      rw [← hlab b (Finset.ne_of_mem_erase hb)]
      exact hmem' _
  have heta : ![w 0, w 1, w 2, w 3] = w := funext fun b => by fin_cases b <;> rfl
  have hnev : ∀ {a b}, a ≠ b → w a ≠ w b := fun h => hw.ne h
  have hvol := volume_update_aux _ _ _ (hmem 0) _ (hmem 1) (hnev (by decide)) _ (hmem 2)
    (hnev (by decide)) (hnev (by decide)) _ (hmem 3) (hnev (by decide)) (hnev (by decide))
    (hnev (by decide)) a (by rw [heta]; exact ha) (by rw [heta]; exact ha')
  simp only [heta] at hvol
  have hsign := volume_comp σ (axisVec ∘ w')
  rw [Function.comp_assoc, hW, hWa, hvol.1, hσ] at hsign
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, neg_inj] at hsign
  simp [orientation, hsign]

end FundamentalShadowLink.GaussianPlacement

namespace FundamentalShadowLink.IsOctahedralSplitting

open GaussianPlacement TuraevViro

variable {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M} {z : T.Tet → ℂ} {x₀ : M}

/-- The strands of an octahedral splitting can be put at the six Gaussian points so that the
transition across every face is a transformation of `SL(2, ℤ[I])`. -/
theorem exists_gaussianPlacement (hD : D.IsOctahedralSplitting T z) :
    ∃ P : T.Tet → Fin 4 → Fin 2 → ℂ, (∀ t a b, a ≠ b → area (P t a) (P t b) ≠ 0) ∧
      (∀ t, z t * (area (P t 2) (P t 1) * area (P t 0) (P t 3)) =
        area (P t 3) (P t 1) * area (P t 0) (P t 2)) ∧
      ∀ f, ∃ N : SL(2, GaussianInt), ∀ b ≠ (T.side (f, false)).2,
        linePoint (((castSL N : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            P (T.side (f, false)).1 b) =
          linePoint (P (T.side (f, true)).1 (T.perm f b)) := by
  obtain ⟨hI, octa, d, vert, hv⟩ := hD
  simp only at hv
  have himage : ∀ t,
      Finset.univ.image (vert t) = vertices (d (octa t).1) (octa t).2 := fun t => (hv t).2.1
  refine ⟨fun t a => castVec (corner (orientation (vert t)) (vert t a)), fun t a b hab => ?_,
    fun t => shape_mul_area (hv t).1 (himage t) (hv t).2.2.1, fun f => ?_⟩
  · rw [area_castVec]
    simpa using area_ne_zero _ _ _ ((hv t).1.ne hab)
  set t := (T.side (f, false)).1 with ht
  set a := (T.side (f, false)).2 with ha
  set t' := (T.side (f, true)).1 with ht'
  set σ := T.perm f with hσ
  have hn : (T.neighbourSide t a).1 = t' := by
    rw [ht, ha, GluedTetrahedra.neighbourSide_side_false]
  have hp : T.gluingPerm t a = σ := by rw [ht, ha, GluedTetrahedra.gluingPerm_side_false]
  obtain ⟨hinj, -, -, hglue⟩ := hv t
  obtain ⟨hin, hout⟩ := hglue a
  rw [hn, hp] at hin hout
  by_cases hdiag : vert t a = diagonalEnd (d (octa t).1) ∨
      vert t a = diagonalEnd (d (octa t).1) + 3
  · -- across a face of the octahedron
    obtain ⟨htr, hhex⟩ := hout hdiag
    let x : Fin 3 → Fin 6 := fun j => vert t (a.succAbove j)
    let y : Fin 3 → Fin 6 := fun j => vert t' (σ (a.succAbove j))
    have hxinj : Function.Injective x := hinj.comp Fin.succAbove_right_injective
    have hyinj : Function.Injective y :=
      (hv t').1.comp (σ.injective.comp Fin.succAbove_right_injective)
    have hxopp := ne_add_three_of_diagonal hinj (himage t) hdiag
    have hset : (Finset.univ.erase a).image (vert t) = {x 0, x 1, x 2} := by
      have key : ∀ a : Fin 4, Finset.univ.erase a =
          {a.succAbove 0, a.succAbove 1, a.succAbove 2} := by decide
      rw [key a]
      simp [x]
    -- the two faces are of one kind
    have hsame : (∀ i j, y i ≠ y j + 3) ∧
        ((∃ i, ({x 0, x 1, x 2} : Finset (Fin 6)) = strandsAt i) ↔
          ∃ i, ({y 0, y 1, y 2} : Finset (Fin 6)) = strandsAt i) := by
      by_cases hc : ∃ i, ({x 0, x 1, x 2} : Finset (Fin 6)) = strandsAt i
      · obtain ⟨i, hi⟩ := hc
        obtain ⟨-, hlab⟩ := htr i (hset.trans hi)
        have hy : ∀ j, y j ∈ strandsAt (D.partner ((octa t).1.1, i)).2 := fun j => by
          have hxj : x j ∈ strandsAt i := by
            rw [← hi]; fin_cases j <;> simp
          obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 hxj
          have hci : c ≠ i := Finset.ne_of_mem_erase hc
          show vert t' (σ (a.succAbove j)) ∈ _
          rw [hlab _ (Fin.succAbove_ne a j) c hci hce.symm]
          refine Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩)
          rw [← D.gluing_apply]
          exact (D.gluing _).injective.ne hci
        have hcard : ({y 0, y 1, y 2} : Finset (Fin 6)).card = 3 :=
          Finset.card_eq_three.2 ⟨_, _, _, hyinj.ne (by decide), hyinj.ne (by decide),
            hyinj.ne (by decide), rfl⟩
        refine ⟨fun i' j' e => not_opposite_strandsAt _ _ (hy j') (e ▸ hy i'),
          iff_of_true ⟨i, hi⟩ ⟨(D.partner ((octa t).1.1, i)).2,
            Finset.eq_of_subset_of_card_le ?_ ?_⟩⟩
        · simp [Finset.insert_subset_iff, hy]
        · rw [hcard, card_strandsAt]
      · simp only [not_exists] at hc
        obtain ⟨-, hlab⟩ := hhex fun i e => hc i (hset.symm.trans e)
        have e : y = x := funext fun j => hlab _ (Fin.succAbove_ne a j)
        exact ⟨e ▸ hxopp, by rw [e]⟩
    obtain ⟨N, hN⟩ := exists_special_of_faces (orientation (vert t)) (orientation (vert t'))
      hxinj hyinj hxopp hsame.1 hsame.2
    refine ⟨N, fun b hb => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
    exact hN j
  · -- across a side through the diagonal
    obtain ⟨hne₁, hne₂⟩ := not_or.1 hdiag
    obtain ⟨hlayer, hlab⟩ := hin hne₁ hne₂
    have hor : orientation (vert t') = orientation (vert t) := by
      refine orientation_eq_of_beside hinj (himage t) (hv t').1
        (k' := (octa t').2) ?_ hne₁ hne₂ (hI.2 f) hlab fun hfun => ?_
      · rw [himage t', hlayer]
      have hk : (octa t').2 = (octa t).2 := vertices_injective (d (octa t).1) (by
        rw [← himage t, ← hfun, ← Finset.image_image, Finset.image_univ_equiv, himage t',
          hlayer])
      have htt : t' = t := octa.injective (Prod.ext hlayer hk)
      rw [htt] at hfun
      have h1 : σ = 1 := Equiv.ext fun b => hinj (congrFun hfun b)
      have h2 : Perm.sign σ = -1 := hI.2 f
      rw [h1] at h2
      simp at h2
    refine ⟨1, fun b hb => ?_⟩
    simp only [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rw [hor, hlab b hb]

/-- If transitions that lie in a subgroup intertwine the values of `ρ` on the loops through the
faces, then `ρ` has all its values in a conjugate of the subgroup. -/
theorem exists_conj_mem {P : Type*} [Group P] (ρ : FundamentalGroup M x₀ →* P) (H : Subgroup P)
    (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
    (hgen : ∀ γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t),
      Subgroup.closure (Set.range (T.crossingLoop γ)) = ⊤)
    (hjoin : ∀ t t', Relation.EqvGen
      (fun a b => ∃ f, a = (T.side (f, false)).1 ∧ b = (T.side (f, true)).1) t t')
    (h : T.Tet → P) (hcross : ∀ f, ∃ n ∈ H,
      ρ (T.crossingLoop γ f) * h (T.side (f, false)).1 = h (T.side (f, true)).1 * n)
    (t₀ : T.Tet) (x : FundamentalGroup M x₀) : (h t₀)⁻¹ * ρ x * h t₀ ∈ H := by
  choose n hn hcross using hcross
  let Q : T.Tet → Prop := fun t => ∃ u, (h t₀)⁻¹ * (ρ u)⁻¹ * h t ∈ H
  have hQrel : ∀ f, Q (T.side (f, false)).1 ↔ Q (T.side (f, true)).1 := fun f => by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨T.crossingLoop γ f * u, ?_⟩
      convert H.mul_mem hu (H.inv_mem (hn f)) using 1
      rw [map_mul, _root_.mul_inv_rev]
      calc _ = (h t₀)⁻¹ * (ρ u)⁻¹ * ((ρ (T.crossingLoop γ f))⁻¹ *
            (h (T.side (f, true)).1 * n f)) * (n f)⁻¹ := by group
        _ = _ := by rw [← hcross f, inv_mul_cancel_left]
    · rintro ⟨u, hu⟩
      refine ⟨(T.crossingLoop γ f)⁻¹ * u, ?_⟩
      convert H.mul_mem hu (hn f) using 1
      rw [map_mul, map_inv, _root_.mul_inv_rev, inv_inv]
      calc _ = (h t₀)⁻¹ * (ρ u)⁻¹ * (ρ (T.crossingLoop γ f) *
            h (T.side (f, false)).1) := by group
        _ = _ := by rw [hcross f]; group
  have hQ : ∀ t, Q t := fun t => by
    have h0 : Q t₀ := ⟨1, by
      rw [map_one, inv_one, mul_one, inv_mul_cancel]
      exact H.one_mem⟩
    have key : ∀ a b, Relation.EqvGen
        (fun a b => ∃ f, a = (T.side (f, false)).1 ∧ b = (T.side (f, true)).1) a b →
          (Q a ↔ Q b) := fun a b e => ?_
    · exact (key t₀ t (hjoin t₀ t)).1 h0
    induction e with
    | rel a b e => obtain ⟨f, rfl, rfl⟩ := e; exact hQrel f
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ i₁ i₂ => exact i₁.trans i₂
  choose u hu using hQ
  let γ' : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t) := fun t =>
    (FundamentalGroup.toPath (u t)).trans (γ t)
  have hloop : ∀ f, T.crossingLoop γ' f =
      (u (T.side (f, true)).1)⁻¹ * T.crossingLoop γ f * u (T.side (f, false)).1 := fun f => by
    simp only [GluedTetrahedra.crossingLoop, γ', FundamentalGroup.mul_def,
      FundamentalGroup.inv_def, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
      FundamentalGroup.toPath, FundamentalGroup.toArrow]
    generalize u (T.side (f, true)).1 = b, u (T.side (f, false)).1 = a
    induction b using Quotient.ind with | _ B => ?_
    generalize γ (T.side (f, true)).1 = c
    induction c using Quotient.ind with | _ C => ?_
    rw [show (Path.Homotopic.Quotient.trans (Quotient.mk _ B) (Quotient.mk _ C)).symm =
      (Path.Homotopic.Quotient.mk C).symm.trans (Path.Homotopic.Quotient.mk B).symm from
        congrArg Path.Homotopic.Quotient.mk (Path.trans_symm B C)]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rfl
  let conjH : Subgroup (FundamentalGroup M x₀) :=
    H.comap ((MulAut.conj (h t₀)⁻¹).toMonoidHom.comp ρ)
  have hconj : ∀ y, y ∈ conjH ↔ (h t₀)⁻¹ * ρ y * h t₀ ∈ H := fun y => by
    simp [conjH]
  refine (hconj x).1 ((Subgroup.closure_le conjH).2 ?_ (hgen γ' ▸ Subgroup.mem_top x))
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, hconj]
  convert H.mul_mem (H.mul_mem (hu (T.side (f, true)).1) (hn f))
    (H.inv_mem (hu (T.side (f, false)).1)) using 1
  rw [hloop f]
  simp only [map_mul, map_inv, _root_.mul_inv_rev, inv_inv]
  calc _ = (h t₀)⁻¹ * (ρ (u (T.side (f, true)).1))⁻¹ *
        (ρ (T.crossingLoop γ f) * h (T.side (f, false)).1) *
        ((h (T.side (f, false)).1)⁻¹ * ρ (u (T.side (f, false)).1) * h t₀) := by group
    _ = _ := by rw [hcross f]; group

/-- **The holonomy of an octahedral splitting is Gaussian.**  If the loops through the faces
generate the fundamental group for every choice of paths to the centres and the faces connect the
tetrahedra, then the adjoint of a developing holonomy of the shapes is conjugate to a
representation by parity triangular matrices of Gaussian integers. -/
theorem exists_gaussianHolonomy (hD : D.IsOctahedralSplitting T z)
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : T.HasDevelopingHolonomy z ρ)
    (hgen : ∀ γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t),
      Subgroup.closure (Set.range (T.crossingLoop γ)) = ⊤)
    (hjoin : ∀ t t', Relation.EqvGen
      (fun a b => ∃ f, a = (T.side (f, false)).1 ∧ b = (T.side (f, true)).1) t t') :
    ∃ (G : SL(2, ℂ)) (Γ : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) GaussianInt),
      (∀ x, Torsion.IsParityTriangular ![false, true, false] ![false, true, false] (Γ x)) ∧
        ∀ x, (Γ x).map GaussianInt.toComplex * adjointMatrixHom G =
          adjointMatrixHom G * (adjointPSL (ρ x) : Matrix (Fin 3) (Fin 3) ℂ) := by
  obtain ⟨P, hP, hPz, hPN⟩ := exists_gaussianPlacement hD
  obtain ⟨-, γ, gt, hface⟩ := hρ
  have hP0 : ∀ t a, P t a ≠ 0 := fun t a e => by
    obtain ⟨b, hb⟩ := exists_ne a
    exact hP t a b hb.symm (by simp [e, area])
  choose k hk using fun t => exists_frame (hP t) (hPz t)
  let q : SL(2, ℂ) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ := QuotientGroup.mk' _
  let h : T.Tet → SL(2, ℂ) := fun t => gt t * (k t)⁻¹
  have hh : ∀ t a, moebiusAtInfinity (h t) (linePoint (P t a)) =
      moebiusAtInfinity (gt t) (GluedTetrahedra.idealVertices (z t) a) := fun t a => by
    rw [moebiusAtInfinity_mul, ← hk, moebiusAtInfinity_inv_apply]
  have hcross : ∀ f, ∃ n ∈ (q.comp castSL).range,
      ρ (T.crossingLoop γ f) * q (h (T.side (f, false)).1) =
        q (h (T.side (f, true)).1) * n := fun f => by
    obtain ⟨A, hA, hb⟩ := hface f
    obtain ⟨N, hN⟩ := hPN f
    set t := (T.side (f, false)).1
    set a := (T.side (f, false)).2
    set t' := (T.side (f, true)).1
    refine ⟨q (castSL N), ⟨N, rfl⟩, ?_⟩
    let C : SL(2, ℂ) := (h t' * castSL N)⁻¹ * (A * h t)
    have hC : C = 1 ∨ C = -1 := by
      refine eq_one_or_neg_one_of_fixes (hP t _ _ (?_ : a.succAbove 0 ≠ a.succAbove 1))
        (hP t _ _ (?_ : a.succAbove 1 ≠ a.succAbove 2)) (hP t _ _ ?_) fun x hx => ?_
      iterate 3 exact fun e => absurd (Fin.succAbove_right_injective e) (by decide)
      obtain ⟨j, rfl⟩ : ∃ j, x = P t (a.succAbove j) := by
        rcases hx with e | e | e <;> exact ⟨_, e⟩
      simp only [C]
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul A, hh, ← moebiusAtInfinity_mul A,
        hb _ (Fin.succAbove_ne a j), ← hh, ← hN _ (Fin.succAbove_ne a j),
        ← moebius_linePoint _ (hP0 _ _), ← moebiusAtInfinity_mul (h t'),
        moebiusAtInfinity_inv_apply]
    have hq : q C = 1 := by
      refine (QuotientGroup.eq_one_iff _).2 ?_
      rcases hC with e | e <;> rw [e]
      · exact one_mem _
      · exact Subgroup.mem_center_iff.2 fun x => by
          ext i j
          simp
    rw [← hA]
    calc q A * q (h t) = q (h t' * castSL N) * q C := by
          rw [← map_mul, ← map_mul]
          exact congrArg q (mul_inv_cancel_left _ _).symm
      _ = q (h t') * q (castSL N) := by rw [hq, mul_one, map_mul]
  -- all of the holonomy is Gaussian in one frame
  obtain ⟨G, hG⟩ : ∃ G : SL(2, ℂ),
      ∀ x, ∃ N : SL(2, GaussianInt), q (castSL N) = q G * ρ x * (q G)⁻¹ := by
    rcases isEmpty_or_nonempty T.Tet with hempty | ⟨⟨t₀⟩⟩
    · have : IsEmpty T.Face := ⟨fun f => hempty.false (T.side (f, false)).1⟩
      refine ⟨1, fun x => ⟨1, ?_⟩⟩
      have hx : x ∈ (⊤ : Subgroup (FundamentalGroup M x₀)) := Subgroup.mem_top x
      rw [← hgen γ, Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hx
      rw [hx, map_one, map_one, map_one, one_mul, one_mul, inv_one]
    · refine ⟨(h t₀)⁻¹, fun x => ?_⟩
      obtain ⟨N, hN⟩ := exists_conj_mem ρ _ γ hgen hjoin (fun t => q (h t)) hcross t₀ x
      exact ⟨N, hN.trans (by rw [map_inv, inv_inv])⟩
  choose N hN using hG
  have hAd : ∀ x, (adjointMatrix (N x : Matrix (Fin 2) (Fin 2) GaussianInt)).map
      GaussianInt.toComplex = adjointMatrixHom G *
        (adjointPSL (ρ x) : Matrix (Fin 3) (Fin 3) ℂ) * adjointMatrixHom G⁻¹ := fun x => by
    rw [map_adjointMatrix]
    have := congrArg (fun y => (adjointPSL y : Matrix (Fin 3) (Fin 3) ℂ)) (hN x)
    simp only [← map_inv, map_mul, Units.val_mul] at this
    exact this
  have hinj : Function.Injective fun A : Matrix (Fin 3) (Fin 3) GaussianInt =>
      A.map GaussianInt.toComplex :=
    Matrix.map_injective GaussianInt.toComplex_injective
  have hcancel : adjointMatrixHom G⁻¹ * adjointMatrixHom G = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  let Γ : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) GaussianInt :=
    { toFun := fun x => adjointMatrix (N x : Matrix (Fin 2) (Fin 2) GaussianInt)
      map_one' := hinj (by
        simp only [hAd, map_one, Units.val_one, mul_one]
        rw [← map_mul, mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun x y => hinj (by
        simp only [Matrix.map_mul, hAd, map_mul, Units.val_mul, mul_assoc]
        rw [← mul_assoc (adjointMatrixHom G⁻¹) (adjointMatrixHom G), hcancel, one_mul]) }
  refine ⟨G, Γ, fun x => isParityTriangular_adjointMatrix _, fun x => ?_⟩
  show (adjointMatrix (N x : Matrix (Fin 2) (Fin 2) GaussianInt)).map _ * _ = _
  rw [hAd, mul_assoc, hcancel, mul_one]

end FundamentalShadowLink.IsOctahedralSplitting

end
