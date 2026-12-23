/-
The triangle with vertices `0`, `1`, `∞` of hyperbolic 3-space is homeomorphic to the model ideal
triangle of surface theory.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Surface.IdealTriangulation

/-!
# The hyperbolic triangle with vertices `0`, `1`, `∞` and the model ideal triangle

In the vertical half-plane over the real axis of the upper half-space, the triangle
`0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` is the filled ideal triangle with vertices `0`, `1` and `∞`.  The
ideal triangle of surface theory, `Surface.idealTriangle`, is the closed triangle of barycentric
coordinates without its three vertices.  This file gives an explicit homeomorphism between the
two, under which the three sides of the first are the three sides of the second:

`(x, t) ↦ (x, 1 - x, u) / (1 + u)`, with `u = t² - x (1 - x)`.

* `Hyperbolic.Geodesic.triangleHomeomorph`: the homeomorphism.
* `Hyperbolic.Geodesic.nonempty_homeomorph_image_triangle`: every image of the triangle under
  `SL(2, ℂ)` is homeomorphic to the model ideal triangle.

All statements are about the explicit subset, so that they can be used below and above the
definition of ideal triangles of hyperbolic space.
-/

noncomputable section

namespace Hyperbolic

namespace Geodesic

open UpperHalfSpace

namespace IdealTriangleModel

/-- The coordinate in the boundary plane is continuous. -/
theorem continuous_z : Continuous fun p : UpperHalfSpace => p.z :=
  continuous_fst.comp continuous_subtype_val

/-- The height is continuous. -/
theorem continuous_t : Continuous fun p : UpperHalfSpace => p.t :=
  continuous_snd.comp continuous_subtype_val

/-- The quantity `u = t² - x (1 - x)`, which vanishes on the half-circle over `[0, 1]`. -/
def excess (p : UpperHalfSpace) : ℝ :=
  p.t * p.t - p.z.re * (1 - p.z.re)

/-- The barycentric coordinates `(x, 1 - x, u) / (1 + u)` of a point of the half-plane. -/
def toBary (p : UpperHalfSpace) : Fin 3 → ℝ :=
  ![p.z.re / (1 + excess p), (1 - p.z.re) / (1 + excess p), excess p / (1 + excess p)]

/-- The first barycentric coordinate is `x / (1 + u)`. -/
theorem toBary_zero (p : UpperHalfSpace) : toBary p 0 = p.z.re / (1 + excess p) :=
  rfl

/-- The second barycentric coordinate is `(1 - x) / (1 + u)`. -/
theorem toBary_one (p : UpperHalfSpace) : toBary p 1 = (1 - p.z.re) / (1 + excess p) :=
  rfl

/-- The third barycentric coordinate is `u / (1 + u)`. -/
theorem toBary_two (p : UpperHalfSpace) : toBary p 2 = excess p / (1 + excess p) :=
  rfl

/-- On the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` the quantity `u` is nonnegative. -/
theorem excess_nonneg {p : UpperHalfSpace}
    (hp : p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t) :
    0 ≤ excess p :=
  sub_nonneg.2 hp.2.2.2

/-- The barycentric coordinates of a point of the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` are
those of a point of the model ideal triangle: nonnegative, of sum `1`, and none of them is `1`. -/
theorem toBary_mem {p : UpperHalfSpace}
    (hp : p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t) :
    toBary p ∈ Surface.idealTriangle := by
  have hu := excess_nonneg hp
  obtain ⟨-, h0, h1, -⟩ := hp
  have hs : 0 < 1 + excess p := by linarith
  have ht : 0 < p.t * p.t := mul_pos p.t_pos p.t_pos
  have hexc : p.t * p.t = excess p + p.z.re * (1 - p.z.re) := by unfold excess; ring
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact div_nonneg h0 hs.le
    · exact div_nonneg (by linarith) hs.le
    · exact div_nonneg hu hs.le
  · rw [Fin.sum_univ_three, toBary_zero, toBary_one, toBary_two]
    field_simp
    ring
  · fin_cases i
    · intro h
      have h' : p.z.re = 1 + excess p := by
        have := (div_eq_one_iff_eq hs.ne').1 h
        exact this
      have hx : p.z.re = 1 := by linarith
      have hu0 : excess p = 0 := by linarith
      rw [hu0, hx] at hexc
      linarith
    · intro h
      have h' : 1 - p.z.re = 1 + excess p := (div_eq_one_iff_eq hs.ne').1 h
      have hx : p.z.re = 0 := by linarith
      have hu0 : excess p = 0 := by linarith
      rw [hu0, hx] at hexc
      linarith
    · intro h
      have h' : excess p = 1 + excess p := (div_eq_one_iff_eq hs.ne').1 h
      linarith

/-- The coordinate `x = a / (a + b)` of the point with barycentric coordinates `(a, b, c)`. -/
def baryX (y : Fin 3 → ℝ) : ℝ :=
  y 0 / (y 0 + y 1)

/-- The height `t` of the point with barycentric coordinates `(a, b, c)`:
`t² = c / (a + b) + x (1 - x)`. -/
def baryT (y : Fin 3 → ℝ) : ℝ :=
  √(y 2 / (y 0 + y 1) + baryX y * (1 - baryX y))

/-- In the model ideal triangle the sum of the first two barycentric coordinates is positive,
the third vertex being removed. -/
theorem add_pos_of_mem {y : Fin 3 → ℝ} (hy : y ∈ Surface.idealTriangle) : 0 < y 0 + y 1 := by
  obtain ⟨⟨h0, h1⟩, hne⟩ := hy
  rw [Fin.sum_univ_three] at h1
  have h2 := h0 2
  have h00 := h0 0
  have h01 := h0 1
  have : y 2 ≠ 1 := hne 2
  rcases lt_or_eq_of_le (show y 2 ≤ 1 by linarith) with h | h
  · linarith
  · exact absurd h this

/-- The square of the height of the point with barycentric coordinates `y` is positive. -/
theorem radicand_pos {y : Fin 3 → ℝ} (hy : y ∈ Surface.idealTriangle) :
    0 < y 2 / (y 0 + y 1) + baryX y * (1 - baryX y) := by
  have hab := add_pos_of_mem hy
  obtain ⟨⟨h0, h1⟩, hne⟩ := hy
  rw [Fin.sum_univ_three] at h1
  have h2 := h0 2
  have h00 := h0 0
  have h01 := h0 1
  have key : y 2 / (y 0 + y 1) + baryX y * (1 - baryX y) =
      (y 2 * (y 0 + y 1) + y 0 * y 1) / (y 0 + y 1) ^ 2 := by
    unfold baryX
    field_simp
    ring
  rw [key]
  apply div_pos _ (by positivity)
  rcases h2.lt_or_eq with h | h
  · have := mul_pos h hab
    have := mul_nonneg h00 h01
    linarith
  · have ha : y 0 ≠ 0 := by
      intro ha
      exact hne 1 (by linarith)
    have hb : y 1 ≠ 0 := by
      intro hb
      exact hne 0 (by linarith)
    have := mul_pos (lt_of_le_of_ne h00 (Ne.symm ha)) (lt_of_le_of_ne h01 (Ne.symm hb))
    rw [← h]
    linarith

/-- The height of the point with barycentric coordinates `y` is positive. -/
theorem baryT_pos {y : Fin 3 → ℝ} (hy : y ∈ Surface.idealTriangle) : 0 < baryT y :=
  Real.sqrt_pos.2 (radicand_pos hy)

/-- The point of the half-plane with barycentric coordinates `y`. -/
def ofBary (y : Surface.idealTriangle) : UpperHalfSpace :=
  UpperHalfSpace.mk (baryX y : ℂ) (baryT y) (baryT_pos y.2)

/-- The point with barycentric coordinates `y` lies in the triangle `0 ≤ x ≤ 1`,
`x (1 - x) ≤ t²` of the vertical half-plane over the real axis. -/
theorem ofBary_mem (y : Surface.idealTriangle) :
    (ofBary y).z.im = 0 ∧ 0 ≤ (ofBary y).z.re ∧ (ofBary y).z.re ≤ 1 ∧
      (ofBary y).z.re * (1 - (ofBary y).z.re) ≤ (ofBary y).t * (ofBary y).t := by
  have hab := add_pos_of_mem y.2
  have hrad := radicand_pos y.2
  obtain ⟨⟨h0, h1⟩, hne⟩ := y.2
  rw [Fin.sum_univ_three] at h1
  have h2 := h0 2
  have h00 := h0 0
  have h01 := h0 1
  have hx0 : 0 ≤ baryX y := div_nonneg h00 hab.le
  have hx1 : baryX y ≤ 1 := by
    unfold baryX
    rw [div_le_one hab]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ofBary, UpperHalfSpace.mk_z]
  · simpa [ofBary, UpperHalfSpace.mk_z] using hx0
  · simpa [ofBary, UpperHalfSpace.mk_z] using hx1
  · simp only [ofBary, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, Complex.ofReal_re]
    unfold baryT
    rw [Real.mul_self_sqrt hrad.le]
    have : 0 ≤ (y : Fin 3 → ℝ) 2 / ((y : Fin 3 → ℝ) 0 + (y : Fin 3 → ℝ) 1) := div_nonneg h2 hab.le
    linarith

/-- A point of the triangle is recovered from its barycentric coordinates. -/
theorem ofBary_toBary {p : UpperHalfSpace}
    (hp : p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t) :
    ofBary ⟨toBary p, toBary_mem hp⟩ = p := by
  have hu := excess_nonneg hp
  have hs : 0 < 1 + excess p := by linarith
  have hx : baryX (toBary p) = p.z.re := by
    unfold baryX
    rw [toBary_zero, toBary_one]
    field_simp
    ring
  refine UpperHalfSpace.ext ?_ ?_
  · rw [ofBary, UpperHalfSpace.mk_z]
    simp only [hx]
    exact Complex.ext (by simp) (by simpa using hp.1.symm)
  · rw [ofBary, UpperHalfSpace.mk_t]
    unfold baryT
    simp only [hx]
    rw [toBary_zero, toBary_one, toBary_two]
    have h1 : excess p / (1 + excess p) /
        (p.z.re / (1 + excess p) + (1 - p.z.re) / (1 + excess p)) = excess p := by
      field_simp
      ring
    have h2 : excess p + p.z.re * (1 - p.z.re) = p.t * p.t := by
      unfold excess
      ring
    rw [h1, h2, Real.sqrt_mul_self p.t_pos.le]

/-- The point with barycentric coordinates `y` has barycentric coordinates `y`. -/
theorem toBary_ofBary (y : Surface.idealTriangle) : toBary (ofBary y) = y := by
  have hab := add_pos_of_mem y.2
  have hrad := radicand_pos y.2
  obtain ⟨⟨h0, h1⟩, hne⟩ := y.2
  rw [Fin.sum_univ_three] at h1
  have hre : (ofBary y).z.re = baryX y := by simp [ofBary, UpperHalfSpace.mk_z]
  have hex : excess (ofBary y) = (y : Fin 3 → ℝ) 2 / ((y : Fin 3 → ℝ) 0 + (y : Fin 3 → ℝ) 1) := by
    unfold excess
    rw [hre]
    simp only [ofBary, UpperHalfSpace.mk_t]
    unfold baryT
    rw [Real.mul_self_sqrt hrad.le]
    ring
  funext i
  fin_cases i
  · show toBary (ofBary y) 0 = (y : Fin 3 → ℝ) 0
    rw [toBary_zero, hre, hex]
    unfold baryX
    field_simp
    rw [h1]
    ring
  · show toBary (ofBary y) 1 = (y : Fin 3 → ℝ) 1
    rw [toBary_one, hre, hex]
    unfold baryX
    field_simp
    rw [h1]
    ring
  · show toBary (ofBary y) 2 = (y : Fin 3 → ℝ) 2
    rw [toBary_two, hex]
    field_simp
    rw [h1]
    ring

/-- The quantity `u` is continuous on the upper half-space. -/
theorem continuous_excess : Continuous excess := by
  unfold excess
  have hz : Continuous fun p : UpperHalfSpace => p.z.re := Complex.continuous_re.comp continuous_z
  exact (continuous_t.mul continuous_t).sub (hz.mul (continuous_const.sub hz))

/-- The barycentric coordinates are continuous on every subset of the upper half-space on which
`u` is nonnegative. -/
theorem continuous_toBary {S : Set UpperHalfSpace} (hS : ∀ p ∈ S, 0 ≤ excess p) :
    Continuous fun p : S => toBary (p : UpperHalfSpace) := by
  have hz : Continuous fun p : S => (p : UpperHalfSpace).z.re :=
    Complex.continuous_re.comp (continuous_z.comp continuous_subtype_val)
  have he : Continuous fun p : S => excess (p : UpperHalfSpace) :=
    continuous_excess.comp continuous_subtype_val
  have hs : ∀ p : S, 1 + excess (p : UpperHalfSpace) ≠ 0 := fun p => by
    have := hS p p.2
    linarith
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hz.div (continuous_const.add he) hs
  · exact (continuous_const.sub hz).div (continuous_const.add he) hs
  · exact he.div (continuous_const.add he) hs

/-- The point with barycentric coordinates `y` depends continuously on `y`. -/
theorem continuous_ofBary : Continuous ofBary := by
  have h0 : Continuous fun y : Surface.idealTriangle => (y : Fin 3 → ℝ) 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have h1 : Continuous fun y : Surface.idealTriangle => (y : Fin 3 → ℝ) 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have h2 : Continuous fun y : Surface.idealTriangle => (y : Fin 3 → ℝ) 2 :=
    (continuous_apply 2).comp continuous_subtype_val
  have hab : ∀ y : Surface.idealTriangle, (y : Fin 3 → ℝ) 0 + (y : Fin 3 → ℝ) 1 ≠ 0 :=
    fun y => (add_pos_of_mem y.2).ne'
  have hx : Continuous fun y : Surface.idealTriangle => baryX y := h0.div (h0.add h1) hab
  have ht : Continuous fun y : Surface.idealTriangle => baryT y :=
    Real.continuous_sqrt.comp ((h2.div (h0.add h1) hab).add (hx.mul (continuous_const.sub hx)))
  exact Continuous.subtype_mk ((Complex.continuous_ofReal.comp hx).prodMk ht) _

end IdealTriangleModel

open IdealTriangleModel in
/-- **The ideal triangle with vertices `0`, `1`, `∞` of hyperbolic space is the ideal triangle of
surface theory.**  The map `(x, t) ↦ (x, 1 - x, u) / (1 + u)`, with `u = t² - x (1 - x)`, is a
homeomorphism from the triangle `0 ≤ x ≤ 1`, `x (1 - x) ≤ t²` of the vertical half-plane over the
real axis onto the closed triangle of barycentric coordinates without its three vertices. -/
def triangleHomeomorph :
    {p : UpperHalfSpace |
      p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t} ≃ₜ
      Surface.idealTriangle where
  toFun p := ⟨toBary p, toBary_mem p.2⟩
  invFun y := ⟨ofBary y, ofBary_mem y⟩
  left_inv p := Subtype.ext (ofBary_toBary p.2)
  right_inv y := Subtype.ext (toBary_ofBary y)
  continuous_toFun := (continuous_toBary fun _ hp => excess_nonneg hp).subtype_mk _
  continuous_invFun := continuous_ofBary.subtype_mk _

open IdealTriangleModel in
/-- Under the homeomorphism the side of the triangle over `0` is the side of the model triangle
on which the first barycentric coordinate vanishes. -/
theorem triangleHomeomorph_apply_zero_eq_zero_iff
    (p : {p : UpperHalfSpace |
      p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t}) :
    (triangleHomeomorph p : Fin 3 → ℝ) 0 = 0 ↔ (p : UpperHalfSpace).z.re = 0 := by
  have hu := excess_nonneg p.2
  show toBary p 0 = 0 ↔ _
  rw [toBary_zero, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact fun h => Or.inl h

open IdealTriangleModel in
/-- Under the homeomorphism the side of the triangle over `1` is the side of the model triangle
on which the second barycentric coordinate vanishes. -/
theorem triangleHomeomorph_apply_one_eq_zero_iff
    (p : {p : UpperHalfSpace |
      p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t}) :
    (triangleHomeomorph p : Fin 3 → ℝ) 1 = 0 ↔ (p : UpperHalfSpace).z.re = 1 := by
  have hu := excess_nonneg p.2
  show toBary p 1 = 0 ↔ _
  rw [toBary_one, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · exact fun h => Or.inl (by linarith)

open IdealTriangleModel in
/-- Under the homeomorphism the side of the triangle on the half-circle over `[0, 1]` is the side
of the model triangle on which the third barycentric coordinate vanishes. -/
theorem triangleHomeomorph_apply_two_eq_zero_iff
    (p : {p : UpperHalfSpace |
      p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t}) :
    (triangleHomeomorph p : Fin 3 → ℝ) 2 = 0 ↔
      (p : UpperHalfSpace).z.re * (1 - (p : UpperHalfSpace).z.re) =
        (p : UpperHalfSpace).t * (p : UpperHalfSpace).t := by
  have hu := excess_nonneg p.2
  show toBary p 2 = 0 ↔ _
  rw [toBary_two, div_eq_zero_iff]
  unfold excess at hu ⊢
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · exact fun h => Or.inl (by linarith)

/-- **Every image of the triangle with vertices `0`, `1`, `∞` under `SL(2, ℂ)` is homeomorphic to
the ideal triangle of surface theory**, the closed triangle without its three vertices: the
matrix acts by an isometry. -/
theorem nonempty_homeomorph_image_triangle (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Nonempty (↥((fun p : UpperHalfSpace => g • p) '' {p : UpperHalfSpace |
        p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t}) ≃ₜ
      Surface.idealTriangle) :=
  ⟨(((IsometryEquiv.constSMul g).toHomeomorph.image _).symm).trans triangleHomeomorph⟩

end Geodesic

end Hyperbolic
