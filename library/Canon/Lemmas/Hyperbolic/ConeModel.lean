/-
The model hyperbolic cone: its distance function, and Fermi coordinates of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Angle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# The model hyperbolic cone

Lemmas on the distance function of the model hyperbolic cone of cone angle `α`, stated for the
formula itself, and on the cylindrical (Fermi) coordinates of hyperbolic 3-space around its
vertical axis.

## Main results

* `Hyperbolic.ConeModel.rawDist`: the distance formula of the model cone, with
  `rawDist_self`, `rawDist_comm`, `rawDist_eq_zero_iff`, `rawDist_triangle`.
* `Hyperbolic.ConeModel.fermiPolar`: the point of the upper half-space with cylindrical
  coordinates `(r, θ, ζ)` around the vertical axis, and `cosh_dist_fermiPolar`, the law of cosines
  in these coordinates.
* `Hyperbolic.ConeModel.fermi`, `dist_fermi`, `fermi_bijective`: for the cone angle `2π` the model
  cone is hyperbolic 3-space.
* `Hyperbolic.ConeSpace`: the model cone of positive cone angle as a metric space;
  `ConeSpace.exists_smooth_chart`: off its axis it is locally isometric to hyperbolic space;
  `ConeSpace.eq_two_pi_of_smooth_chart`: at the axis it is so only for the cone angle `2π`.
* `Hyperbolic.ConeModel.exists_antipode`, `antipode_unique`: point reflections of hyperbolic space;
  `eq_two_pi_of_cone_chart_upperHalfSpace`: hyperbolic space is locally a cone of angle `α` about
  its vertical axis only for `α = 2π`.
* `Hyperbolic.ConeModel.tendsto_mul_rawDist_circle`: the circle of radius `r` about the axis of
  the cone of angle `α` has length `α sinh r`.
* `Hyperbolic.ConeModel.HasSmoothChart`, `HasConeChart`: the two kinds of charts of a cone
  manifold, with their invariance under isometries and the non-emptiness of small spheres;
  `hasSmoothChart_subtype_of_isOpen`: the points of an open subset of hyperbolic space have
  charts of the first kind; `isClosed_of_charts`, `HasConeChart.exists_geodesic`: the singular
  set is closed, for cone angles other than `2π`, and locally a geodesic;
  `HasConeChart.of_mem_ball`, `HasSmoothChart.of_isometry`, `HasConeChart.of_isometry`,
  `HasConeChart.of_image_ball`: charts about the other points of a chart, and charts carried
  along a distance-preserving map onto an open set or along a map that is distance-preserving on
  a ball.
-/

open Real ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace ConeModel

/-- The angle at the axis between the directions of `w` and `w'` in the model cone of cone angle
`α`: the angular distance of the two directions on a circle of length `α`, capped at `π`. -/
def angle (α : ℝ) (w w' : ℂ) : ℝ :=
  min (α / (2 * π) * |Complex.arg (w * conj w')|) π

/-- The right-hand side of the law of cosines in cylindrical coordinates: the hyperbolic cosine of
the distance between two points at distances `r` and `r'` from a geodesic, whose heights along it
differ by `h` and which are seen from it under the angle `φ`. -/
def cylCosh (h r r' φ : ℝ) : ℝ :=
  cosh h * cosh r * cosh r' - sinh r * sinh r' * cos φ

/-- The hyperbolic cosine of the distance of two points of the model cone of cone angle `α`. -/
def coshDist (α : ℝ) (p q : ℂ × ℝ) : ℝ :=
  cylCosh (p.2 - q.2) ‖p.1‖ ‖q.1‖ (angle α p.1 q.1)

/-- The distance of two points of the model cone of cone angle `α`. -/
def rawDist (α : ℝ) (p q : ℂ × ℝ) : ℝ :=
  arcosh (coshDist α p q)

theorem angle_le_pi (α : ℝ) (w w' : ℂ) : angle α w w' ≤ π :=
  min_le_right _ _

theorem angle_nonneg {α : ℝ} (hα : 0 ≤ α) (w w' : ℂ) : 0 ≤ angle α w w' :=
  le_min (mul_nonneg (div_nonneg hα (by positivity)) (abs_nonneg _)) pi_pos.le

theorem abs_arg_mul_conj_comm (w w' : ℂ) :
    |Complex.arg (w' * conj w)| = |Complex.arg (w * conj w')| := by
  have h : w' * conj w = conj (w * conj w') := by simp [mul_comm]
  rw [h, Complex.arg_conj]
  split_ifs with h'
  · rw [h']
  · rw [abs_neg]

theorem angle_comm (α : ℝ) (w w' : ℂ) : angle α w w' = angle α w' w := by
  unfold angle
  rw [abs_arg_mul_conj_comm]

theorem angle_self (α : ℝ) (w : ℂ) : angle α w w = 0 := by
  unfold angle
  rw [Complex.mul_conj, Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg w)]
  simp [pi_pos.le]

/-- The law of cosines gives a value at least `1` for non-negative distances from the axis. -/
theorem one_le_cylCosh (h : ℝ) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (φ : ℝ) :
    1 ≤ cylCosh h r r' φ := by
  unfold cylCosh
  have h1 := one_le_cosh h
  have h2 := one_le_cosh (r - r')
  rw [cosh_sub] at h2
  have h3 : 0 ≤ sinh r := sinh_nonneg_iff.2 hr
  have h4 : 0 ≤ sinh r' := sinh_nonneg_iff.2 hr'
  have h5 := cos_le_one φ
  have h6 := cosh_pos r
  have h7 := cosh_pos r'
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (mul_pos h6 h7).le,
    mul_nonneg (mul_nonneg h3 h4) (sub_nonneg.2 h5)]

/-- The law of cosines is monotone in the angle, between `0` and `π`. -/
theorem cylCosh_le_cylCosh (h : ℝ) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') {φ φ' : ℝ}
    (h0 : 0 ≤ φ) (hφ : φ ≤ φ') (hπ : φ' ≤ π) : cylCosh h r r' φ ≤ cylCosh h r r' φ' := by
  unfold cylCosh
  have h3 : 0 ≤ sinh r := sinh_nonneg_iff.2 hr
  have h4 : 0 ≤ sinh r' := sinh_nonneg_iff.2 hr'
  have h5 := cos_le_cos_of_nonneg_of_le_pi h0 hπ hφ
  nlinarith [mul_nonneg (mul_nonneg h3 h4) (sub_nonneg.2 h5)]

theorem one_le_coshDist (α : ℝ) (p q : ℂ × ℝ) : 1 ≤ coshDist α p q :=
  one_le_cylCosh _ (norm_nonneg _) (norm_nonneg _) _

theorem cosh_rawDist (α : ℝ) (p q : ℂ × ℝ) : cosh (rawDist α p q) = coshDist α p q :=
  cosh_arcosh (one_le_coshDist α p q)

theorem rawDist_nonneg (α : ℝ) (p q : ℂ × ℝ) : 0 ≤ rawDist α p q :=
  arcosh_nonneg (one_le_coshDist α p q)

theorem coshDist_comm (α : ℝ) (p q : ℂ × ℝ) : coshDist α p q = coshDist α q p := by
  unfold coshDist cylCosh
  rw [angle_comm α p.1 q.1, ← neg_sub q.2 p.2, cosh_neg]
  ring

theorem rawDist_comm (α : ℝ) (p q : ℂ × ℝ) : rawDist α p q = rawDist α q p := by
  unfold rawDist
  rw [coshDist_comm]

theorem coshDist_self (α : ℝ) (p : ℂ × ℝ) : coshDist α p p = 1 := by
  unfold coshDist cylCosh
  rw [angle_self, sub_self, cosh_zero, cos_zero]
  nlinarith [cosh_sq ‖p.1‖]

theorem rawDist_self (α : ℝ) (p : ℂ × ℝ) : rawDist α p p = 0 := by
  rw [rawDist, coshDist_self, arcosh_zero]

/-- The hyperbolic cosine takes the value `1` only at `0`. -/
theorem eq_zero_of_cosh_eq_one {x : ℝ} (h : cosh x = 1) : x = 0 := by
  by_contra hx
  exact (one_lt_cosh.2 hx).ne' h

/-- Two complex numbers of the same modulus and the same direction are equal. -/
theorem eq_of_arg_mul_conj_eq_zero {w w' : ℂ} (hn : ‖w‖ = ‖w'‖)
    (h : Complex.arg (w * conj w') = 0) : w = w' := by
  by_cases hw' : w' = 0
  · rw [hw', norm_zero, norm_eq_zero] at hn
    rw [hn, hw']
  · rw [Complex.arg_eq_zero_iff] at h
    have h1 : ‖w * conj w'‖ = (w * conj w').re := by
      rw [← Complex.abs_re_eq_norm.2 h.2, abs_of_nonneg h.1]
    have h2 : ‖w * conj w'‖ = Complex.normSq w' := by
      rw [norm_mul, Complex.norm_conj, hn, Complex.normSq_eq_norm_sq, sq]
    have hz : w * conj w' = w' * conj w' := by
      rw [Complex.mul_conj]
      apply Complex.ext
      · rw [Complex.ofReal_re, ← h2, h1]
      · rw [Complex.ofReal_im, h.2]
    exact mul_right_cancel₀ (by simpa using hw') hz

theorem rawDist_eq_zero_iff {α : ℝ} (hα : 0 < α) {p q : ℂ × ℝ} : rawDist α p q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [rawDist, arcosh_eq_zero_iff (one_le_coshDist α p q)] at h
    unfold coshDist cylCosh at h
    have h1 := one_le_cosh (p.2 - q.2)
    have h2 := one_le_cosh (‖p.1‖ - ‖q.1‖)
    have h2' := h2
    rw [cosh_sub] at h2
    have h3 : 0 ≤ sinh ‖p.1‖ := sinh_nonneg_iff.2 (norm_nonneg _)
    have h4 : 0 ≤ sinh ‖q.1‖ := sinh_nonneg_iff.2 (norm_nonneg _)
    have h5 := cos_le_one (angle α p.1 q.1)
    have h6 := cosh_pos ‖p.1‖
    have h7 := cosh_pos ‖q.1‖
    have e1 := mul_nonneg (sub_nonneg.2 h1) (mul_pos h6 h7).le
    have e2 := mul_nonneg (mul_nonneg h3 h4) (sub_nonneg.2 h5)
    have hA : (cosh (p.2 - q.2) - 1) * (cosh ‖p.1‖ * cosh ‖q.1‖) = 0 := by nlinarith
    have hB : sinh ‖p.1‖ * sinh ‖q.1‖ * (1 - cos (angle α p.1 q.1)) = 0 := by nlinarith
    have hC : cosh (‖p.1‖ - ‖q.1‖) = 1 := by rw [cosh_sub]; nlinarith
    have hn : ‖p.1‖ = ‖q.1‖ := sub_eq_zero.1 (eq_zero_of_cosh_eq_one hC)
    have hζ : p.2 = q.2 := by
      rcases mul_eq_zero.1 hA with hA' | hA'
      · exact sub_eq_zero.1 (eq_zero_of_cosh_eq_one (sub_eq_zero.1 hA'))
      · exact absurd hA' (mul_pos h6 h7).ne'
    have hw : p.1 = q.1 := by
      rcases mul_eq_zero.1 hB with hB' | hB'
      · have hp : p.1 = 0 := by
          rcases mul_eq_zero.1 hB' with h0 | h0
          · exact norm_eq_zero.1 (sinh_eq_zero.1 h0)
          · rw [← norm_eq_zero, hn]
            exact sinh_eq_zero.1 h0
        have hq : q.1 = 0 := by rw [← norm_eq_zero, ← hn, hp, norm_zero]
        rw [hp, hq]
      · have hcos : cos (angle α p.1 q.1) = 1 := by linarith
        have hang : angle α p.1 q.1 = 0 :=
          (cos_eq_one_iff_of_lt_of_lt (by linarith [angle_nonneg hα.le p.1 q.1, pi_pos])
            (by linarith [angle_le_pi α p.1 q.1, pi_pos])).1 hcos
        unfold angle at hang
        have hk : 0 < α / (2 * π) := div_pos hα (by positivity)
        have harg : Complex.arg (p.1 * conj q.1) = 0 := by
          rcases min_choice (α / (2 * π) * |Complex.arg (p.1 * conj q.1)|) π with hm | hm
          · rw [hm] at hang
            rcases mul_eq_zero.1 hang with h0 | h0
            · exact absurd h0 hk.ne'
            · exact abs_eq_zero.1 h0
          · rw [hm] at hang
            exact absurd hang pi_pos.ne'
        exact eq_of_arg_mul_conj_eq_zero hn harg
    exact Prod.ext hw hζ
  · rintro rfl
    exact rawDist_self α p

/-- The point of the upper half-space with cylindrical coordinates `(r, θ, ζ)` around the vertical
axis: `ζ` is the height along the axis, measured as the logarithm of the Euclidean height, `r` is
the distance from the axis and `θ` is the angle of rotation about it. -/
def fermiPolar (r θ ζ : ℝ) : UpperHalfSpace :=
  UpperHalfSpace.mk (((exp ζ * tanh r : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) (exp ζ / cosh r)
    (div_pos (exp_pos ζ) (cosh_pos r))

theorem fermiPolar_z (r θ ζ : ℝ) :
    (fermiPolar r θ ζ).z = ((exp ζ * tanh r : ℝ) : ℂ) * Complex.exp (θ * Complex.I) :=
  rfl

theorem fermiPolar_t (r θ ζ : ℝ) : (fermiPolar r θ ζ).t = exp ζ / cosh r :=
  rfl

theorem normSq_polar_sub (a b θ θ' : ℝ) :
    Complex.normSq ((a : ℂ) * Complex.exp (θ * Complex.I) - (b : ℂ) * Complex.exp (θ' * Complex.I))
      = a ^ 2 + b ^ 2 - 2 * a * b * cos (θ - θ') := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.normSq_apply, cos_sub]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq θ']

/-- The law of cosines in cylindrical coordinates around the vertical axis. -/
theorem cosh_dist_fermiPolar (r θ ζ r' θ' ζ' : ℝ) :
    cosh (dist (fermiPolar r θ ζ) (fermiPolar r' θ' ζ')) = cylCosh (ζ - ζ') r r' (θ - θ') := by
  rw [UpperHalfSpace.cosh_dist, fermiPolar_z, fermiPolar_z, fermiPolar_t, fermiPolar_t,
    normSq_polar_sub, cylCosh, cosh_eq (ζ - ζ'), neg_sub, exp_sub, exp_sub, tanh_eq_sinh_div_cosh,
    tanh_eq_sinh_div_cosh]
  have hC := cosh_pos r
  have hC' := cosh_pos r'
  have hE := exp_pos ζ
  have hE' := exp_pos ζ'
  have h1 := cosh_sq r
  have h2 := cosh_sq r'
  field_simp
  linear_combination (-(exp ζ ^ 2 * cosh r' ^ 2)) * h1 + (-(exp ζ' ^ 2 * cosh r ^ 2)) * h2

/-- The distance of two points given in cylindrical coordinates, for non-negative distances from
the axis. -/
theorem dist_fermiPolar (r θ ζ r' θ' ζ' : ℝ) :
    dist (fermiPolar r θ ζ) (fermiPolar r' θ' ζ') = arcosh (cylCosh (ζ - ζ') r r' (θ - θ')) := by
  rw [← cosh_dist_fermiPolar, arcosh_cosh dist_nonneg]

/-- Every point of the upper half-space has cylindrical coordinates, with a non-negative distance
from the axis and an angle in `(-π, π]`. -/
theorem exists_fermiPolar_eq (P : UpperHalfSpace) :
    ∃ r θ ζ : ℝ, 0 ≤ r ∧ θ ∈ Set.Ioc (-π) π ∧ fermiPolar r θ ζ = P := by
  have ht := P.t_pos
  set R : ℝ := √(Complex.normSq P.z + P.t ^ 2) with hR
  have hRt : P.t ≤ R := by
    rw [hR]
    exact le_sqrt_of_sq_le (by linarith [Complex.normSq_nonneg P.z])
  have hR0 : 0 < R := lt_of_lt_of_le ht hRt
  have hRsq : R ^ 2 = Complex.normSq P.z + P.t ^ 2 :=
    sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
  have h1 : 1 ≤ R / P.t := (one_le_div ht).2 hRt
  refine ⟨arcosh (R / P.t), Complex.arg P.z, log R, arcosh_nonneg h1,
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, ?_⟩
  apply UpperHalfSpace.ext
  · rw [fermiPolar_z, exp_log hR0, tanh_arcosh h1]
    have h2 : R * (√((R / P.t) ^ 2 - 1) / (R / P.t)) = ‖P.z‖ := by
      have h3 : √((R / P.t) ^ 2 - 1) = ‖P.z‖ / P.t := by
        rw [sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
        rw [Complex.normSq_eq_norm_sq] at hRsq
        field_simp
        nlinarith
      rw [h3]
      field_simp
    rw [h2]
    exact Complex.norm_mul_exp_arg_mul_I P.z
  · rw [fermiPolar_t, exp_log hR0, cosh_arcosh h1]
    field_simp

theorem cylCosh_neg (h r r' φ : ℝ) : cylCosh h r r' (-φ) = cylCosh h r r' φ := by
  unfold cylCosh
  rw [cos_neg]

/-- The triangle inequality for three points given by their distances from the axis, their heights
and three angles of which the third is at most the sum of the other two: by comparison with three
points of hyperbolic space. -/
theorem arcosh_cylCosh_triangle (ζ₁ ζ₂ ζ₃ : ℝ) {r₁ r₂ r₃ a b c : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (h₃ : 0 ≤ r₃) (haπ : a ≤ π) (hbπ : b ≤ π) (hc : 0 ≤ c) (hcπ : c ≤ π) (hcab : c ≤ a + b) :
    arcosh (cylCosh (ζ₁ - ζ₃) r₁ r₃ c) ≤
      arcosh (cylCosh (ζ₁ - ζ₂) r₁ r₂ a) + arcosh (cylCosh (ζ₂ - ζ₃) r₂ r₃ b) := by
  have pos : ∀ (h : ℝ) {r r' : ℝ}, 0 ≤ r → 0 ≤ r' → ∀ φ, 0 < cylCosh h r r' φ :=
    fun h r r' hr hr' φ => lt_of_lt_of_le one_pos (one_le_cylCosh h hr hr' φ)
  have h12 : dist (fermiPolar r₁ 0 ζ₁) (fermiPolar r₂ a ζ₂) =
      arcosh (cylCosh (ζ₁ - ζ₂) r₁ r₂ a) := by
    rw [dist_fermiPolar, zero_sub, cylCosh_neg]
  rcases le_or_gt (a + b) π with hab | hab
  · have h23 : dist (fermiPolar r₂ a ζ₂) (fermiPolar r₃ (a + b) ζ₃) =
        arcosh (cylCosh (ζ₂ - ζ₃) r₂ r₃ b) := by
      rw [dist_fermiPolar, sub_add_cancel_left, cylCosh_neg]
    have h13 : arcosh (cylCosh (ζ₁ - ζ₃) r₁ r₃ c) ≤
        dist (fermiPolar r₁ 0 ζ₁) (fermiPolar r₃ (a + b) ζ₃) := by
      rw [dist_fermiPolar, zero_sub, cylCosh_neg]
      exact (arcosh_le_arcosh (pos _ h₁ h₃ _) (pos _ h₁ h₃ _)).2
        (cylCosh_le_cylCosh _ h₁ h₃ hc hcab hab)
    calc arcosh (cylCosh (ζ₁ - ζ₃) r₁ r₃ c)
        ≤ dist (fermiPolar r₁ 0 ζ₁) (fermiPolar r₃ (a + b) ζ₃) := h13
      _ ≤ dist (fermiPolar r₁ 0 ζ₁) (fermiPolar r₂ a ζ₂) +
          dist (fermiPolar r₂ a ζ₂) (fermiPolar r₃ (a + b) ζ₃) := dist_triangle _ _ _
      _ = _ := by rw [h12, h23]
  · have h23 : dist (fermiPolar r₂ a ζ₂) (fermiPolar r₃ π ζ₃) ≤
        arcosh (cylCosh (ζ₂ - ζ₃) r₂ r₃ b) := by
      rw [dist_fermiPolar, ← neg_sub π a, cylCosh_neg]
      exact (arcosh_le_arcosh (pos _ h₂ h₃ _) (pos _ h₂ h₃ _)).2
        (cylCosh_le_cylCosh _ h₂ h₃ (by linarith) (by linarith) hbπ)
    have h13 : arcosh (cylCosh (ζ₁ - ζ₃) r₁ r₃ c) ≤
        dist (fermiPolar r₁ 0 ζ₁) (fermiPolar r₃ π ζ₃) := by
      rw [dist_fermiPolar, zero_sub, cylCosh_neg]
      exact (arcosh_le_arcosh (pos _ h₁ h₃ _) (pos _ h₁ h₃ _)).2
        (cylCosh_le_cylCosh _ h₁ h₃ hc hcπ le_rfl)
    calc arcosh (cylCosh (ζ₁ - ζ₃) r₁ r₃ c)
        ≤ dist (fermiPolar r₁ 0 ζ₁) (fermiPolar r₃ π ζ₃) := h13
      _ ≤ dist (fermiPolar r₁ 0 ζ₁) (fermiPolar r₂ a ζ₂) +
          dist (fermiPolar r₂ a ζ₂) (fermiPolar r₃ π ζ₃) := dist_triangle _ _ _
      _ ≤ _ := by rw [h12]; exact add_le_add_right h23 _

/-- The angular distance of two non-zero complex numbers is their unoriented angle. -/
theorem abs_arg_mul_conj_eq_angle {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    |Complex.arg (x * conj y)| = InnerProductGeometry.angle x y := by
  rw [Complex.angle_eq_abs_arg hx hy]
  have h : x * conj y = ((Complex.normSq y : ℝ) : ℂ) * (x / y) := by
    rw [← Complex.mul_conj]
    field_simp
  rw [h, Complex.arg_real_mul _ (Complex.normSq_pos.2 hy)]

theorem abs_arg_mul_conj_triangle {w₁ w₂ w₃ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) (h₃ : w₃ ≠ 0) :
    |Complex.arg (w₁ * conj w₃)| ≤
      |Complex.arg (w₁ * conj w₂)| + |Complex.arg (w₂ * conj w₃)| := by
  rw [abs_arg_mul_conj_eq_angle h₁ h₃, abs_arg_mul_conj_eq_angle h₁ h₂,
    abs_arg_mul_conj_eq_angle h₂ h₃]
  exact InnerProductGeometry.angle_le_angle_add_angle w₁ w₂ w₃

/-- The triangle inequality for the angles at the axis of three points off the axis. -/
theorem angle_triangle {α : ℝ} (hα : 0 ≤ α) {w₁ w₂ w₃ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0)
    (h₃ : w₃ ≠ 0) : angle α w₁ w₃ ≤ angle α w₁ w₂ + angle α w₂ w₃ := by
  unfold angle
  have hk : 0 ≤ α / (2 * π) := div_nonneg hα (by positivity)
  have h := mul_le_mul_of_nonneg_left (abs_arg_mul_conj_triangle h₁ h₂ h₃) hk
  rw [mul_add] at h
  have hu : 0 ≤ α / (2 * π) * |Complex.arg (w₁ * conj w₂)| := mul_nonneg hk (abs_nonneg _)
  have hv : 0 ≤ α / (2 * π) * |Complex.arg (w₂ * conj w₃)| := mul_nonneg hk (abs_nonneg _)
  have hπ := pi_pos
  rcases le_total (α / (2 * π) * |Complex.arg (w₁ * conj w₂)|) π with h1 | h1 <;>
    rcases le_total (α / (2 * π) * |Complex.arg (w₂ * conj w₃)|) π with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    exact (min_le_left _ _).trans h
  · rw [min_eq_left h1, min_eq_right h2]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_left h2]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_right h2]
    exact (min_le_right _ _).trans (by linarith)

/-- The triangle inequality for the distance of the model cone. -/
theorem rawDist_triangle {α : ℝ} (hα : 0 ≤ α) (p₁ p₂ p₃ : ℂ × ℝ) :
    rawDist α p₁ p₃ ≤ rawDist α p₁ p₂ + rawDist α p₂ p₃ := by
  unfold rawDist coshDist
  have n₁ := norm_nonneg p₁.1
  have n₂ := norm_nonneg p₂.1
  have n₃ := norm_nonneg p₃.1
  have hπ := pi_pos.le
  by_cases h₂ : p₂.1 = 0
  · have e12 : cylCosh (p₁.2 - p₂.2) ‖p₁.1‖ ‖p₂.1‖ (angle α p₁.1 p₂.1) =
        cylCosh (p₁.2 - p₂.2) ‖p₁.1‖ ‖p₂.1‖ (angle α p₁.1 p₃.1) := by
      unfold cylCosh
      rw [h₂]
      simp
    have e23 : cylCosh (p₂.2 - p₃.2) ‖p₂.1‖ ‖p₃.1‖ (angle α p₂.1 p₃.1) =
        cylCosh (p₂.2 - p₃.2) ‖p₂.1‖ ‖p₃.1‖ 0 := by
      unfold cylCosh
      rw [h₂]
      simp
    rw [e12, e23]
    exact arcosh_cylCosh_triangle _ _ _ n₁ n₂ n₃ (angle_le_pi _ _ _) hπ (angle_nonneg hα _ _)
      (angle_le_pi _ _ _) (by linarith)
  by_cases h₁ : p₁.1 = 0
  · have e13 : cylCosh (p₁.2 - p₃.2) ‖p₁.1‖ ‖p₃.1‖ (angle α p₁.1 p₃.1) =
        cylCosh (p₁.2 - p₃.2) ‖p₁.1‖ ‖p₃.1‖ 0 := by
      unfold cylCosh
      rw [h₁]
      simp
    rw [e13]
    exact arcosh_cylCosh_triangle _ _ _ n₁ n₂ n₃ (angle_le_pi _ _ _) (angle_le_pi _ _ _) le_rfl hπ
      (add_nonneg (angle_nonneg hα _ _) (angle_nonneg hα _ _))
  by_cases h₃ : p₃.1 = 0
  · have e13 : cylCosh (p₁.2 - p₃.2) ‖p₁.1‖ ‖p₃.1‖ (angle α p₁.1 p₃.1) =
        cylCosh (p₁.2 - p₃.2) ‖p₁.1‖ ‖p₃.1‖ 0 := by
      unfold cylCosh
      rw [h₃]
      simp
    rw [e13]
    exact arcosh_cylCosh_triangle _ _ _ n₁ n₂ n₃ (angle_le_pi _ _ _) (angle_le_pi _ _ _) le_rfl hπ
      (add_nonneg (angle_nonneg hα _ _) (angle_nonneg hα _ _))
  exact arcosh_cylCosh_triangle _ _ _ n₁ n₂ n₃ (angle_le_pi _ _ _) (angle_le_pi _ _ _)
    (angle_nonneg hα _ _) (angle_le_pi _ _ _) (angle_triangle hα h₁ h₂ h₃)

/-- Fermi coordinates of hyperbolic space around the vertical axis: the pair `(w, ζ)` is sent to
the point at height `ζ` along the axis, at distance `|w|` from it, in the direction of `w`. -/
def fermi (p : ℂ × ℝ) : UpperHalfSpace :=
  fermiPolar ‖p.1‖ (Complex.arg p.1) p.2

theorem sinh_mul_cos_arg (w w' : ℂ) :
    sinh ‖w‖ * sinh ‖w'‖ * cos (Complex.arg w - Complex.arg w') =
      sinh ‖w‖ * sinh ‖w'‖ * cos (Complex.arg (w * conj w')) := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases hw' : w' = 0
  · simp [hw']
  congr 1
  rw [← Real.Angle.cos_coe, ← Real.Angle.cos_coe,
    Complex.arg_mul_coe_angle hw (by simpa using hw'), Complex.arg_conj_coe_angle,
    Real.Angle.coe_sub, sub_eq_add_neg]

theorem angle_two_pi (w w' : ℂ) : angle (2 * π) w w' = |Complex.arg (w * conj w')| := by
  unfold angle
  rw [div_self (by positivity), one_mul, min_eq_left (Complex.abs_arg_le_pi _)]

/-- For the cone angle `2π` the distance of the model cone is the hyperbolic distance in Fermi
coordinates. -/
theorem cosh_dist_fermi (p q : ℂ × ℝ) :
    cosh (dist (fermi p) (fermi q)) = coshDist (2 * π) p q := by
  rw [fermi, fermi, cosh_dist_fermiPolar, coshDist, cylCosh, cylCosh, angle_two_pi, cos_abs,
    sinh_mul_cos_arg]

theorem dist_fermi (p q : ℂ × ℝ) : dist (fermi p) (fermi q) = rawDist (2 * π) p q := by
  rw [rawDist, ← cosh_dist_fermi, arcosh_cosh dist_nonneg]

theorem fermi_injective : Function.Injective fermi := fun p q h => by
  have h0 : rawDist (2 * π) p q = 0 := by rw [← dist_fermi, h, dist_self]
  exact (rawDist_eq_zero_iff (by positivity)).1 h0

theorem fermi_surjective : Function.Surjective fermi := fun P => by
  obtain ⟨r, θ, ζ, hr, hθ, rfl⟩ := exists_fermiPolar_eq P
  refine ⟨((r : ℂ) * Complex.exp (θ * Complex.I), ζ), ?_⟩
  unfold fermi
  rcases hr.eq_or_lt with rfl | hr
  · apply UpperHalfSpace.ext
    · simp [fermiPolar_z]
    · simp [fermiPolar_t]
  · have h1 : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs,
        abs_of_pos hr]
    have h2 : Complex.arg ((r : ℂ) * Complex.exp (θ * Complex.I)) = θ := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hr hθ
    simp only [h1, h2]

theorem fermi_bijective : Function.Bijective fermi :=
  ⟨fermi_injective, fermi_surjective⟩

/-- The distance of two points of the axis is the difference of their heights. -/
theorem rawDist_axis (α ζ ζ' : ℝ) : rawDist α ((0 : ℂ), ζ) ((0 : ℂ), ζ') = |ζ - ζ'| := by
  unfold rawDist coshDist cylCosh
  simp only [norm_zero, sinh_zero, cosh_zero, mul_one, zero_mul, sub_zero]
  rw [← cosh_abs, arcosh_cosh (abs_nonneg _)]

/-- The hyperbolic cosine of the distance of a point from a point of the axis. -/
theorem coshDist_axis_right (α : ℝ) (p : ℂ × ℝ) (ζ₀ : ℝ) :
    coshDist α p ((0 : ℂ), ζ₀) = cosh (p.2 - ζ₀) * cosh ‖p.1‖ := by
  unfold coshDist cylCosh
  simp

/-- The distance of a point from the point of the axis at the same height is the modulus of its
first coordinate. -/
theorem rawDist_axis_foot (α : ℝ) (w : ℂ) (ζ : ℝ) : rawDist α (w, ζ) ((0 : ℂ), ζ) = ‖w‖ := by
  rw [rawDist, coshDist_axis_right]
  simp only [sub_self, cosh_zero, one_mul]
  exact arcosh_cosh (norm_nonneg w)

end ConeModel

/-- The model hyperbolic cone of cone angle `α`: the pairs `(w, ζ)` of a complex number and a real
number, with the distance `ConeModel.rawDist α`. -/
def ConeSpace (_α : ℝ) : Type :=
  ℂ × ℝ

namespace ConeSpace

variable {α : ℝ}

/-- The coordinates `(w, ζ)` of a point of the model cone. -/
def coords (p : ConeSpace α) : ℂ × ℝ :=
  p

/-- The point of the model cone with coordinates `(w, ζ)`. -/
def ofCoords (α : ℝ) (c : ℂ × ℝ) : ConeSpace α :=
  c

@[simp]
theorem coords_ofCoords (c : ℂ × ℝ) : (ofCoords α c).coords = c :=
  rfl

@[simp]
theorem ofCoords_coords (p : ConeSpace α) : ofCoords α p.coords = p :=
  rfl

/-- The model cone of positive cone angle is a metric space. -/
instance instMetricSpace [hα : Fact (0 < α)] : MetricSpace (ConeSpace α) where
  dist p q := ConeModel.rawDist α p.coords q.coords
  dist_self p := ConeModel.rawDist_self α p.coords
  dist_comm p q := ConeModel.rawDist_comm α p.coords q.coords
  dist_triangle p q r := ConeModel.rawDist_triangle hα.out.le p.coords q.coords r.coords
  eq_of_dist_eq_zero h := (ConeModel.rawDist_eq_zero_iff hα.out).1 h

theorem dist_eq [Fact (0 < α)] (p q : ConeSpace α) :
    dist p q = ConeModel.rawDist α p.coords q.coords :=
  rfl

/-- The axis of the model cone: the points `(0, ζ)`. -/
def axis (α : ℝ) : Set (ConeSpace α) :=
  {p | p.coords.1 = 0}

theorem mem_axis {p : ConeSpace α} : p ∈ axis α ↔ p.coords.1 = 0 :=
  Iff.rfl

end ConeSpace

namespace ConeModel

/-- A bound on the law of cosines by the hyperbolic cosine of a small radius bounds the distance
from the axis from below and the angle from above. -/
theorem lt_of_cylCosh_lt {h r r₀ φ ε η : ℝ} (hr : 0 ≤ r) (hr₀ : 0 < r₀) (hφπ : φ ≤ π)
    (hε0 : 0 ≤ ε) (hε : ε ≤ r₀ / 2) (hη0 : 0 ≤ η)
    (hε' : cosh ε ≤ 1 + (1 - cos η) * sinh (r₀ / 2) * sinh r₀)
    (hlt : cylCosh h r r₀ φ < cosh ε) : r₀ / 2 < r ∧ φ < η := by
  have hS : 0 ≤ sinh r := sinh_nonneg_iff.2 hr
  have hS₀ : 0 < sinh r₀ := sinh_pos_iff.2 hr₀
  have hc : 0 ≤ 1 - cos φ := sub_nonneg.2 (cos_le_one φ)
  have h1 : cosh (r - r₀) + sinh r * sinh r₀ * (1 - cos φ) ≤ cylCosh h r r₀ φ := by
    unfold cylCosh
    rw [cosh_sub]
    nlinarith [mul_nonneg (sub_nonneg.2 (one_le_cosh h)) (mul_pos (cosh_pos r) (cosh_pos r₀)).le]
  have h2 : cosh (r - r₀) < cosh ε :=
    lt_of_le_of_lt (by nlinarith [mul_nonneg (mul_nonneg hS hS₀.le) hc]) (lt_of_le_of_lt h1 hlt)
  have h3 : |r - r₀| < ε := by
    have := cosh_lt_cosh.1 h2
    rwa [abs_of_nonneg hε0] at this
  have h4 : r₀ / 2 < r := by linarith [(abs_lt.1 h3).1]
  refine ⟨h4, ?_⟩
  by_contra hcon
  have h5 : cos φ ≤ cos η := cos_le_cos_of_nonneg_of_le_pi hη0 hφπ (not_lt.1 hcon)
  have h6 : sinh (r₀ / 2) < sinh r := sinh_lt_sinh.2 h4
  have h7 : 0 < sinh (r₀ / 2) := sinh_pos_iff.2 (by positivity)
  have h8 : sinh r * sinh r₀ * (1 - cos φ) < (1 - cos η) * sinh (r₀ / 2) * sinh r₀ := by
    have := one_le_cosh (r - r₀)
    linarith
  have h9 : (1 - cos η) * sinh (r₀ / 2) * sinh r₀ ≤ sinh r * sinh r₀ * (1 - cos φ) := by
    have e1 : (1 - cos η) * (sinh (r₀ / 2) * sinh r₀) ≤ (1 - cos φ) * (sinh (r₀ / 2) * sinh r₀) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos h7 hS₀).le
    have e2 : (1 - cos φ) * (sinh (r₀ / 2) * sinh r₀) ≤ (1 - cos φ) * (sinh r * sinh r₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6.le hS₀.le) hc
    linarith
  linarith

/-- The argument of `z₁ * conj z₂` for two complex numbers in the open right half-plane. -/
theorem arg_mul_conj_of_abs_lt {z₁ z₂ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0)
    (ha₁ : |Complex.arg z₁| < π / 2) (ha₂ : |Complex.arg z₂| < π / 2) :
    Complex.arg (z₁ * conj z₂) = Complex.arg z₁ - Complex.arg z₂ := by
  have h3 : Complex.arg (conj z₂) = -Complex.arg z₂ := by
    rw [Complex.arg_conj, if_neg]
    intro h
    rw [h, abs_of_pos pi_pos] at ha₂
    linarith [pi_pos]
  have h4 : conj z₂ ≠ 0 := by simpa using h₂
  rw [Complex.arg_mul h₁ h4, h3, sub_eq_add_neg]
  rw [h3]
  constructor <;> linarith [(abs_lt.1 ha₁).1, (abs_lt.1 ha₁).2, (abs_lt.1 ha₂).1, (abs_lt.1 ha₂).2]

end ConeModel

namespace ConeSpace

open ConeModel

variable {α : ℝ}

/-- A point off the axis of the model cone is the centre of a ball that is isometric to a ball of
hyperbolic space. -/
theorem exists_smooth_chart [hα' : Fact (0 < α)] (y : ConeSpace α) (hy : y ∉ axis α) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ f : ConeSpace α → UpperHalfSpace,
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b) ∧
      f '' Metric.ball y ε = Metric.ball (f y) ε := by
  have hα : 0 < α := hα'.out
  obtain ⟨w₀, ζ₀, hyc⟩ : ∃ w₀ ζ₀, y.coords = (w₀, ζ₀) := ⟨_, _, rfl⟩
  have hw₀0 : w₀ ≠ 0 := by
    intro h
    apply hy
    rw [mem_axis, hyc]
    exact h
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = ‖w₀‖ := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by rw [hr₀def]; exact norm_pos_iff.2 hw₀0
  obtain ⟨k, hk⟩ : ∃ k, k = α / (2 * π) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact div_pos hα (by positivity)
  obtain ⟨η, hη⟩ : ∃ η, η = min (π / 2) (k * (π / 2)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have hη1 : η ≤ π / 2 := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ k * (π / 2) := by rw [hη]; exact min_le_right _ _
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + (1 - cos η) * sinh (r₀ / 2) * sinh r₀ := ⟨_, rfl⟩
  have hB1 : 1 < B := by
    have h0 : cos η < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) hη0
      simpa using this
    have h1 : 0 < sinh (r₀ / 2) := sinh_pos_iff.2 (by positivity)
    have h2 : 0 < sinh r₀ := sinh_pos_iff.2 hr₀
    have := mul_pos (mul_pos (sub_pos.2 h0) h1) h2
    rw [hB]
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (r₀ / 2) (arcosh B) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by positivity) (arcosh_pos hB1)
  have hε1 : ε ≤ r₀ / 2 := by rw [hε]; exact min_le_left _ _
  have hε2 : cosh ε ≤ 1 + (1 - cos η) * sinh (r₀ / 2) * sinh r₀ := by
    have h0 : ε ≤ arcosh B := by rw [hε]; exact min_le_right _ _
    rw [← hB, ← cosh_arcosh hB1.le]
    exact cosh_le_cosh.2 (by rwa [abs_of_pos hε0, abs_of_pos (arcosh_pos hB1)])
  have hπ := pi_pos
  -- the points of the ball are far from the axis and close to `y` in angle
  have key : ∀ a ∈ Metric.ball y ε,
      r₀ / 2 < ‖a.coords.1‖ ∧ k * |Complex.arg (a.coords.1 * conj w₀)| < η := by
    intro a ha
    rw [Metric.mem_ball, dist_eq] at ha
    have h1 : cylCosh (a.coords.2 - ζ₀) ‖a.coords.1‖ r₀ (angle α a.coords.1 w₀) < cosh ε := by
      have h0 : coshDist α a.coords y.coords < cosh ε := by
        rw [← cosh_rawDist]
        exact cosh_lt_cosh.2 (by rwa [abs_of_nonneg (rawDist_nonneg _ _ _), abs_of_pos hε0])
      rw [hyc] at h0
      rw [hr₀def]
      exact h0
    obtain ⟨h2, h3⟩ := lt_of_cylCosh_lt (norm_nonneg _) hr₀ (angle_le_pi _ _ _) hε0.le hε1
      hη0.le hε2 h1
    refine ⟨h2, ?_⟩
    unfold angle at h3
    rw [← hk] at h3
    rcases min_lt_iff.1 h3 with h4 | h4
    · exact h4
    · linarith
  have isom : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε,
      dist (fermiPolar ‖a.coords.1‖ (k * Complex.arg (a.coords.1 * conj w₀)) a.coords.2)
        (fermiPolar ‖b.coords.1‖ (k * Complex.arg (b.coords.1 * conj w₀)) b.coords.2) =
        dist a b := by
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := key a ha
    obtain ⟨hb1, hb2⟩ := key b hb
    have hu : |Complex.arg (a.coords.1 * conj w₀)| < π / 2 :=
      lt_of_mul_lt_mul_left (lt_of_lt_of_le ha2 hη2) hk0.le
    have hu' : |Complex.arg (b.coords.1 * conj w₀)| < π / 2 :=
      lt_of_mul_lt_mul_left (lt_of_lt_of_le hb2 hη2) hk0.le
    have ha0 : a.coords.1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have hb0 : b.coords.1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have hcw : conj w₀ ≠ 0 := by simpa using hw₀0
    have harg : Complex.arg (a.coords.1 * conj b.coords.1) =
        Complex.arg (a.coords.1 * conj w₀) - Complex.arg (b.coords.1 * conj w₀) := by
      have h1 : a.coords.1 * conj b.coords.1 * ((Complex.normSq w₀ : ℝ) : ℂ) =
          (a.coords.1 * conj w₀) * conj (b.coords.1 * conj w₀) := by
        rw [← Complex.mul_conj, map_mul, Complex.conj_conj]
        ring
      rw [← arg_mul_conj_of_abs_lt (mul_ne_zero ha0 hcw) (mul_ne_zero hb0 hcw) hu hu', ← h1,
        Complex.arg_mul_real (Complex.normSq_pos.2 hw₀0)]
    rw [dist_fermiPolar, dist_eq, rawDist, coshDist]
    congr 1
    unfold cylCosh angle
    rw [harg, ← hk, ← mul_sub]
    have h5 :
        k * |Complex.arg (a.coords.1 * conj w₀) - Complex.arg (b.coords.1 * conj w₀)| ≤ π := by
      have := abs_sub (Complex.arg (a.coords.1 * conj w₀)) (Complex.arg (b.coords.1 * conj w₀))
      nlinarith
    rw [min_eq_left h5, ← abs_of_pos hk0, ← abs_mul, cos_abs, abs_of_pos hk0]
  have hfy : fermiPolar ‖y.coords.1‖ (k * Complex.arg (y.coords.1 * conj w₀)) y.coords.2 =
      fermiPolar r₀ 0 ζ₀ := by
    rw [hyc]
    simp only
    rw [Complex.mul_conj, Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _), mul_zero,
      hr₀def]
  refine ⟨ε, hε0, fun p => fermiPolar ‖p.coords.1‖ (k * Complex.arg (p.coords.1 * conj w₀))
    p.coords.2, isom, ?_⟩
  ext Q
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Metric.mem_ball, isom a ha y (Metric.mem_ball_self hε0)]
    exact ha
  · intro hQ
    obtain ⟨r, θ, ζ, hr, hθ, rfl⟩ := exists_fermiPolar_eq Q
    simp only at hQ
    rw [Metric.mem_ball, hfy, dist_fermiPolar, sub_zero] at hQ
    have hge := one_le_cylCosh (ζ - ζ₀) hr hr₀.le θ
    have habs : cylCosh (ζ - ζ₀) r r₀ |θ| = cylCosh (ζ - ζ₀) r r₀ θ := by
      unfold cylCosh
      rw [cos_abs]
    have h1 : cylCosh (ζ - ζ₀) r r₀ |θ| < cosh ε := by
      rw [habs, ← cosh_arcosh hge]
      exact cosh_lt_cosh.2 (by rwa [abs_of_nonneg (arcosh_nonneg hge), abs_of_pos hε0])
    have hθabs : |θ| ≤ π := abs_le.2 ⟨hθ.1.le, hθ.2⟩
    obtain ⟨h2, h3⟩ := lt_of_cylCosh_lt hr hr₀ hθabs hε0.le hε1 hη0.le hε2 h1
    have hr0 : 0 < r := by linarith
    have hθk : |θ / k| < π / 2 := by
      rw [abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
      linarith
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (r : ℂ) * Complex.exp ((θ / k : ℝ) * Complex.I) *
        ((w₀ : ℂ) / (r₀ : ℂ)) := ⟨_, rfl⟩
    have hr₀c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₀.ne'
    have hw1 : ‖w‖ = r := by
      rw [hw, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_div, Complex.norm_real,
        Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_of_pos hr0, abs_of_pos hr₀, ← hr₀def,
        div_self hr₀.ne']
      ring
    have hw2 : w * conj w₀ = ((r * r₀ : ℝ) : ℂ) *
        (Complex.cos (θ / k : ℝ) + Complex.sin (θ / k : ℝ) * Complex.I) := by
      have h0 : (w₀ : ℂ) * conj w₀ = (r₀ : ℂ) * (r₀ : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hr₀def]
        push_cast
        ring
      rw [hw, Complex.exp_mul_I]
      push_cast
      field_simp
      linear_combination (r : ℂ) * (Complex.cos (θ / k) + Complex.sin (θ / k) * Complex.I) * h0
    have hw3 : Complex.arg (w * conj w₀) = θ / k := by
      rw [hw2]
      exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos hr0 hr₀)
        ⟨by linarith [(abs_lt.1 hθk).1], by linarith [(abs_lt.1 hθk).2]⟩
    refine ⟨ofCoords α (w, ζ), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq, rawDist, coshDist, hyc]
      simp only [coords_ofCoords]
      have hang : angle α w w₀ = |θ| := by
        unfold angle
        rw [hw3, ← hk, abs_div, abs_of_pos hk0, mul_div_cancel₀ _ hk0.ne', min_eq_left hθabs]
      rw [hang, hw1, ← hr₀def, habs]
      exact hQ
    · simp only [coords_ofCoords]
      rw [hw1, hw3, mul_div_cancel₀ _ hk0.ne']

end ConeSpace

namespace ConeModel

theorem fermi_z_eq_zero_iff (p : ℂ × ℝ) : (fermi p).z = 0 ↔ p.1 = 0 := by
  unfold fermi
  rw [fermiPolar_z, mul_eq_zero]
  constructor
  · rintro (h | h)
    · rw [Complex.ofReal_eq_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (exp_pos _).ne'
      · rw [tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h
        rcases h with h | h
        · exact norm_eq_zero.1 (sinh_eq_zero.1 h)
        · exact absurd h (cosh_pos _).ne'
    · exact absurd h (Complex.exp_ne_zero _)
  · intro h
    left
    rw [h]
    simp

/-- Every point of hyperbolic space is the centre of a ball that is isometric to a ball of the
model cone of cone angle `2π`, the vertical axis corresponding to the axis of the cone. -/
theorem exists_cone_chart_upperHalfSpace (y : UpperHalfSpace) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ψ : UpperHalfSpace → ℂ × ℝ,
      (∀ a ∈ Metric.ball y ε, (ψ a).1 = 0 ↔ a ∈ {p : UpperHalfSpace | p.z = 0}) ∧
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist (2 * π) (ψ a) (ψ b) = dist a b) ∧
      ψ '' Metric.ball y ε = {c | rawDist (2 * π) (ψ y) c < ε} := by
  have hψ : ∀ a, fermi (Function.invFun fermi a) = a :=
    Function.rightInverse_invFun fermi_surjective
  have hd : ∀ a b, rawDist (2 * π) (Function.invFun fermi a) (Function.invFun fermi b) =
      dist a b := by
    intro a b
    rw [← dist_fermi, hψ, hψ]
  refine ⟨1, one_pos, Function.invFun fermi, ?_, fun a _ b _ => hd a b, ?_⟩
  · intro a _
    rw [← fermi_z_eq_zero_iff, hψ]
    rfl
  · ext c
    constructor
    · rintro ⟨a, ha, rfl⟩
      change rawDist (2 * π) (Function.invFun fermi y) (Function.invFun fermi a) < 1
      rw [hd, dist_comm]
      exact ha
    · intro hc
      refine ⟨fermi c, ?_, Function.leftInverse_invFun fermi_injective c⟩
      change rawDist (2 * π) (Function.invFun fermi y) c < 1 at hc
      rw [← dist_fermi, hψ] at hc
      rw [Metric.mem_ball, dist_comm]
      exact hc

/-- A ball that is isometric to a ball of the model cone of cone angle `2π` is isometric to a ball
of hyperbolic space. -/
theorem exists_smooth_chart_of_cone_chart {Y : Type*} [MetricSpace Y] {y : Y} {ε : ℝ}
    {ψ : Y → ℂ × ℝ}
    (hd : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist (2 * π) (ψ a) (ψ b) = dist a b)
    (him : ψ '' Metric.ball y ε = {c | rawDist (2 * π) (ψ y) c < ε}) :
    ∃ f : Y → UpperHalfSpace,
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b) ∧
      f '' Metric.ball y ε = Metric.ball (f y) ε := by
  refine ⟨fun a => fermi (ψ a), fun a ha b hb => by rw [dist_fermi, hd a ha b hb], ?_⟩
  ext Q
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h1 : ψ a ∈ {c | rawDist (2 * π) (ψ y) c < ε} := by
      rw [← him]
      exact ⟨a, ha, rfl⟩
    rw [Metric.mem_ball, dist_comm, dist_fermi]
    exact h1
  · intro hQ
    obtain ⟨c, rfl⟩ := fermi_surjective Q
    rw [Metric.mem_ball, dist_comm, dist_fermi] at hQ
    have h1 : c ∈ ψ '' Metric.ball y ε := by
      rw [him]
      exact hQ
    obtain ⟨a, ha, rfl⟩ := h1
    exact ⟨a, ha, rfl⟩

/-- The base point `(0, 1)` of the upper half-space. -/
def origin : UpperHalfSpace :=
  UpperHalfSpace.mk 0 1 one_pos

/-- The point reflection of the upper half-space at the point `(0, 1)`. -/
def reflect (p : UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk (-p.z / ((Complex.normSq p.z + p.t ^ 2 : ℝ) : ℂ))
    (p.t / (Complex.normSq p.z + p.t ^ 2))
    (div_pos p.t_pos (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos p.t_pos 2)))

theorem cosh_dist_origin (p : UpperHalfSpace) :
    cosh (dist p origin) = (Complex.normSq p.z + p.t ^ 2 + 1) / (2 * p.t) := by
  have ht := p.t_pos
  rw [UpperHalfSpace.cosh_dist]
  simp only [origin, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, sub_zero, mul_one]
  field_simp
  ring

theorem eq_of_cosh_dist_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : cosh a = cosh b) : a = b := by
  rw [← arcosh_cosh ha, ← arcosh_cosh hb, h]

theorem dist_reflect_origin (p : UpperHalfSpace) : dist (reflect p) origin = dist p origin := by
  apply eq_of_cosh_dist_eq dist_nonneg dist_nonneg
  rw [cosh_dist_origin, cosh_dist_origin]
  have ht := p.t_pos
  have hN : 0 < Complex.normSq p.z + p.t ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos ht 2)
  simp only [reflect, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t]
  rw [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal]
  field_simp
  ring

theorem dist_reflect (p : UpperHalfSpace) : dist p (reflect p) = 2 * dist p origin := by
  apply eq_of_cosh_dist_eq dist_nonneg (by positivity)
  rw [cosh_two_mul, sinh_sq, cosh_dist_origin, UpperHalfSpace.cosh_dist]
  have ht := p.t_pos
  have hN : 0 < Complex.normSq p.z + p.t ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos ht 2)
  simp only [reflect, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t]
  have h1 : p.z - -p.z / ((Complex.normSq p.z + p.t ^ 2 : ℝ) : ℂ) =
      (((Complex.normSq p.z + p.t ^ 2 + 1) / (Complex.normSq p.z + p.t ^ 2) : ℝ) : ℂ) * p.z := by
    have hN' : ((Complex.normSq p.z : ℝ) : ℂ) + (p.t : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast hN.ne'
    push_cast
    field_simp
    ring
  rw [h1, Complex.normSq_mul, Complex.normSq_ofReal]
  field_simp
  ring

/-- The point at the same distance from `(0, 1)` as `p` and at twice that distance from `p` is the
image of `p` under the point reflection. -/
theorem eq_reflect_of_dist {p q : UpperHalfSpace} (h₁ : dist q origin = dist p origin)
    (h₂ : dist p q = 2 * dist p origin) : q = reflect p := by
  have ht := p.t_pos
  have hs := q.t_pos
  have hN : 0 < Complex.normSq p.z + p.t ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos ht 2)
  have e1 : (Complex.normSq q.z + q.t ^ 2 + 1) / (2 * q.t) =
      (Complex.normSq p.z + p.t ^ 2 + 1) / (2 * p.t) := by
    rw [← cosh_dist_origin, ← cosh_dist_origin, h₁]
  have e2 : 1 + (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * p.t * q.t) =
      ((Complex.normSq p.z + p.t ^ 2 + 1) / (2 * p.t)) ^ 2 +
        (((Complex.normSq p.z + p.t ^ 2 + 1) / (2 * p.t)) ^ 2 - 1) := by
    rw [← UpperHalfSpace.cosh_dist, h₂, cosh_two_mul, sinh_sq, cosh_dist_origin]
  rw [Complex.normSq_apply, Complex.normSq_apply] at e1
  rw [Complex.normSq_apply, Complex.normSq_apply] at e2
  simp only [Complex.sub_re, Complex.sub_im] at e2
  rw [Complex.normSq_apply] at hN
  obtain ⟨x, hx⟩ : ∃ x, x = p.z.re := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p.z.im := ⟨_, rfl⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = p.t := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = q.z.re := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = q.z.im := ⟨_, rfl⟩
  obtain ⟨t', ht''⟩ : ∃ t', t' = q.t := ⟨_, rfl⟩
  rw [← hx, ← hy, ← ht', ← hx', ← hy', ← ht''] at e1 e2
  rw [← hx, ← hy, ← ht'] at hN
  rw [← ht'] at ht
  rw [← ht''] at hs
  obtain ⟨N, hNdef⟩ : ∃ N, N = x * x + y * y + t ^ 2 := ⟨_, rfl⟩
  obtain ⟨N', hN'def⟩ : ∃ N', N' = x' * x' + y' * y' + t' ^ 2 := ⟨_, rfl⟩
  rw [← hNdef] at hN e1 e2
  rw [← hN'def] at e1
  have e1' : (N' + 1) * t = (N + 1) * t' := by
    field_simp at e1
    linarith
  have e2' : 2 * t * (2 * t * t' + ((x - x') * (x - x') + (y - y') * (y - y') + (t - t') ^ 2)) =
      2 * t' * ((N + 1) ^ 2 - 2 * t ^ 2) := by
    field_simp at e2
    linarith
  have key : N * N' + 1 + 2 * (x * x' + y * y') - 2 * t * t' = 0 := by
    have h3 : (x - x') * (x - x') + (y - y') * (y - y') + (t - t') ^ 2 =
        N + N' - 2 * (x * x' + y * y') - 2 * t * t' := by
      rw [hNdef, hN'def]
      ring
    rw [h3] at e2'
    have h4 : t * (N + N' - 2 * (x * x' + y * y')) = t' * (N + 1) ^ 2 - 2 * t' * t ^ 2 := by
      nlinarith
    have h5 : t * (N + N' - 2 * (x * x' + y * y')) = t * ((N' + 1) * (N + 1) - 2 * t' * t) := by
      rw [h4]
      have : t' * (N + 1) ^ 2 = (N + 1) * t' * (N + 1) := by ring
      rw [this, ← e1']
      ring
    have h6 := mul_left_cancel₀ ht.ne' h5
    linarith
  have hsq : (N * x' + x) ^ 2 + (N * y' + y) ^ 2 + (N * t' - t) ^ 2 = 0 := by
    have : (N * x' + x) ^ 2 + (N * y' + y) ^ 2 + (N * t' - t) ^ 2 =
        N * (N * N' + 1 + 2 * (x * x' + y * y') - 2 * t * t') := by
      rw [hNdef, hN'def]
      ring
    rw [this, key, mul_zero]
  have s1 := sq_nonneg (N * x' + x)
  have s2 := sq_nonneg (N * y' + y)
  have s3 := sq_nonneg (N * t' - t)
  have hx0 : N * x' + x = 0 := by
    have h0 : (N * x' + x) ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 h0
  have hy0 : N * y' + y = 0 := by
    have h0 : (N * y' + y) ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 h0
  have ht0 : N * t' - t = 0 := by
    have h0 : (N * t' - t) ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).1 h0
  have hNc : ((Complex.normSq p.z + p.t ^ 2 : ℝ) : ℂ) = (N : ℂ) := by
    rw [hNdef, hx, hy, ht', Complex.normSq_apply]
  apply UpperHalfSpace.ext
  · simp only [reflect, UpperHalfSpace.mk_z]
    rw [hNc]
    have hNc0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    rw [eq_div_iff hNc0]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re]
      rw [← hx, ← hx']
      linarith
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im]
      rw [← hy, ← hy']
      linarith
  · simp only [reflect, UpperHalfSpace.mk_t]
    rw [Complex.normSq_apply, ← hx, ← hy, ← ht', ← hNdef, ← ht'', eq_div_iff hN.ne']
    linarith

/-- In hyperbolic space there are points at every distance from a given point. -/
theorem exists_dist_eq (P : UpperHalfSpace) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ Q : UpperHalfSpace, dist Q P = δ := by
  refine ⟨UpperHalfSpace.mk P.z (P.t * exp δ) (mul_pos P.t_pos (exp_pos δ)), ?_⟩
  apply eq_of_cosh_dist_eq dist_nonneg hδ
  rw [UpperHalfSpace.cosh_dist, cosh_eq, exp_neg]
  simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, sub_self, map_zero]
  have h1 := P.t_pos
  have h2 := exp_pos δ
  field_simp
  ring

/-- In hyperbolic space every point `X` has an antipode with respect to every point `Y`: a point at
the same distance from `Y` and at twice that distance from `X`. -/
theorem exists_antipode (Y X : UpperHalfSpace) :
    ∃ X', dist X' Y = dist X Y ∧ dist X X' = 2 * dist X Y := by
  obtain ⟨s, hs, b, hg⟩ := UpperHalfSpace.exists_similarity_apply_eq origin Y
  obtain ⟨g, hg'⟩ : ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, g origin = Y := ⟨_, hg⟩
  have hX : dist (g.symm X) origin = dist X Y := by
    rw [← g.dist_eq (g.symm X) origin, g.apply_symm_apply, hg']
  refine ⟨g (reflect (g.symm X)), ?_, ?_⟩
  · rw [← hg', g.dist_eq, dist_reflect_origin, hX, hg']
  · calc dist X (g (reflect (g.symm X)))
        = dist (g (g.symm X)) (g (reflect (g.symm X))) := by rw [g.apply_symm_apply]
      _ = dist (g.symm X) (reflect (g.symm X)) := g.dist_eq _ _
      _ = 2 * dist (g.symm X) origin := dist_reflect _
      _ = 2 * dist X Y := by rw [hX]

/-- Antipodes are unique in hyperbolic space. -/
theorem antipode_unique {Y X X₁ X₂ : UpperHalfSpace}
    (h₁ : dist X₁ Y = dist X Y ∧ dist X X₁ = 2 * dist X Y)
    (h₂ : dist X₂ Y = dist X Y ∧ dist X X₂ = 2 * dist X Y) : X₁ = X₂ := by
  obtain ⟨s, hs, b, hg⟩ := UpperHalfSpace.exists_similarity_apply_eq origin Y
  obtain ⟨g, hg'⟩ : ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, g origin = Y := ⟨_, hg⟩
  have hX : ∀ Z : UpperHalfSpace, dist (g.symm Z) origin = dist Z Y := by
    intro Z
    rw [← g.dist_eq (g.symm Z) origin, g.apply_symm_apply, hg']
  have key : ∀ X' : UpperHalfSpace, dist X' Y = dist X Y ∧ dist X X' = 2 * dist X Y →
      g.symm X' = reflect (g.symm X) := by
    intro X' h
    apply eq_reflect_of_dist
    · rw [hX, hX, h.1]
    · rw [hX, ← h.2, ← g.dist_eq (g.symm X) (g.symm X'), g.apply_symm_apply, g.apply_symm_apply]
  have := (key X₁ h₁).trans (key X₂ h₂).symm
  exact g.symm.injective this

/-- In a cone of cone angle less than `2π`, a point off the axis has no antipode with respect to
the point of the axis at its height. -/
theorem not_antipode_of_lt_two_pi {α : ℝ} (hα : 0 ≤ α) (hα' : α < 2 * π) {w : ℂ} (hw : w ≠ 0)
    (ζ₀ : ℝ) (x' : ℂ × ℝ) :
    ¬ (rawDist α x' ((0 : ℂ), ζ₀) = ‖w‖ ∧ rawDist α (w, ζ₀) x' = 2 * ‖w‖) := by
  rintro ⟨h1, h2⟩
  have hρ : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e1 : cosh (x'.2 - ζ₀) * cosh ‖x'.1‖ = cosh ‖w‖ := by
    rw [← coshDist_axis_right α, ← cosh_rawDist, h1]
  have e2 : cosh (ζ₀ - x'.2) * cosh ‖w‖ * cosh ‖x'.1‖ -
      sinh ‖w‖ * sinh ‖x'.1‖ * cos (angle α w x'.1) = cosh ‖w‖ ^ 2 + sinh ‖w‖ ^ 2 := by
    rw [← cosh_two_mul, ← h2, cosh_rawDist]
    rfl
  rw [← neg_sub x'.2 ζ₀, cosh_neg] at e2
  have hS : 0 < sinh ‖w‖ := sinh_pos_iff.2 hρ
  have hS' : 0 ≤ sinh ‖x'.1‖ := sinh_nonneg_iff.2 (norm_nonneg _)
  have e3 : sinh ‖w‖ = -(sinh ‖x'.1‖ * cos (angle α w x'.1)) := by
    have : sinh ‖w‖ * sinh ‖w‖ = sinh ‖w‖ * -(sinh ‖x'.1‖ * cos (angle α w x'.1)) := by
      have h3 : cosh (x'.2 - ζ₀) * cosh ‖w‖ * cosh ‖x'.1‖ = cosh ‖w‖ ^ 2 := by
        rw [sq, ← e1]
        ring
      nlinarith
    exact mul_left_cancel₀ hS.ne' this
  have e4 : sinh ‖x'.1‖ ≤ sinh ‖w‖ := by
    apply sinh_le_sinh.2
    have h3 : cosh ‖x'.1‖ ≤ cosh ‖w‖ := by
      rw [← e1]
      have := one_le_cosh (x'.2 - ζ₀)
      nlinarith [cosh_pos ‖x'.1‖]
    have := cosh_le_cosh.1 h3
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at this
  have e5 : angle α w x'.1 < π := by
    unfold angle
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    have hk : α / (2 * π) < 1 := (div_lt_one (by positivity)).2 hα'
    have hk0 : 0 ≤ α / (2 * π) := div_nonneg hα (by positivity)
    have := Complex.abs_arg_le_pi (w * conj x'.1)
    nlinarith [abs_nonneg (Complex.arg (w * conj x'.1)), pi_pos]
  have e6 : -1 < cos (angle α w x'.1) := by
    have := cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg hα w x'.1) le_rfl e5
    rwa [cos_pi] at this
  have hS'pos : 0 < sinh ‖x'.1‖ := by
    rcases hS'.eq_or_lt with h | h
    · rw [← h, zero_mul, neg_zero] at e3
      linarith
    · exact h
  nlinarith [mul_pos hS'pos (by linarith : (0 : ℝ) < 1 + cos (angle α w x'.1))]

/-- In a cone of cone angle greater than `2π`, a point off the axis has two antipodes with respect
to the point of the axis at its height. -/
theorem exists_two_antipodes {α : ℝ} (hα : 2 * π < α) {ρ : ℝ} (hρ : 0 < ρ) (ζ₀ : ℝ) :
    ∃ x₁ x₂ : ℂ × ℝ, x₁ ≠ x₂ ∧
      rawDist α x₁ ((0 : ℂ), ζ₀) = ρ ∧ rawDist α ((ρ : ℂ), ζ₀) x₁ = 2 * ρ ∧
      rawDist α x₂ ((0 : ℂ), ζ₀) = ρ ∧ rawDist α ((ρ : ℂ), ζ₀) x₂ = 2 * ρ := by
  have hπ := pi_pos
  have hk : 1 < α / (2 * π) := (one_lt_div (by positivity)).2 hα
  have main : ∀ w' : ℂ, ‖w'‖ = ρ → π ≤ α / (2 * π) * |Complex.arg ((ρ : ℂ) * conj w')| →
      rawDist α (w', ζ₀) ((0 : ℂ), ζ₀) = ρ ∧ rawDist α ((ρ : ℂ), ζ₀) (w', ζ₀) = 2 * ρ := by
    intro w' hw' hang
    refine ⟨by rw [rawDist_axis_foot, hw'], ?_⟩
    unfold rawDist coshDist cylCosh angle
    simp only [sub_self, cosh_zero, one_mul]
    rw [min_eq_right hang, cos_pi, hw', Complex.norm_real, norm_eq_abs, abs_of_pos hρ]
    have : cosh ρ * cosh ρ - sinh ρ * sinh ρ * -1 = cosh (2 * ρ) := by
      rw [cosh_two_mul]
      ring
    rw [this, arcosh_cosh (by positivity)]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 2 * π ^ 2 / α := ⟨_, rfl⟩
  have hα0 : 0 < α := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθπ : θ < π := by
    rw [hθ, div_lt_iff₀ hα0]
    nlinarith
  refine ⟨((-ρ : ℝ), ζ₀), ((ρ : ℂ) * Complex.exp (θ * Complex.I), ζ₀), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p : ℂ × ℝ => p.1.im) h
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, add_zero] at h1
    have h2 := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have := mul_pos hρ h2
    linarith
  · have m1 := main ((-ρ : ℝ) : ℂ) (by rw [Complex.norm_real, norm_eq_abs, abs_neg, abs_of_pos hρ])
      (by
        have h1 : (ρ : ℂ) * conj ((-ρ : ℝ) : ℂ) = ((-(ρ * ρ) : ℝ) : ℂ) := by
          rw [Complex.conj_ofReal]
          push_cast
          ring
        rw [h1, Complex.arg_ofReal_of_neg (by nlinarith), abs_of_pos hπ]
        nlinarith)
    have m2 := main ((ρ : ℂ) * Complex.exp (θ * Complex.I))
      (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, norm_eq_abs,
        abs_of_pos hρ, mul_one])
      (by
        have h1 : (ρ : ℂ) * conj ((ρ : ℂ) * Complex.exp (θ * Complex.I)) =
            ((ρ * ρ : ℝ) : ℂ) * (Complex.cos ((-θ : ℝ) : ℂ) + Complex.sin ((-θ : ℝ) : ℂ) *
              Complex.I) := by
          rw [← Complex.exp_mul_I, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring_nf
        rw [h1, Complex.arg_mul_cos_add_sin_mul_I (mul_pos hρ hρ) ⟨by linarith, by linarith⟩,
          abs_neg, abs_of_pos hθ0, hθ]
        have : α / (2 * π) * (2 * π ^ 2 / α) = π := by
          field_simp
        rw [this])
    exact ⟨m1.1, m1.2, m2.1, m2.2⟩

/-- A metric space in which antipodes exist and are unique near a point, and in which that point is
the centre of a ball isometric to a ball about an axis point of the model cone of cone angle `α`,
has `α = 2π`. -/
theorem eq_two_pi_of_cone_chart {Y : Type*} [MetricSpace Y] {α : ℝ} (hα : 0 < α) {y : Y} {ε : ℝ}
    (hε : 0 < ε) {ψ : Y → ℂ × ℝ} (hy : (ψ y).1 = 0)
    (hd : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b)
    (him : ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε})
    (hex : ∀ a ∈ Metric.ball y ε, ∃ a', dist a' y = dist a y ∧ dist a a' = 2 * dist a y)
    (huniq : ∀ a ∈ Metric.ball y ε, ∀ a₁ a₂, dist a₁ y = dist a y ∧ dist a a₁ = 2 * dist a y →
      dist a₂ y = dist a y ∧ dist a a₂ = 2 * dist a y → a₁ = a₂) :
    α = 2 * π := by
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀, ψ y = ((0 : ℂ), ζ₀) := ⟨(ψ y).2, Prod.ext hy rfl⟩
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  have hρ : 0 < ε / 2 := by positivity
  have hρn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
    rw [Complex.norm_real, norm_eq_abs, abs_of_pos hρ]
  have pre : ∀ c : ℂ × ℝ, rawDist α c ((0 : ℂ), ζ₀) = ε / 2 →
      ∃ a ∈ Metric.ball y ε, ψ a = c ∧ dist a y = ε / 2 := by
    intro c hc
    have h1 : c ∈ ψ '' Metric.ball y ε := by
      rw [him, hζ₀]
      change rawDist α ((0 : ℂ), ζ₀) c < ε
      rw [rawDist_comm, hc]
      linarith
    obtain ⟨a, ha, rfl⟩ := h1
    refine ⟨a, ha, rfl, ?_⟩
    rw [← hd a ha y hyb, hζ₀, hc]
  obtain ⟨a, ha, hac, hay⟩ := pre (((ε / 2 : ℝ) : ℂ), ζ₀) (by rw [rawDist_axis_foot, hρn])
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨a', ha'1, ha'2⟩ := hex a ha
    have ha' : a' ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, ha'1, hay]
      linarith
    refine not_antipode_of_lt_two_pi hα.le hlt (w := ((ε / 2 : ℝ) : ℂ))
      (Complex.ofReal_ne_zero.2 hρ.ne') ζ₀ (ψ a') ⟨?_, ?_⟩
    · rw [← hζ₀, hd a' ha' y hyb, ha'1, hay, hρn]
    · rw [← hac, hd a ha a' ha', ha'2, hay, hρn]
  · obtain ⟨x₁, x₂, hx, h1, h2, h3, h4⟩ := exists_two_antipodes hgt hρ ζ₀
    obtain ⟨a₁, ha₁, rfl, ha₁y⟩ := pre x₁ h1
    obtain ⟨a₂, ha₂, rfl, ha₂y⟩ := pre x₂ h3
    apply hx
    rw [huniq a ha a₁ a₂ ⟨by rw [ha₁y, hay], by rw [← hd a ha a₁ ha₁, hac, h2, hay]⟩
      ⟨by rw [ha₂y, hay], by rw [← hd a ha a₂ ha₂, hac, h4, hay]⟩]

/-- Antipodes exist near the centre of a ball isometric to a ball of hyperbolic space. -/
theorem exists_antipode_of_smooth_chart {Y : Type*} [MetricSpace Y] {y : Y} {ε : ℝ}
    {f : Y → UpperHalfSpace}
    (hf : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b)
    (him : f '' Metric.ball y ε = Metric.ball (f y) ε) {a : Y} (ha : a ∈ Metric.ball y ε) :
    ∃ a', dist a' y = dist a y ∧ dist a a' = 2 * dist a y := by
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self (Metric.pos_of_mem_ball ha)
  obtain ⟨X', h1, h2⟩ := exists_antipode (f y) (f a)
  have hX' : X' ∈ f '' Metric.ball y ε := by
    rw [him, Metric.mem_ball, h1, hf a ha y hyb]
    exact ha
  obtain ⟨a', ha', rfl⟩ := hX'
  exact ⟨a', by rw [← hf a' ha' y hyb, h1, hf a ha y hyb],
    by rw [← hf a ha a' ha', h2, hf a ha y hyb]⟩

/-- Antipodes are unique near the centre of a ball isometric to a ball of hyperbolic space. -/
theorem antipode_unique_of_smooth_chart {Y : Type*} [MetricSpace Y] {y : Y} {ε : ℝ}
    {f : Y → UpperHalfSpace}
    (hf : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b)
    {a a₁ a₂ : Y} (ha : a ∈ Metric.ball y ε)
    (h₁ : dist a₁ y = dist a y ∧ dist a a₁ = 2 * dist a y)
    (h₂ : dist a₂ y = dist a y ∧ dist a a₂ = 2 * dist a y) : a₁ = a₂ := by
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self (Metric.pos_of_mem_ball ha)
  have ha₁ : a₁ ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, h₁.1]
    exact ha
  have ha₂ : a₂ ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, h₂.1]
    exact ha
  have h := antipode_unique (Y := f y) (X := f a) (X₁ := f a₁) (X₂ := f a₂)
    ⟨by rw [hf a₁ ha₁ y hyb, hf a ha y hyb, h₁.1], by rw [hf a ha a₁ ha₁, hf a ha y hyb, h₁.2]⟩
    ⟨by rw [hf a₂ ha₂ y hyb, hf a ha y hyb, h₂.1], by rw [hf a ha a₂ ha₂, hf a ha y hyb, h₂.2]⟩
  have h0 : dist a₁ a₂ = 0 := by rw [← hf a₁ ha₁ a₂ ha₂, h, dist_self]
  exact dist_eq_zero.1 h0

/-- Hyperbolic space with its vertical axis is locally a model cone of cone angle `α` only for
`α = 2π`. -/
theorem eq_two_pi_of_cone_chart_upperHalfSpace {α : ℝ} (hα : 0 < α) {y : UpperHalfSpace} {ε : ℝ}
    (hε : 0 < ε) {ψ : UpperHalfSpace → ℂ × ℝ} (hy : (ψ y).1 = 0)
    (hd : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b)
    (him : ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε}) : α = 2 * π :=
  eq_two_pi_of_cone_chart hα hε hy hd him (fun a _ => exists_antipode y a)
    (fun _ _ _ _ h₁ h₂ => antipode_unique h₁ h₂)

end ConeModel

namespace ConeSpace

open ConeModel

variable {α : ℝ}

/-- Every point of the model cone is the centre of a ball that is, tautologically, a ball of the
model cone. -/
theorem exists_cone_chart [Fact (0 < α)] (y : ConeSpace α) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ψ : ConeSpace α → ℂ × ℝ,
      (∀ a ∈ Metric.ball y ε, (ψ a).1 = 0 ↔ a ∈ axis α) ∧
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b) ∧
      ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε} := by
  refine ⟨1, one_pos, coords, fun a _ => Iff.rfl, fun a _ b _ => rfl, ?_⟩
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Metric.mem_ball, dist_comm] at ha
    exact ha
  · intro hc
    refine ⟨ofCoords α c, ?_, rfl⟩
    rw [Metric.mem_ball, dist_comm]
    exact hc

/-- If a point of the axis of the model cone is the centre of a ball isometric to a ball of
hyperbolic space, then the cone angle is `2π`. -/
theorem eq_two_pi_of_smooth_chart [hα : Fact (0 < α)] {y : ConeSpace α} (hy : y ∈ axis α) {ε : ℝ}
    (hε : 0 < ε) {f : ConeSpace α → UpperHalfSpace}
    (hf : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b)
    (him : f '' Metric.ball y ε = Metric.ball (f y) ε) : α = 2 * π := by
  refine eq_two_pi_of_cone_chart (ψ := coords) hα.out hε hy (fun a _ b _ => rfl) ?_
    (fun a ha => exists_antipode_of_smooth_chart hf him ha)
    (fun a ha a₁ a₂ h₁ h₂ => antipode_unique_of_smooth_chart hf ha h₁ h₂)
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Metric.mem_ball, dist_comm] at ha
    exact ha
  · intro hc
    refine ⟨ofCoords α c, ?_, rfl⟩
    rw [Metric.mem_ball, dist_comm]
    exact hc

/-- Every point of the model cone of cone angle `2π` is the centre of a ball isometric to a ball
of hyperbolic space. -/
theorem exists_smooth_chart_two_pi [Fact (0 < 2 * π)] (y : ConeSpace (2 * π)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ f : ConeSpace (2 * π) → UpperHalfSpace,
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b) ∧
      f '' Metric.ball y ε = Metric.ball (f y) ε := by
  obtain ⟨ε, hε, ψ, -, h2, h3⟩ := exists_cone_chart y
  exact ⟨ε, hε, exists_smooth_chart_of_cone_chart h2 h3⟩

/-- A metric space with coordinates in `ℂ × ℝ`, onto, in which the distance is the distance of the
model cone of cone angle `α`, is isometric to the model cone by these coordinates. -/
theorem exists_isometryEquiv [hα : Fact (0 < α)] {Z : Type*} [MetricSpace Z] (c : Z → ℂ × ℝ)
    (hc : Function.Surjective c) (hd : ∀ z z' : Z, dist z z' = rawDist α (c z) (c z')) :
    ∃ e : ConeSpace α ≃ᵢ Z, ∀ p : ConeSpace α, c (e p) = p.coords := by
  have hinj : Function.Injective c := fun z z' h => by
    have h0 := hd z z'
    rw [h, rawDist_self] at h0
    exact dist_eq_zero.1 h0
  let E : Z ≃ ConeSpace α := Equiv.ofBijective (fun z => ofCoords α (c z)) ⟨hinj, hc⟩
  have hE : Isometry E := Isometry.of_dist_eq fun z z' => (hd z z').symm
  refine ⟨(IsometryEquiv.mk E hE).symm, fun p => ?_⟩
  exact congrArg coords (E.apply_symm_apply p)

end ConeSpace

namespace ConeModel

theorem mul_conj_polar (ρ θ : ℝ) :
    (ρ : ℂ) * conj ((ρ : ℂ) * Complex.exp (θ * Complex.I)) =
      ((ρ * ρ : ℝ) : ℂ) *
        (Complex.cos ((-θ : ℝ) : ℂ) + Complex.sin ((-θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_mul_I, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem arcosh_one_add_two_mul_sq {x : ℝ} (hx : 0 ≤ x) : arcosh (1 + 2 * x ^ 2) = 2 * arsinh x := by
  have h : cosh (2 * arsinh x) = 1 + 2 * x ^ 2 := by
    rw [cosh_two_mul, cosh_sq, sinh_arsinh]
    ring
  rw [← h, arcosh_cosh (mul_nonneg zero_le_two (arsinh_nonneg_iff.2 hx))]

/-- The distance of two points of the circle of radius `r` about the axis whose directions differ
by the `n`-th part of a full turn. -/
theorem rawDist_circle {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 3 ≤ n)
    (hαn : α ≤ n * π) :
    rawDist α ((r : ℂ), 0) ((r : ℂ) * Complex.exp ((2 * π / n : ℝ) * Complex.I), 0) =
      2 * arsinh (sinh r * sin (α / 2 * (n : ℝ)⁻¹)) := by
  have hπ := pi_pos
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rcases hr.eq_or_lt with rfl | hr0
  · simp [rawDist_self]
  have hδ0 : 0 < 2 * π / n := by positivity
  have hδπ : 2 * π / n < π := by
    rw [div_lt_iff₀ hn0]
    nlinarith
  have h1 : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, norm_eq_abs, abs_of_pos hr0]
  have h2 : ‖(r : ℂ) * Complex.exp ((2 * π / n : ℝ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, h1, mul_one]
  have h3 : Complex.arg ((r : ℂ) * conj ((r : ℂ) * Complex.exp ((2 * π / n : ℝ) * Complex.I))) =
      -(2 * π / n) := by
    rw [mul_conj_polar]
    exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos hr0 hr0) ⟨by linarith, by linarith⟩
  have h4 : angle α (r : ℂ) ((r : ℂ) * Complex.exp ((2 * π / n : ℝ) * Complex.I)) =
      2 * (α / 2 * (n : ℝ)⁻¹) := by
    unfold angle
    rw [h3, abs_neg, abs_of_pos hδ0]
    have e : α / (2 * π) * (2 * π / n) = 2 * (α / 2 * (n : ℝ)⁻¹) := by
      field_simp
    rw [e, min_eq_left]
    have : α / 2 * (n : ℝ)⁻¹ ≤ π / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hn0]
      nlinarith
    linarith
  have hy0 : 0 ≤ α / 2 * (n : ℝ)⁻¹ := by positivity
  have hyπ : α / 2 * (n : ℝ)⁻¹ ≤ π := by
    rw [← div_eq_mul_inv, div_le_iff₀ hn0]
    nlinarith
  have hx : 0 ≤ sinh r * sin (α / 2 * (n : ℝ)⁻¹) :=
    mul_nonneg (sinh_nonneg_iff.2 hr) (sin_nonneg_of_nonneg_of_le_pi hy0 hyπ)
  rw [← arcosh_one_add_two_mul_sq hx]
  unfold rawDist coshDist cylCosh
  simp only [sub_self, cosh_zero, one_mul]
  rw [h4, h1, h2, cos_two_mul]
  congr 1
  nlinarith [cosh_sq r, sin_sq_add_cos_sq (α / 2 * (n : ℝ)⁻¹)]

/-- The circle of radius `r` about the axis of the model cone of cone angle `α` has length
`α sinh r`: the perimeters of the inscribed regular polygons tend to this number. -/
theorem tendsto_mul_rawDist_circle {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr : 0 ≤ r) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * rawDist α ((r : ℂ), 0)
      ((r : ℂ) * Complex.exp ((2 * π / n : ℝ) * Complex.I), 0)) Filter.atTop
      (nhds (α * sinh r)) := by
  have hg : HasDerivAt (fun t : ℝ => 2 * arsinh (sinh r * sin (α / 2 * t))) (α * sinh r) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => α / 2 * t) (α / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (α / 2)
    have h2 : HasDerivAt (fun t : ℝ => sin (α / 2 * t)) (cos (α / 2 * 0) * (α / 2)) 0 :=
      (hasDerivAt_sin (α / 2 * 0)).comp 0 h1
    have h3 : HasDerivAt (fun t : ℝ => sinh r * sin (α / 2 * t))
        (sinh r * (cos (α / 2 * 0) * (α / 2))) 0 := h2.const_mul (sinh r)
    have h4 := (hasDerivAt_arsinh (sinh r * sin (α / 2 * 0))).comp 0 h3
    have h5 : HasDerivAt (fun t : ℝ => 2 * arsinh (sinh r * sin (α / 2 * t)))
        (2 * ((√(1 + (sinh r * sin (α / 2 * 0)) ^ 2))⁻¹ *
          (sinh r * (cos (α / 2 * 0) * (α / 2))))) 0 := h4.const_mul 2
    refine h5.congr_deriv ?_
    simp only [mul_zero, sin_zero, cos_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sqrt_one, inv_one]
    ring
  have h1 := hg.tendsto_slope_zero_right
  have h2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine (h1.comp h2).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max 3 ⌈α / π⌉₊)] with n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnα : α ≤ n * π := by
    have h3 : (⌈α / π⌉₊ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have h4 := Nat.le_ceil (α / π)
    have h5 : α / π ≤ n := le_trans h4 h3
    rwa [div_le_iff₀ pi_pos] at h5
  rw [rawDist_circle hα hr hn3 hnα]
  simp

end ConeModel

namespace ConeModel

/-- The point `y` of the metric space `Y` is the centre of a ball that is isometric to a ball of
hyperbolic space. -/
def HasSmoothChart (Y : Type*) [MetricSpace Y] (y : Y) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ f : Y → UpperHalfSpace,
    (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b) ∧
    f '' Metric.ball y ε = Metric.ball (f y) ε

/-- The point `y` of the metric space `Y` is the centre of a ball that is isometric to a ball about
an axis point of the model cone of cone angle `α`, the points of `Sing` being those that go to the
axis. -/
def HasConeChart (Y : Type*) [MetricSpace Y] (Sing : Set Y) (α : ℝ) (y : Y) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ ψ : Y → ℂ × ℝ,
    (∀ a ∈ Metric.ball y ε, (ψ a).1 = 0 ↔ a ∈ Sing) ∧
    (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b) ∧
    ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε}

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} {α : ℝ}

/-- About the centre of a ball isometric to a ball of hyperbolic space the small spheres are
non-empty. -/
theorem HasSmoothChart.exists_dist_eq {y : Y} (h : HasSmoothChart Y y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ < ε → ∃ a, dist a y = δ := by
  obtain ⟨ε, hε, f, h1, h2⟩ := h
  refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
  obtain ⟨Q, hQ⟩ := ConeModel.exists_dist_eq (f y) hδ
  have hc : Q ∈ f '' Metric.ball y ε := by
    rw [h2, Metric.mem_ball, hQ]
    exact hδε
  obtain ⟨a, ha, rfl⟩ := hc
  exact ⟨a, by rw [← h1 a ha y (Metric.mem_ball_self hε), hQ]⟩

/-- About a point of `Sing` that is the centre of a ball isometric to a ball of a model cone the
small spheres are non-empty, and they contain points outside `Sing`. -/
theorem HasConeChart.exists_dist_eq {y : Y} (hy : y ∈ Sing) (h : HasConeChart Y Sing α y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∃ a, a ∉ Sing ∧ dist a y = δ := by
  obtain ⟨ε, hε, ψ, h1, h2, h3⟩ := h
  refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
  have hy0 : ψ y = ((0 : ℂ), (ψ y).2) :=
    Prod.ext ((h1 y (Metric.mem_ball_self hε)).2 hy) rfl
  have hc : ((δ : ℂ), (ψ y).2) ∈ ψ '' Metric.ball y ε := by
    rw [h3]
    change rawDist α (ψ y) ((δ : ℂ), (ψ y).2) < ε
    rw [hy0, rawDist_comm, rawDist_axis_foot, Complex.norm_real, norm_eq_abs, abs_of_pos hδ]
    exact hδε
  obtain ⟨a, ha, hac⟩ := hc
  refine ⟨a, fun haS => ?_, ?_⟩
  · have h0 := (h1 a ha).2 haS
    rw [hac] at h0
    exact hδ.ne' (Complex.ofReal_eq_zero.1 h0)
  · rw [← h2 a ha y (Metric.mem_ball_self hε), hac, hy0, rawDist_axis_foot, Complex.norm_real,
      norm_eq_abs, abs_of_pos hδ]

/-- In a space whose points all have charts of one of the two kinds, the small spheres about every
point are non-empty. -/
theorem exists_dist_eq_of_charts {α : Y → ℝ} (hs : ∀ y, y ∉ Sing → HasSmoothChart Y y)
    (hc : ∀ y, y ∈ Sing → HasConeChart Y Sing (α y) y) (y : Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∃ a, dist a y = δ := by
  by_cases hy : y ∈ Sing
  · obtain ⟨ε, hε, h⟩ := (hc y hy).exists_dist_eq hy
    exact ⟨ε, hε, fun δ hδ hδε => (h δ hδ hδε).imp fun a ha => ha.2⟩
  · obtain ⟨ε, hε, h⟩ := (hs y hy).exists_dist_eq
    exact ⟨ε, hε, fun δ hδ hδε => h δ hδ.le hδε⟩

/-- A space with a single point has no charts. -/
theorem not_charts_of_subsingleton [Subsingleton Y] [Nonempty Y] {α : Y → ℝ} :
    ¬ ((∀ y, y ∉ Sing → HasSmoothChart Y y) ∧ ∀ y, y ∈ Sing → HasConeChart Y Sing (α y) y) := by
  rintro ⟨hs, hc⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨ε, hε, h⟩ := exists_dist_eq_of_charts hs hc y
  obtain ⟨a, ha⟩ := h (ε / 2) (by positivity) (by linarith)
  rw [Subsingleton.elim a y, dist_self] at ha
  linarith

/-- Charts of the first kind are carried along isometries. -/
theorem HasSmoothChart.of_isometryEquiv {Z : Type*} [MetricSpace Z] (e : Y ≃ᵢ Z) {z : Z}
    (h : HasSmoothChart Y (e.symm z)) : HasSmoothChart Z z := by
  obtain ⟨ε, hε, f, h1, h2⟩ := h
  have hball : ∀ a : Z, a ∈ Metric.ball z ε → e.symm a ∈ Metric.ball (e.symm z) ε := by
    intro a ha
    rw [Metric.mem_ball, e.symm.dist_eq]
    exact ha
  refine ⟨ε, hε, fun a => f (e.symm a), fun a ha b hb => ?_, ?_⟩
  · rw [h1 _ (hball a ha) _ (hball b hb), e.symm.dist_eq]
  · rw [← h2, ← e.symm.image_ball z ε, Set.image_image]

/-- Charts of the second kind are carried along isometries. -/
theorem HasConeChart.of_isometryEquiv {Z : Type*} [MetricSpace Z] (e : Y ≃ᵢ Z) {z : Z}
    (h : HasConeChart Y Sing α (e.symm z)) : HasConeChart Z (e '' Sing) α z := by
  obtain ⟨ε, hε, ψ, h1, h2, h3⟩ := h
  have hball : ∀ a : Z, a ∈ Metric.ball z ε → e.symm a ∈ Metric.ball (e.symm z) ε := by
    intro a ha
    rw [Metric.mem_ball, e.symm.dist_eq]
    exact ha
  refine ⟨ε, hε, fun a => ψ (e.symm a), fun a ha => ?_, fun a ha b hb => ?_, ?_⟩
  · rw [h1 _ (hball a ha)]
    constructor
    · intro ha'
      exact ⟨e.symm a, ha', e.apply_symm_apply a⟩
    · rintro ⟨y, hy', rfl⟩
      rwa [e.symm_apply_apply]
  · rw [h2 _ (hball a ha) _ (hball b hb), e.symm.dist_eq]
  · rw [← h3, ← e.symm.image_ball z ε, Set.image_image]

/-- A space all of whose points have charts keeps this property under isometries. -/
theorem charts_of_isometryEquiv {Z : Type*} [MetricSpace Z] (e : Y ≃ᵢ Z) {α : Y → ℝ}
    (h : (∀ y, y ∉ Sing → HasSmoothChart Y y) ∧ ∀ y, y ∈ Sing → HasConeChart Y Sing (α y) y) :
    (∀ z, z ∉ e '' Sing → HasSmoothChart Z z) ∧
      ∀ z, z ∈ e '' Sing → HasConeChart Z (e '' Sing) (α (e.symm z)) z := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · refine (h.1 (e.symm z) fun hy => hz ⟨e.symm z, hy, e.apply_symm_apply z⟩).of_isometryEquiv e
  · refine (h.2 (e.symm z) ?_).of_isometryEquiv e
    obtain ⟨y, hy, rfl⟩ := hz
    rwa [e.symm_apply_apply]

/-- For the cone angle `2π` a chart of the second kind gives one of the first kind. -/
theorem HasConeChart.hasSmoothChart {y : Y} (h : HasConeChart Y Sing (2 * π) y) :
    HasSmoothChart Y y := by
  obtain ⟨ε, hε, ψ, -, h2, h3⟩ := h
  exact ⟨ε, hε, exists_smooth_chart_of_cone_chart h2 h3⟩

/-- The whole space is not the singular locus: no point has a chart of the second kind all of
whose points go to the axis. -/
theorem not_hasConeChart_univ (y : Y) : ¬ HasConeChart Y Set.univ α y := by
  intro h
  obtain ⟨ε, hε, h'⟩ := h.exists_dist_eq (Set.mem_univ y)
  obtain ⟨a, ha, -⟩ := h' (ε / 2) (by positivity) (by linarith)
  exact ha (Set.mem_univ a)

/-- A ball isometric to a ball of a model cone contains smaller such balls: the chart maps every
smaller ball about the centre onto the ball of the same radius. -/
theorem image_ball_of_le {y : Y} {ε ε' : ℝ} {ψ : Y → ℂ × ℝ} (hε' : 0 < ε') (hle : ε' ≤ ε)
    (hd : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b)
    (him : ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε}) :
    ψ '' Metric.ball y ε' = {c | rawDist α (ψ y) c < ε'} := by
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self (lt_of_lt_of_le hε' hle)
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' : a ∈ Metric.ball y ε := Metric.ball_subset_ball hle ha
    show rawDist α (ψ y) (ψ a) < ε'
    rw [hd y hyb a ha', dist_comm]
    exact ha
  · intro hc
    have hc' : c ∈ ψ '' Metric.ball y ε := by
      rw [him]
      exact lt_of_lt_of_le hc hle
    obtain ⟨a, ha, rfl⟩ := hc'
    refine ⟨a, ?_, rfl⟩
    rw [Metric.mem_ball, dist_comm, ← hd y hyb a ha]
    exact hc

/-- A point of `Sing` that is the centre of a ball isometric to a ball about an axis point of the
model cone of cone angle `α` and also of a ball isometric to a ball of hyperbolic space: then the
cone angle is `2π`. -/
theorem eq_two_pi_of_charts (hα : 0 < α) {y : Y} (hy : y ∈ Sing) (hc : HasConeChart Y Sing α y)
    (hs : HasSmoothChart Y y) : α = 2 * π := by
  obtain ⟨ε₁, hε₁, ψ, h1, h2, h3⟩ := hc
  obtain ⟨ε₂, hε₂, f, hf, hfim⟩ := hs
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hsub₁ : Metric.ball y (min ε₁ ε₂) ⊆ Metric.ball y ε₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsub₂ : Metric.ball y (min ε₁ ε₂) ⊆ Metric.ball y ε₂ :=
    Metric.ball_subset_ball (min_le_right _ _)
  exact eq_two_pi_of_cone_chart hα hε ((h1 y (Metric.mem_ball_self hε₁)).2 hy)
    (fun a ha b hb => h2 a (hsub₁ ha) b (hsub₁ hb)) (image_ball_of_le hε (min_le_left _ _) h2 h3)
    (fun a ha => exists_antipode_of_smooth_chart hf hfim (hsub₂ ha))
    (fun a ha a₁ a₂ h₁ h₂ => antipode_unique_of_smooth_chart hf (hsub₂ ha) h₁ h₂)

/-- A map from hyperbolic space that preserves the distances between the points of a ball and
maps this ball onto the ball of the same radius about the image of its centre has a local inverse
there: the image of the centre is the centre of a ball isometric to a ball of hyperbolic space. -/
theorem HasSmoothChart.of_image_ball (φ : UpperHalfSpace → Y) (p : UpperHalfSpace) {r : ℝ}
    (hr : 0 < r)
    (hiso : ∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r, dist (φ q) (φ q') = dist q q')
    (himg : φ '' Metric.ball p r = Metric.ball (φ p) r) : HasSmoothChart Y (φ p) := by
  classical
  have hinv : ∀ a ∈ Metric.ball (φ p) r, ∃ q ∈ Metric.ball p r, φ q = a := fun a ha => by
    rw [← himg] at ha
    exact ha
  obtain ⟨f, hf⟩ : ∃ f : Y → UpperHalfSpace, ∀ a ∈ Metric.ball (φ p) r,
      f a ∈ Metric.ball p r ∧ φ (f a) = a :=
    ⟨fun a => if ha : a ∈ Metric.ball (φ p) r then (hinv a ha).choose else p, fun a ha => by
      simp only [dif_pos ha]
      exact (hinv a ha).choose_spec⟩
  have hmem : ∀ q ∈ Metric.ball p r, φ q ∈ Metric.ball (φ p) r := fun q hq => by
    rw [← himg]
    exact Set.mem_image_of_mem φ hq
  have hfφ : ∀ q ∈ Metric.ball p r, f (φ q) = q := fun q hq => by
    obtain ⟨h1, h2⟩ := hf (φ q) (hmem q hq)
    have h3 := hiso _ h1 _ hq
    rw [h2, dist_self] at h3
    exact dist_eq_zero.1 h3.symm
  refine ⟨r, hr, f, fun a ha b hb => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hf a ha
    obtain ⟨h3, h4⟩ := hf b hb
    rw [← hiso _ h1 _ h3, h2, h4]
  · rw [hfφ p (Metric.mem_ball_self hr)]
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hf a ha).1
    · intro hq
      exact ⟨φ q, hmem q hq, hfφ q hq⟩

/-- Every point of an open subset of hyperbolic space, with the induced distance, is the centre of
a ball isometric to a ball of hyperbolic space. -/
theorem hasSmoothChart_subtype_of_isOpen {U : Set UpperHalfSpace} (hU : IsOpen U) (x : U) :
    HasSmoothChart ↥U x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x.1 x.2
  refine ⟨ε, hε, Subtype.val, fun a _ b _ => rfl, ?_⟩
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hq
    exact ⟨⟨q, hsub hq⟩, hq, rfl⟩

/-- The points of a ball isometric to a ball of hyperbolic space are centres of such balls. -/
theorem HasSmoothChart.of_mem_ball {y : Y} {ε : ℝ} {f : Y → UpperHalfSpace}
    (h1 : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b)
    (h2 : f '' Metric.ball y ε = Metric.ball (f y) ε) {a : Y} (ha : a ∈ Metric.ball y ε) :
    HasSmoothChart Y a := by
  have hδ : 0 < ε - dist a y := sub_pos.2 ha
  have hsub : Metric.ball a (ε - dist a y) ⊆ Metric.ball y ε := fun b hb => by
    have := dist_triangle b a y
    rw [Metric.mem_ball] at hb ⊢
    linarith
  have hy : y ∈ Metric.ball y ε := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg ha)
  refine ⟨ε - dist a y, hδ, f, fun b hb c hc => h1 b (hsub hb) c (hsub hc), ?_⟩
  ext q
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Metric.mem_ball, h1 b (hsub hb) a ha]
    exact hb
  · intro hq
    have hq' : q ∈ Metric.ball (f y) ε := by
      have := dist_triangle q (f a) (f y)
      rw [h1 a ha y hy] at this
      rw [Metric.mem_ball] at hq ⊢
      linarith
    rw [← h2] at hq'
    obtain ⟨b, hb, rfl⟩ := hq'
    refine ⟨b, ?_, rfl⟩
    rw [Metric.mem_ball, ← h1 b hb a ha]
    exact hq

/-- When every point outside `Sing` is the centre of a ball isometric to a ball of hyperbolic
space and every point `y` of `Sing` the centre of a ball isometric to a ball about an axis point
of the model cone of a cone angle `α y` other than `2π`, the set `Sing` is closed. -/
theorem isClosed_of_charts {α : Y → ℝ} (hα : ∀ y, y ∈ Sing → 0 < α y)
    (hα' : ∀ y, y ∈ Sing → α y ≠ 2 * π) (hs : ∀ y, y ∉ Sing → HasSmoothChart Y y)
    (hc : ∀ y, y ∈ Sing → HasConeChart Y Sing (α y) y) : IsClosed Sing := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  obtain ⟨ε, hε, f, h1, h2⟩ := hs y hy
  refine ⟨ε, hε, fun a ha haS => ?_⟩
  exact hα' a haS
    (eq_two_pi_of_charts (hα a haS) haS (hc a haS) (HasSmoothChart.of_mem_ball h1 h2 ha))

/-- Near a point of `Sing` that is the centre of a ball isometric to a ball about an axis point of
the model cone, `Sing` is a geodesic: the image of an open interval under a map that preserves
distances. -/
theorem HasConeChart.exists_geodesic {y : Y} (hy : y ∈ Sing) (h : HasConeChart Y Sing α y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → Y, γ 0 = y ∧
      (∀ s ∈ Set.Ioo (-ε) ε, ∀ s' ∈ Set.Ioo (-ε) ε, dist (γ s) (γ s') = |s - s'|) ∧
      γ '' Set.Ioo (-ε) ε = Sing ∩ Metric.ball y ε := by
  classical
  obtain ⟨ε, hε, ψ, h1, h2, h3⟩ := h
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  have hy0 : ψ y = (0, (ψ y).2) := Prod.ext ((h1 y hyb).2 hy) rfl
  have hex : ∀ s ∈ Set.Ioo (-ε) ε, ∃ a ∈ Metric.ball y ε, ψ a = (0, (ψ y).2 + s) := fun s hs => by
    have hmem : ((0 : ℂ), (ψ y).2 + s) ∈ {c | rawDist α (ψ y) c < ε} := by
      show rawDist α (ψ y) (0, (ψ y).2 + s) < ε
      rw [hy0, rawDist_axis]
      simp only [sub_add_cancel_left, abs_neg]
      exact abs_lt.2 hs
    rw [← h3] at hmem
    exact hmem
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → Y, ∀ s ∈ Set.Ioo (-ε) ε,
      γ s ∈ Metric.ball y ε ∧ ψ (γ s) = (0, (ψ y).2 + s) :=
    ⟨fun s => if hs : s ∈ Set.Ioo (-ε) ε then (hex s hs).choose else y, fun s hs => by
      simp only [dif_pos hs]
      exact (hex s hs).choose_spec⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hinj : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, ψ a = ψ b → a = b :=
    fun a ha b hb hab => by
      have := h2 a ha b hb
      rw [hab, rawDist_self] at this
      exact dist_eq_zero.1 this.symm
  refine ⟨ε, hε, γ, ?_, fun s hs s' hs' => ?_, ?_⟩
  · refine hinj _ (hγ 0 h0).1 _ hyb ?_
    rw [(hγ 0 h0).2, add_zero, ← hy0]
  · rw [← h2 _ (hγ s hs).1 _ (hγ s' hs').1, (hγ s hs).2, (hγ s' hs').2, rawDist_axis]
    congr 1
    ring
  · ext a
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(h1 _ (hγ s hs).1).1 ?_, (hγ s hs).1⟩
      rw [(hγ s hs).2]
    · rintro ⟨haS, ha⟩
      have ha0 : ψ a = (0, (ψ a).2) := Prod.ext ((h1 a ha).2 haS) rfl
      have hlt : |(ψ a).2 - (ψ y).2| < ε := by
        have := h2 a ha y hyb
        rw [ha0, hy0, rawDist_axis] at this
        rw [this]
        exact ha
      have hs : (ψ a).2 - (ψ y).2 ∈ Set.Ioo (-ε) ε := abs_lt.1 hlt
      refine ⟨(ψ a).2 - (ψ y).2, hs, hinj _ (hγ _ hs).1 _ ha ?_⟩
      rw [(hγ _ hs).2, add_sub_cancel, ← ha0]

/-- The points of a ball isometric to a ball about an axis point of the model cone of cone angle
`α` are centres of such balls, with the same cone angle. -/
theorem HasConeChart.of_mem_ball (hα : 0 ≤ α) {y : Y} {ε : ℝ} {ψ : Y → ℂ × ℝ}
    (h1 : ∀ a ∈ Metric.ball y ε, (ψ a).1 = 0 ↔ a ∈ Sing)
    (h2 : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b)
    (h3 : ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε}) {a : Y}
    (ha : a ∈ Metric.ball y ε) : HasConeChart Y Sing α a := by
  have hδ : 0 < ε - dist a y := sub_pos.2 ha
  have hsub : Metric.ball a (ε - dist a y) ⊆ Metric.ball y ε := fun b hb => by
    have := dist_triangle b a y
    rw [Metric.mem_ball] at hb ⊢
    linarith
  have hy : y ∈ Metric.ball y ε := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg ha)
  refine ⟨ε - dist a y, hδ, ψ, fun b hb => h1 b (hsub hb),
    fun b hb c hc => h2 b (hsub hb) c (hsub hc), ?_⟩
  ext q
  constructor
  · rintro ⟨b, hb, rfl⟩
    show rawDist α (ψ a) (ψ b) < ε - dist a y
    rw [h2 a ha b (hsub hb), dist_comm]
    exact hb
  · intro hq
    have hq₁ : rawDist α (ψ a) q < ε - dist a y := hq
    have hq' : q ∈ ψ '' Metric.ball y ε := by
      rw [h3]
      show rawDist α (ψ y) q < ε
      have h4 := rawDist_triangle hα (ψ y) (ψ a) q
      rw [h2 y hy a ha, dist_comm] at h4
      linarith
    obtain ⟨b, hb, rfl⟩ := hq'
    refine ⟨b, ?_, rfl⟩
    rw [Metric.mem_ball, dist_comm, ← h2 a ha b hb]
    exact hq₁

/-- A ball isometric to a ball of hyperbolic space contains smaller such balls about its centre,
of radius at most any given positive number. -/
theorem HasSmoothChart.exists_le {y : Y} (h : HasSmoothChart Y y) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∃ f : Y → UpperHalfSpace,
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b) ∧
      f '' Metric.ball y ε = Metric.ball (f y) ε := by
  obtain ⟨ε, hε, f, h1, h2⟩ := h
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  have hsub : Metric.ball y (min ε r) ⊆ Metric.ball y ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨min ε r, lt_min hε hr, min_le_right _ _, f,
    fun a ha b hb => h1 a (hsub ha) b (hsub hb), ?_⟩
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Metric.mem_ball, h1 a (hsub ha) y hyb]
    exact ha
  · intro hq
    have hq' : q ∈ f '' Metric.ball y ε := by
      rw [h2]
      exact Metric.ball_subset_ball (min_le_left _ _) hq
    obtain ⟨a, ha, rfl⟩ := hq'
    refine ⟨a, ?_, rfl⟩
    rw [Metric.mem_ball, ← h1 a ha y hyb]
    exact hq

/-- A ball isometric to a ball about an axis point of a model cone contains smaller such balls
about its centre, of radius at most any given positive number. -/
theorem HasConeChart.exists_le {y : Y} (h : HasConeChart Y Sing α y) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∃ ψ : Y → ℂ × ℝ,
      (∀ a ∈ Metric.ball y ε, (ψ a).1 = 0 ↔ a ∈ Sing) ∧
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, rawDist α (ψ a) (ψ b) = dist a b) ∧
      ψ '' Metric.ball y ε = {c | rawDist α (ψ y) c < ε} := by
  obtain ⟨ε, hε, ψ, h1, h2, h3⟩ := h
  have hsub : Metric.ball y (min ε r) ⊆ Metric.ball y ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  exact ⟨min ε r, lt_min hε hr, min_le_right _ _, ψ, fun a ha => h1 a (hsub ha),
    fun a ha b hb => h2 a (hsub ha) b (hsub hb),
    image_ball_of_le (lt_min hε hr) (min_le_left _ _) h2 h3⟩

/-- Charts of the first kind are carried along a map that preserves distances and whose range
contains a ball about the image of the point. -/
theorem HasSmoothChart.of_isometry {W : Type*} [MetricSpace W] {ι : Y → W} (hι : Isometry ι)
    {y : Y} {r : ℝ} (hr : 0 < r) (hsub : Metric.ball (ι y) r ⊆ Set.range ι)
    (h : HasSmoothChart Y y) : HasSmoothChart W (ι y) := by
  classical
  have : Nonempty Y := ⟨y⟩
  obtain ⟨ε, hε, hεr, f, h1, h2⟩ := h.exists_le hr
  have hg : ∀ a, Function.invFun ι (ι a) = a := Function.leftInverse_invFun hι.injective
  have hball : ∀ w ∈ Metric.ball (ι y) ε, ∃ a ∈ Metric.ball y ε, ι a = w := fun w hw => by
    obtain ⟨a, rfl⟩ := hsub (Metric.ball_subset_ball hεr hw)
    refine ⟨a, ?_, rfl⟩
    rw [Metric.mem_ball, ← hι.dist_eq]
    exact hw
  refine ⟨ε, hε, fun w => f (Function.invFun ι w), fun w hw w' hw' => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hball w hw
    obtain ⟨b, hb, rfl⟩ := hball w' hw'
    show dist (f (Function.invFun ι (ι a))) (f (Function.invFun ι (ι b))) = dist (ι a) (ι b)
    rw [hg, hg, h1 a ha b hb, hι.dist_eq]
  · show (fun w => f (Function.invFun ι w)) '' Metric.ball (ι y) ε =
      Metric.ball (f (Function.invFun ι (ι y))) ε
    rw [hg, ← h2]
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hball w hw
      exact ⟨a, ha, (congrArg f (hg a)).symm⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨ι a, ?_, congrArg f (hg a)⟩
      rw [Metric.mem_ball, hι.dist_eq]
      exact ha

/-- Charts of the second kind are carried along a map that preserves distances and whose range
contains a ball about the image of the point, the singular set of the target meeting the range
in the image of the singular set. -/
theorem HasConeChart.of_isometry {W : Type*} [MetricSpace W] {ι : Y → W} (hι : Isometry ι)
    {S' : Set W} (hS : ∀ a, ι a ∈ S' ↔ a ∈ Sing) {y : Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (ι y) r ⊆ Set.range ι) (h : HasConeChart Y Sing α y) :
    HasConeChart W S' α (ι y) := by
  classical
  have : Nonempty Y := ⟨y⟩
  obtain ⟨ε, hε, hεr, ψ, h1, h2, h3⟩ := h.exists_le hr
  have hg : ∀ a, Function.invFun ι (ι a) = a := Function.leftInverse_invFun hι.injective
  have hball : ∀ w ∈ Metric.ball (ι y) ε, ∃ a ∈ Metric.ball y ε, ι a = w := fun w hw => by
    obtain ⟨a, rfl⟩ := hsub (Metric.ball_subset_ball hεr hw)
    refine ⟨a, ?_, rfl⟩
    rw [Metric.mem_ball, ← hι.dist_eq]
    exact hw
  refine ⟨ε, hε, fun w => ψ (Function.invFun ι w), fun w hw => ?_, fun w hw w' hw' => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hball w hw
    show (ψ (Function.invFun ι (ι a))).1 = 0 ↔ ι a ∈ S'
    rw [hg, h1 a ha, hS]
  · obtain ⟨a, ha, rfl⟩ := hball w hw
    obtain ⟨b, hb, rfl⟩ := hball w' hw'
    show rawDist α (ψ (Function.invFun ι (ι a))) (ψ (Function.invFun ι (ι b))) =
      dist (ι a) (ι b)
    rw [hg, hg, h2 a ha b hb, hι.dist_eq]
  · show (fun w => ψ (Function.invFun ι w)) '' Metric.ball (ι y) ε =
      {c | rawDist α (ψ (Function.invFun ι (ι y))) c < ε}
    rw [hg, ← h3]
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hball w hw
      exact ⟨a, ha, (congrArg ψ (hg a)).symm⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨ι a, ?_, congrArg ψ (hg a)⟩
      rw [Metric.mem_ball, hι.dist_eq]
      exact ha

/-- A map that preserves the distances of a ball and maps it onto the ball of the same radius
about the image of its centre does the same on the balls inside it. -/
theorem image_ball_of_mem_ball {Y' : Type*} [MetricSpace Y'] {φ : Y' → Y} {p : Y'} {r : ℝ}
    (hiso : ∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r, dist (φ q) (φ q') = dist q q')
    (himg : φ '' Metric.ball p r = Metric.ball (φ p) r) {q : Y'} (hq : q ∈ Metric.ball p r)
    {δ : ℝ} (hδ : δ ≤ r - dist q p) : φ '' Metric.ball q δ = Metric.ball (φ q) δ := by
  have hp : p ∈ Metric.ball p r := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hq)
  have hsub : Metric.ball q δ ⊆ Metric.ball p r := fun a ha => by
    have := dist_triangle a q p
    rw [Metric.mem_ball] at ha ⊢
    linarith
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Metric.mem_ball, hiso a (hsub ha) q hq]
    exact ha
  · intro hb
    have hb' : b ∈ φ '' Metric.ball p r := by
      rw [himg, Metric.mem_ball]
      have h1 := dist_triangle b (φ q) (φ p)
      rw [hiso q hq p hp] at h1
      rw [Metric.mem_ball] at hb
      linarith
    obtain ⟨a, ha, rfl⟩ := hb'
    refine ⟨a, ?_, rfl⟩
    rw [Metric.mem_ball, ← hiso a ha q hq]
    exact hb

/-- Charts of the second kind are carried along a map that preserves the distances of a ball and
maps it onto the ball of the same radius about the image of its centre, when the singular set of
the target corresponds, in these balls, to that of the source. -/
theorem HasConeChart.of_image_ball {Y' : Type*} [MetricSpace Y'] {S₀ : Set Y'} (φ : Y' → Y)
    (p : Y') {r : ℝ} (hr : 0 < r)
    (hiso : ∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r, dist (φ q) (φ q') = dist q q')
    (himg : φ '' Metric.ball p r = Metric.ball (φ p) r)
    (hS : ∀ q ∈ Metric.ball p r, φ q ∈ Sing ↔ q ∈ S₀) (h : HasConeChart Y' S₀ α p) :
    HasConeChart Y Sing α (φ p) := by
  classical
  obtain ⟨ε, hε, hεr, ψ, h1, h2, h3⟩ := h.exists_le hr
  have hpr : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  have hsub : Metric.ball p ε ⊆ Metric.ball p r := Metric.ball_subset_ball hεr
  have hinv : ∀ b ∈ Metric.ball (φ p) ε, ∃ a ∈ Metric.ball p ε, φ a = b := fun b hb => by
    have hb' : b ∈ φ '' Metric.ball p r := by
      rw [himg]
      exact Metric.ball_subset_ball hεr hb
    obtain ⟨a, ha, rfl⟩ := hb'
    refine ⟨a, ?_, rfl⟩
    rw [Metric.mem_ball, ← hiso a ha p hpr]
    exact hb
  obtain ⟨g, hg⟩ : ∃ g : Y → Y', ∀ b ∈ Metric.ball (φ p) ε,
      g b ∈ Metric.ball p ε ∧ φ (g b) = b :=
    ⟨fun b => if hb : b ∈ Metric.ball (φ p) ε then (hinv b hb).choose else p, fun b hb => by
      simp only [dif_pos hb]
      exact (hinv b hb).choose_spec⟩
  have hmem : ∀ a ∈ Metric.ball p ε, φ a ∈ Metric.ball (φ p) ε := fun a ha => by
    rw [Metric.mem_ball, hiso a (hsub ha) p hpr]
    exact ha
  have hgφ : ∀ a ∈ Metric.ball p ε, g (φ a) = a := fun a ha => by
    obtain ⟨k1, k2⟩ := hg (φ a) (hmem a ha)
    have k3 := hiso _ (hsub k1) _ (hsub ha)
    rw [k2, dist_self] at k3
    exact dist_eq_zero.1 k3.symm
  refine ⟨ε, hε, fun b => ψ (g b), fun b hb => ?_, fun b hb b' hb' => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := hg b hb
    show (ψ (g b)).1 = 0 ↔ b ∈ Sing
    rw [h1 _ k1, ← hS _ (hsub k1), k2]
  · obtain ⟨k1, k2⟩ := hg b hb
    obtain ⟨k3, k4⟩ := hg b' hb'
    show rawDist α (ψ (g b)) (ψ (g b')) = dist b b'
    rw [h2 _ k1 _ k3, ← hiso _ (hsub k1) _ (hsub k3), k2, k4]
  · show (fun b => ψ (g b)) '' Metric.ball (φ p) ε = {c | rawDist α (ψ (g (φ p))) c < ε}
    rw [hgφ p (Metric.mem_ball_self hε), ← h3]
    ext c
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨g b, (hg b hb).1, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨φ a, hmem a ha, congrArg ψ (hgφ a ha)⟩

/-- **Charts of cone angle `2π` along a set that is not closed.** In a metric space onto which
hyperbolic space maps by a map that is locally distance-preserving onto balls, every point is
the centre of a ball isometric to a ball of hyperbolic space, and the image of a short open
segment of the vertical axis is a set, not closed, along which there are charts of the second
kind for the cone angle `2π`. -/
theorem exists_charts_two_pi_not_isClosed (φ : UpperHalfSpace → Y) (hφ : Function.Surjective φ)
    (h : ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r, dist (φ q) (φ q') = dist q q') ∧
        φ '' Metric.ball p r = Metric.ball (φ p) r) :
    ∃ Sing : Set Y, Sing.Nonempty ∧ ¬ IsClosed Sing ∧ (∀ y, HasSmoothChart Y y) ∧
      ∀ y, y ∈ Sing → HasConeChart Y Sing (2 * π) y := by
  -- the vertical axis, parametrised by arc length
  have hγ : ∀ s s' : ℝ, dist (fermi (0, s)) (fermi (0, s')) = |s - s'| :=
    fun s s' => by rw [dist_fermi, rawDist_axis]
  have hγz : ∀ s : ℝ, (fermi (0, s)).z = 0 := fun s => by
    simp [fermi, fermiPolar_z]
  have haxis : ∀ a : UpperHalfSpace, a.z = 0 → ∃ s : ℝ, a = fermi (0, s) := fun a ha => by
    refine ⟨Real.log a.t, UpperHalfSpace.ext ?_ ?_⟩
    · rw [ha, hγz]
    · simp [fermi, fermiPolar_t, Real.exp_log a.t_pos]
  obtain ⟨r, hr, hiso, himg⟩ := h (fermi (0, 0))
  have hball : ∀ s : ℝ, |s| < r → fermi (0, s) ∈ Metric.ball (fermi (0, 0)) r :=
    fun s hs => by
      rw [Metric.mem_ball, hγ, sub_zero]
      exact hs
  have hinj : ∀ q ∈ Metric.ball (fermi (0, 0)) r,
      ∀ q' ∈ Metric.ball (fermi (0, 0)) r, φ q = φ q' → q = q' :=
    fun q hq q' hq' hqq' => by
      have h0 := hiso q hq q' hq'
      rw [hqq', dist_self] at h0
      exact dist_eq_zero.1 h0.symm
  refine ⟨(fun s : ℝ => φ (fermi (0, s))) '' Set.Ioo (-(r / 2)) (r / 2),
    ⟨_, 0, ⟨by linarith, by linarith⟩, rfl⟩, fun hcl => ?_, fun y => ?_, ?_⟩
  · -- the image of the end point of the segment is a limit point outside it
    have hmem : φ (fermi (0, r / 2)) ∈
        closure ((fun s : ℝ => φ (fermi (0, s))) '' Set.Ioo (-(r / 2)) (r / 2)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hmin : 0 < min ε r := lt_min hε hr
      have hle : min ε r ≤ r := min_le_right _ _
      refine ⟨_, ⟨r / 2 - min ε r / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [hiso _ (hball _ (by rw [abs_of_pos (by linarith)]; linarith)) _
        (hball _ (by rw [abs_lt]; constructor <;> linarith)), hγ]
      have hlt : min ε r / 2 < ε := by
        have := min_le_left ε r
        linarith
      rw [show r / 2 - (r / 2 - min ε r / 2) = min ε r / 2 by ring, abs_of_pos (by linarith)]
      exact hlt
    rw [hcl.closure_eq] at hmem
    obtain ⟨s, hs, hs'⟩ := hmem
    have hs1 : |s| < r := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have h1 := hinj _ (hball s hs1) _ (hball (r / 2) (by rw [abs_of_pos (by linarith)]; linarith))
      hs'
    have h2 := hγ s (r / 2)
    rw [h1, dist_self] at h2
    have h3 : s = r / 2 := by
      have := abs_eq_zero.1 h2.symm
      linarith
    exact absurd hs.2 (by rw [h3]; exact lt_irrefl _)
  · obtain ⟨p, rfl⟩ := hφ y
    obtain ⟨r', hr', hiso', himg'⟩ := h p
    exact HasSmoothChart.of_image_ball φ p hr' hiso' himg'
  · rintro y ⟨s, hs, rfl⟩
    have hs1 : |s| < r / 2 := abs_lt.2 hs
    have hδ : 0 < r / 2 - |s| := by linarith
    have hsr : fermi (0, s) ∈ Metric.ball (fermi (0, 0)) r :=
      hball s (by linarith)
    have hsub : Metric.ball (fermi (0, s)) (r / 2 - |s|) ⊆
        Metric.ball (fermi (0, 0)) r := fun a ha => by
      have h1 := dist_triangle a (fermi (0, s)) (fermi (0, 0))
      rw [hγ, sub_zero] at h1
      rw [Metric.mem_ball] at ha ⊢
      linarith
    refine HasConeChart.of_image_ball φ (fermi (0, s)) hδ
      (fun q hq q' hq' => hiso q (hsub hq) q' (hsub hq'))
      (image_ball_of_mem_ball hiso himg hsr (by rw [hγ, sub_zero]; linarith))
      (fun q hq => ?_) (exists_cone_chart_upperHalfSpace _)
    constructor
    · rintro ⟨s', hs', hs''⟩
      have hs1' : |s'| < r := by
        rw [abs_lt]
        constructor <;> linarith [hs'.1, hs'.2]
      have h1 := hinj _ (hball s' hs1') _ (hsub hq) hs''
      show q.z = 0
      rw [← h1]
      exact hγz s'
    · intro hq0
      obtain ⟨s', rfl⟩ := haxis q hq0
      rw [Metric.mem_ball, hγ] at hq
      have h1 := abs_sub_abs_le_abs_sub s' s
      exact ⟨s', abs_lt.1 (by linarith), rfl⟩

end ConeModel

end Hyperbolic
