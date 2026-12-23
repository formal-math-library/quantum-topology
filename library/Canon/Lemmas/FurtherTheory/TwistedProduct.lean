import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Manifold3.SeifertManifold
import Mathlib.Topology.UnitInterval

/-!
# The interval bundle over the Klein bottle as a Seifert manifold over the disc

The free involution `(z, w, t) ↦ (z⁻¹, -w, 1 - t)` of the torus times the interval has the
orientable interval bundle over the Klein bottle as quotient.  The circles `w ↦ (z, w, t)` fibre
the quotient over a disc with two fibres of multiplicity two: it is `M(0, 1; 1/2, -1/2)`.

## Main results

* `FurtherTheory.TwistedProduct.exists_gluing`
* `FurtherTheory.TwistedProduct.isSeifertManifold`
-/

open Set Metric Topology Function Manifold3
open Jordan (dir)
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.TwistedProduct

/-- The positive number `r` with `r - 1 / r = h`. -/
def radius (h : ℝ) : ℝ := (h + √(h ^ 2 + 4)) / 2

/-- The square of the square root of `h ^ 2 + 4`. -/
theorem sqrt_sq (h : ℝ) : √(h ^ 2 + 4) ^ 2 = h ^ 2 + 4 := Real.sq_sqrt (by positivity)

/-- The radius is positive. -/
theorem radius_pos (h : ℝ) : 0 < radius h := by
  have h1 := sqrt_sq h
  have h2 := Real.sqrt_nonneg (h ^ 2 + 4)
  have h3 : -h < √(h ^ 2 + 4) := by nlinarith
  rw [radius]
  linarith

/-- Changing the sign of `h` inverts the radius. -/
theorem radius_neg (h : ℝ) : radius (-h) = (radius h)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [radius, radius, neg_sq]
  linear_combination sqrt_sq h / 4

/-- The equation of the radius. -/
theorem radius_sub_inv (h : ℝ) : radius h - (radius h)⁻¹ = h := by
  rw [← radius_neg, radius, radius, neg_sq]
  ring

/-- The equation determines the radius. -/
theorem radius_of_pos {r : ℝ} (hr : 0 < r) : radius (r - r⁻¹) = r := by
  have h : (r - r⁻¹) ^ 2 + 4 = (r + r⁻¹) ^ 2 := by
    field_simp
    ring
  rw [radius, h, Real.sqrt_sq (by positivity)]
  ring

/-- The radius is continuous. -/
theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

/-- The length of the band in the direction `z`. -/
def width (z : Circle) : ℝ := 2 * √((6 + (z : ℂ).re) ^ 2 - 1)

/-- The real part of a unit complex number lies between `-1` and `1`. -/
theorem re_mem (z : Circle) : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
  have h := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h
  exact abs_le.1 h

/-- The length is positive. -/
theorem width_pos (z : Circle) : 0 < width z :=
  mul_pos two_pos (Real.sqrt_pos.2 (by nlinarith [re_mem z]))

/-- The square of the length. -/
theorem width_sq (z : Circle) : width z ^ 2 = 4 * ((6 + (z : ℂ).re) ^ 2 - 1) := by
  rw [width, mul_pow, Real.sq_sqrt (by nlinarith [re_mem z])]
  norm_num

/-- The length is the same in conjugate directions. -/
theorem width_inv (z : Circle) : width z⁻¹ = width z := by
  simp [width]

/-- The length is continuous. -/
theorem continuous_width : Continuous width := by
  unfold width
  fun_prop

/-- The involution of the torus times the interval. -/
def flip (x : (Circle × Circle) × unitInterval) : (Circle × Circle) × unitInterval :=
  ((x.1.1⁻¹, -x.1.2), unitInterval.symm x.2)

/-- The annulus as a band around `1` in the plane, in which the involution is `v ↦ 1 / v`. -/
def point (x : (Circle × Circle) × unitInterval) : ℂ :=
  radius ((2 * x.2 - 1) * width x.1.1) * x.1.1

/-- The parametrisation of the band is continuous. -/
theorem continuous_point : Continuous point := by
  have := continuous_radius
  have := continuous_width
  unfold point
  fun_prop

/-- The norm of a point of the band. -/
theorem norm_point (x : (Circle × Circle) × unitInterval) :
    ‖point x‖ = radius ((2 * x.2 - 1) * width x.1.1) := by
  rw [point, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (radius_pos _).le]

/-- The band misses the origin. -/
theorem point_ne_zero (x : (Circle × Circle) × unitInterval) : point x ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_point]; exact radius_pos _)

/-- The involution inverts the points of the band. -/
theorem point_flip (x : (Circle × Circle) × unitInterval) : point (flip x) = (point x)⁻¹ := by
  have h : (2 * (unitInterval.symm x.2 : ℝ) - 1) * width x.1.1⁻¹ =
      -((2 * x.2 - 1) * width x.1.1) := by
    rw [width_inv, unitInterval.coe_symm_eq]
    ring
  simp only [point, flip]
  rw [h, radius_neg, mul_inv, Circle.coe_inv, Complex.ofReal_inv]

/-- The parametrisation of the band is injective. -/
theorem eq_of_point_eq {x y : (Circle × Circle) × unitInterval} (h : point x = point y)
    (hw : x.1.2 = y.1.2) : x = y := by
  have hn := congrArg norm h
  rw [norm_point, norm_point] at hn
  have hz : x.1.1 = y.1.1 := by
    rw [point, point, hn] at h
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (radius_pos _).ne') h)
  have hh := radius_sub_inv ((2 * x.2 - 1) * width x.1.1)
  rw [hn, radius_sub_inv, hz] at hh
  have ht := mul_right_cancel₀ (width_pos _).ne' hh
  exact Prod.ext (Prod.ext hz hw) (Subtype.ext (by linarith))

/-- The distance of a complex number in polar coordinates from `1`. -/
theorem sq_norm_one_sub_mul (r : ℝ) (z : Circle) :
    ‖1 - (r : ℂ) * z‖ ^ 2 = 1 + r ^ 2 - 2 * r * (z : ℂ).re := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  linear_combination r ^ 2 * h

/-- The band `‖1 - v‖ ^ 2 ≤ 12 * ‖v‖` in polar coordinates. -/
theorem norm_le_iff {r : ℝ} (hr : 0 < r) (z : Circle) :
    ‖1 - (r : ℂ) * z‖ ^ 2 ≤ 12 * r ↔ |r - r⁻¹| ≤ width z := by
  have hz := re_mem z
  have h1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have h2 := inv_pos.2 hr
  rw [← abs_of_pos (width_pos z), ← sq_le_sq, width_sq, sq_norm_one_sub_mul]
  have h3 : (r - r⁻¹) ^ 2 ≤ 4 * ((6 + (z : ℂ).re) ^ 2 - 1) ↔
      (r + r⁻¹) ^ 2 ≤ (12 + 2 * (z : ℂ).re) ^ 2 := by
    constructor <;> intro h <;> nlinarith
  rw [h3, sq_le_sq, abs_of_pos (by positivity), abs_of_pos (by linarith)]
  constructor
  · intro h
    refine le_of_mul_le_mul_left ?_ hr
    nlinarith
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]

/-- The parametrisation has its values in the band. -/
theorem norm_one_sub_point (x : (Circle × Circle) × unitInterval) :
    ‖1 - point x‖ ^ 2 ≤ 12 * ‖point x‖ := by
  rw [norm_point, point, norm_le_iff (radius_pos _), radius_sub_inv, abs_mul,
    abs_of_pos (width_pos _)]
  refine mul_le_of_le_one_left (width_pos _).le (abs_le.2 ?_)
  constructor <;> linarith [x.2.2.1, x.2.2.2]

/-- The parametrisation is onto the band. -/
theorem exists_point {v : ℂ} (h : ‖1 - v‖ ^ 2 ≤ 12 * ‖v‖) (w : Circle) :
    ∃ x : (Circle × Circle) × unitInterval, point x = v ∧ x.1.2 = w := by
  have hv : v ≠ 0 := by
    rintro rfl
    norm_num at h
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hd := Jordan.norm_mul_dir hv
  have hr : |‖v‖ - ‖v‖⁻¹| ≤ width (dir v) := (norm_le_iff hn _).1 (by rwa [hd])
  have hw := width_pos (dir v)
  have ht := abs_le.1 hr
  refine ⟨((dir v, w), ⟨((‖v‖ - ‖v‖⁻¹) / width (dir v) + 1) / 2, ?_, ?_⟩), ?_, rfl⟩
  · have : -1 ≤ (‖v‖ - ‖v‖⁻¹) / width (dir v) := by
      rw [le_div_iff₀ hw]
      linarith
    linarith
  · have : (‖v‖ - ‖v‖⁻¹) / width (dir v) ≤ 1 := by
      rw [div_le_iff₀ hw]
      linarith
    linarith
  · have h1 : (2 * (((‖v‖ - ‖v‖⁻¹) / width (dir v) + 1) / 2) - 1) * width (dir v) =
        ‖v‖ - ‖v‖⁻¹ := by
      field_simp
      ring
    simp only [point]
    rw [h1, radius_of_pos hn, hd]

/-- A continuous map with the fibres of a quotient map descends to a closed embedding. -/
theorem exists_isClosedEmbedding {S B X : Type*} [TopologicalSpace S] [TopologicalSpace B]
    [TopologicalSpace X] [CompactSpace S] [T2Space B] [T2Space X] {F : S → B} {p : S → X}
    (hF : Continuous F) (hs : Surjective F) (hp : Continuous p)
    (h : ∀ x y, F x = F y ↔ p x = p y) :
    ∃ g : B → X, IsClosedEmbedding g ∧ ∀ x, g (F x) = p x := by
  let f : C(S, B) := ⟨F, hF⟩
  have hq : IsQuotientMap f := hF.isClosedMap.isQuotientMap hF hs
  have : CompactSpace B := hs.compactSpace hF
  let g : C(B, X) := hq.lift ⟨p, hp⟩ fun x y hxy => (h x y).1 hxy
  have hg : ∀ x, g (F x) = p x :=
    DFunLike.congr_fun (hq.lift_comp ⟨p, hp⟩ fun x y hxy => (h x y).1 hxy)
  refine ⟨g, (map_continuous g).isClosedEmbedding fun a b hab => ?_, hg⟩
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  rw [hg, hg] at hab
  exact (h x y).2 hab

/-- The centre of the hole of the annulus with one hole. -/
theorem holeCentre_one : holeCentre 1 0 = 3 / 4 := by
  rw [holeCentre, show (1 / 2 : ℝ) + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2 = (3 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  simp

/-- The annulus with one hole, as a set of inequalities. -/
theorem mem_holedAnnulus_one {z : ℂ} :
    z ∈ holedAnnulus 1 ↔ ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 3 / 4‖ := by
  simp [holedAnnulus, holeCentre_one, and_assoc, dist_eq_norm]

/-- Opposite non-zero numbers have opposite directions. -/
theorem dir_neg {y : ℂ} (hy : y ≠ 0) : dir (-y) = -dir y := by
  refine Circle.ext ?_
  rw [Jordan.coe_dir (neg_ne_zero.2 hy), norm_neg, neg_div, ← Jordan.coe_dir hy]
  rfl

/-- The point `x` is not near a branch point. -/
def IsMiddle (x : (Circle × Circle) × unitInterval) : Prop :=
  ‖1 - point x‖ ^ 2 ≤ 3 * ‖1 + point x‖ ^ 2 ∧ 3 * ‖1 + point x‖ ^ 2 ≤ 8 * ‖1 - point x‖ ^ 2

/-- A point that is not near a branch point is none. -/
theorem IsMiddle.ne_zero {x : (Circle × Circle) × unitInterval} (hx : IsMiddle x) :
    1 - point x ≠ 0 ∧ 1 + point x ≠ 0 := by
  have h0 : ¬ (1 - point x = 0 ∧ 1 + point x = 0) := fun h =>
    two_ne_zero (α := ℂ) (by linear_combination h.1 + h.2)
  constructor <;> intro h
  · have h1 := hx.2
    rw [h, norm_zero] at h1
    exact h0 ⟨h, norm_eq_zero.1 (by nlinarith [norm_nonneg (1 + point x)])⟩
  · have h1 := hx.1
    rw [h, norm_zero] at h1
    exact h0 ⟨norm_eq_zero.1 (by nlinarith [norm_nonneg (1 - point x)]), h⟩

/-- The point `y` of the solid torus is the image of the point `x` near the branch point `ε`, in a
chart that is a disc of radius `1 / k`. -/
def IsDiscCoord (ε : ℂ) (k : ℝ) (x : (Circle × Circle) × unitInterval)
    (y : closedBall (0 : ℂ) 1 × Circle) : Prop :=
  (y.1 : ℂ) = k * conj ((1 - ε * point x) / (1 + ε * point x)) * x.1.2 ∧ y.2 = x.1.2 ^ 2

/-- The point `y` of the product of the sphere with three holes and the circle is the image of the
point `x` away from the branch points. -/
def IsPantsCoord (x : (Circle × Circle) × unitInterval) (y : holedAnnulus 1 × Circle) : Prop :=
  (y.1 : ℂ) = 3 / 4 * ((1 + point x) / (1 - point x)) ^ 2 ∧
    y.2 = x.1.2 * dir ((1 + point x) / (1 - point x))

/-- A disc around one branch point does not contain the other. -/
theorem one_add_ne_zero {v : ℂ} {k : ℝ} (hk : 0 < k) (h : k * ‖1 - v‖ ≤ ‖1 + v‖) : 1 + v ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  have h1 : 1 - v = 0 := norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hk)
  exact two_ne_zero (α := ℂ) (by linear_combination h0 + h1)

/-- A square root of one has norm one. -/
theorem norm_eq_one {ε : ℂ} (hε : ε ^ 2 = 1) : ‖ε‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg ε) two_ne_zero, ← norm_pow, hε, norm_one]

/-- The involution preserves the distances to the branch points up to a factor. -/
theorem norm_one_sub_flip {ε : ℂ} (hε : ε ^ 2 = 1) (x : (Circle × Circle) × unitInterval) :
    ‖1 - ε * point (flip x)‖ * ‖point x‖ = ‖1 - ε * point x‖ := by
  have h := inv_mul_cancel₀ (point_ne_zero x)
  rw [← norm_mul, point_flip, show (1 - ε * (point x)⁻¹) * point x = -ε * (1 - ε * point x) by
    linear_combination -ε * h - point x * hε, norm_mul, norm_neg, norm_eq_one hε, one_mul]

/-- The norm of the first coordinate of a point away from the branch points. -/
theorem IsPantsCoord.norm_mul {x : (Circle × Circle) × unitInterval} {y : holedAnnulus 1 × Circle}
    (h : IsPantsCoord x y) (hx : IsMiddle x) :
    4 * ‖(y.1 : ℂ)‖ * ‖1 - point x‖ ^ 2 = 3 * ‖1 + point x‖ ^ 2 := by
  have h0 : ‖1 - point x‖ ≠ 0 := norm_ne_zero_iff.2 hx.ne_zero.1
  rw [h.1, _root_.norm_mul, norm_pow, norm_div (1 + point x)]
  norm_num
  field_simp

/-- The points over the meridian of a solid torus near a branch point. -/
theorem IsDiscCoord.meridian {ε : ℂ} {k : ℝ} {x : (Circle × Circle) × unitInterval} {u : Circle}
    (h : IsDiscCoord ε k x (solidTorusMeridian u)) (hk : k ≠ 0) :
    (1 - ε * point x) / (1 + ε * point x) = (k⁻¹ : ℝ) * ((x.1.2 * u⁻¹ : Circle) : ℂ) ∧
      x.1.2 * x.1.2 = 1 := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  have h1 : conj (u : ℂ) = k * ((1 - ε * point x) / (1 + ε * point x)) * conj (x.1.2 : ℂ) := by
    have h2 : (u : ℂ) = k * conj ((1 - ε * point x) / (1 + ε * point x)) * x.1.2 := h.1
    rw [h2, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  refine ⟨?_, (sq x.1.2).symm.trans h.2.symm⟩
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv x.1.2] at h1
  rw [Circle.coe_mul, h1, Complex.ofReal_inv]
  have := Circle.coe_ne_zero x.1.2
  field_simp

/-- The involution preserves the discs around the branch points. -/
theorem le_flip_iff {ε : ℂ} (hε : ε ^ 2 = 1) (k : ℝ) (x : (Circle × Circle) × unitInterval) :
    k * ‖1 - ε * point (flip x)‖ ≤ ‖1 + ε * point (flip x)‖ ↔
      k * ‖1 - ε * point x‖ ≤ ‖1 + ε * point x‖ := by
  have h1 := norm_one_sub_flip hε x
  have h2 := norm_one_sub_flip (ε := -ε) (by rw [neg_sq, hε]) x
  simp only [neg_mul, sub_neg_eq_add] at h2
  rw [← h1, ← h2, ← mul_assoc, mul_le_mul_iff_left₀ (norm_pos_iff.2 (point_ne_zero x))]

section Charts

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {P : (Circle × Circle) × unitInterval → X} (hP : Continuous P)
  (hker : ∀ x y, P x = P y ↔ y = x ∨ y = flip x)

include hP hker

/-- The part of the quotient near a branch point is a solid torus. -/
theorem exists_disc_chart {ε : ℂ} (hε : ε ^ 2 = 1) {k : ℝ} (hk : 8 / 3 ≤ k ^ 2) (hk0 : 0 < k) :
    ∃ g : closedBall (0 : ℂ) 1 × Circle → X, IsClosedEmbedding g ∧
      (∀ x, k * ‖1 - ε * point x‖ ≤ ‖1 + ε * point x‖ → ∃ y, IsDiscCoord ε k x y ∧ g y = P x) ∧
      ∀ y, ∃ x, k * ‖1 - ε * point x‖ ≤ ‖1 + ε * point x‖ ∧ IsDiscCoord ε k x y ∧ g y = P x := by
  let S : Set ((Circle × Circle) × unitInterval) :=
    {x | k * ‖1 - ε * point x‖ ≤ ‖1 + ε * point x‖}
  have hpt := continuous_point
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have hne : ∀ x ∈ S, 1 + ε * point x ≠ 0 := fun x hx => one_add_ne_zero hk0 hx
  let Y : S → ℂ := fun x => (1 - ε * point x) / (1 + ε * point x)
  have hYc : Continuous Y := Continuous.div (by fun_prop) (by fun_prop) fun x => hne x x.2
  have hF1 : ∀ x : S, k * conj (Y x) * (x.1.1.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj,
      Circle.norm_coe, mul_one, Real.norm_of_nonneg hk0.le, norm_div, mul_div_assoc',
      div_le_one (norm_pos_iff.2 (hne x x.2))]
    exact x.2
  let F : S → closedBall (0 : ℂ) 1 × Circle := fun x =>
    (⟨k * conj (Y x) * (x.1.1.2 : ℂ), hF1 x⟩, x.1.1.2 ^ 2)
  have hFc : Continuous F := by
    have := Complex.continuous_conj.comp hYc
    exact (Continuous.subtype_mk ((continuous_const.mul this).mul (by fun_prop)) _).prodMk
      (by fun_prop)
  have hFs : ∀ y : closedBall (0 : ℂ) 1 × Circle, ∃ x, F x = y := by
    rintro ⟨⟨a, ha⟩, b⟩
    rw [mem_closedBall_zero_iff] at ha
    obtain ⟨w, hw⟩ : ∃ w : Circle, w ^ 2 = b := by
      obtain ⟨s, hs⟩ := Circle.exp_surjective b
      exact ⟨Circle.exp (s / 2), by rw [sq, ← Circle.exp_add, add_halves, hs]⟩
    have hw1 : conj (w : ℂ) * w = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
    obtain ⟨y, hy⟩ : ∃ y : ℂ, y = conj a * w / k := ⟨_, rfl⟩
    have hyn : k * ‖y‖ ≤ 1 := by
      rw [hy, norm_div, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hk0.le, mul_div_cancel₀ _ hk0.ne']
      exact ha
    have hy2 : 8 / 3 * ‖y‖ ^ 2 ≤ 1 := by
      have h1 : (k * ‖y‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hyn
      nlinarith [sq_nonneg ‖y‖]
    have hy1 : ‖y‖ < 1 := by nlinarith [norm_nonneg y]
    have hp : 1 + y ≠ 0 := fun h => by
      rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h, norm_one] at hy1
      exact lt_irrefl _ hy1
    have hpn : 0 < ‖1 + y‖ := norm_pos_iff.2 hp
    obtain ⟨x, hx, hxw⟩ := exists_point (v := ε * ((1 - y) / (1 + y))) (by
      have h1 : 1 - ε * ((1 - y) / (1 + y)) = ((1 + y) - ε * (1 - y)) / (1 + y) := by
        field_simp
      have h2 : ‖(1 + y) - ε * (1 - y)‖ ≤ 2 := by
        rcases sq_eq_one_iff.1 hε with rfl | rfl
        · rw [show (1 + y) - 1 * (1 - y) = 2 * y by ring, norm_mul, Complex.norm_ofNat]
          linarith
        · rw [show (1 + y) - -1 * (1 - y) = 2 by ring, Complex.norm_ofNat]
      have h3 := norm_eq_one hε
      have h4 : 1 - ‖y‖ ^ 2 ≤ ‖1 - y‖ * ‖1 + y‖ := by
        rw [← norm_mul, show (1 - y) * (1 + y) = 1 - y ^ 2 by ring, ← norm_pow,
          ← norm_one (α := ℂ)]
        exact norm_sub_norm_le _ _
      rw [h1, norm_div, norm_mul, h3, one_mul, norm_div, div_pow, mul_div_assoc',
        div_le_div_iff₀ (by positivity) hpn]
      have h5 : ‖(1 + y) - ε * (1 - y)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg ((1 + y) - ε * (1 - y))]
      nlinarith) w
    have h1 : ε * point x = (1 - y) / (1 + y) := by
      rw [hx, ← mul_assoc, ← sq, hε, one_mul]
    have h2 : 1 - ε * point x = 2 * y / (1 + y) := by
      rw [h1]
      field_simp
      ring
    have h3 : 1 + ε * point x = 2 / (1 + y) := by
      rw [h1]
      field_simp
      ring
    have hxS : x ∈ S := by
      show k * ‖1 - ε * point x‖ ≤ ‖1 + ε * point x‖
      rw [h2, h3, norm_div, norm_div, norm_mul, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hpn.le
      nlinarith [norm_nonneg (2 : ℂ)]
    have hY : Y ⟨x, hxS⟩ = y := by
      simp only [Y]
      rw [h2, h3]
      field_simp
    refine ⟨⟨x, hxS⟩, Prod.ext (Subtype.ext ?_) ?_⟩
    · simp only [F]
      rw [hY, hxw, hy]
      simp only [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      rw [mul_div_cancel₀ _ hkc, mul_assoc, hw1, mul_one]
    · simp only [F]
      rw [hxw, hw]
  obtain ⟨g, hg, hgF⟩ := exists_isClosedEmbedding hFc hFs (hP.comp continuous_subtype_val) (by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
    have hw0 := Circle.coe_ne_zero x.1.2
    rw [comp_apply, comp_apply, hker]
    constructor
    · intro h
      have h1 : (x'.1.2 : ℂ) ^ 2 = (x.1.2 : ℂ) ^ 2 := by
        rw [← Circle.coe_pow, ← Circle.coe_pow]
        exact congrArg (fun y : closedBall (0 : ℂ) 1 × Circle => (y.2 : ℂ)) h.symm
      have h2 : k * conj (Y ⟨x, hx⟩) * (x.1.2 : ℂ) = k * conj (Y ⟨x', hx'⟩) * (x'.1.2 : ℂ) :=
        congrArg (fun y : closedBall (0 : ℂ) 1 × Circle => (y.1 : ℂ)) h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e | e
      · rw [e] at h2
        have h3 := (starRingEnd ℂ).injective (mul_left_cancel₀ hkc (mul_right_cancel₀ hw0 h2))
        rw [div_eq_div_iff (hne x hx) (hne x' hx')] at h3
        refine Or.inl (eq_of_point_eq ?_ (Circle.ext e))
        linear_combination ε / 2 * h3 + (point x - point x') * hε
      · rw [e, mul_neg, ← neg_mul, ← mul_neg, ← map_neg] at h2
        have h3 := (starRingEnd ℂ).injective (mul_left_cancel₀ hkc (mul_right_cancel₀ hw0 h2))
        rw [← neg_div, div_eq_div_iff (hne x hx) (hne x' hx')] at h3
        refine Or.inr (eq_of_point_eq ?_ (Circle.ext e))
        rw [point_flip]
        refine eq_inv_of_mul_eq_one_left ?_
        linear_combination - h3 / 2 - point x * point x' * hε
    · rintro (rfl | rfl)
      · rfl
      · have h1 : Y ⟨flip x, hx'⟩ = -Y ⟨x, hx⟩ := by
          have h2 := hne _ hx'
          rw [point_flip] at h2
          simp only [Y]
          rw [point_flip, ← neg_div, div_eq_div_iff h2 (hne x hx)]
          have := mul_inv_cancel₀ (point_ne_zero x)
          linear_combination -2 * ε ^ 2 * this - 2 * hε
        refine Prod.ext (Subtype.ext ?_) ?_
        · show k * conj (Y ⟨x, hx⟩) * (x.1.2 : ℂ) = k * conj (Y ⟨flip x, hx'⟩) * -(x.1.2 : ℂ)
          rw [h1, map_neg]
          ring
        · exact (neg_sq x.1.2).symm)
  refine ⟨g, hg, fun x hx => ⟨_, ⟨rfl, rfl⟩, hgF ⟨x, hx⟩⟩, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hFs y
  exact ⟨x, x.2, ⟨rfl, rfl⟩, hgF x⟩

/-- The part of the quotient away from the branch points is the product of a sphere with three
holes and the circle. -/
theorem exists_pants_chart :
    ∃ j : holedAnnulus 1 × Circle → X, IsClosedEmbedding j ∧
      (∀ x, IsMiddle x → ∃ y, IsPantsCoord x y ∧ j y = P x) ∧
      ∀ y, ∃ x, IsMiddle x ∧ IsPantsCoord x y ∧ j y = P x := by
  let S : Set ((Circle × Circle) × unitInterval) := {x | IsMiddle x}
  have hpt := continuous_point
  have hS : IsClosed S := by
    simp only [S, IsMiddle, ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have hne : ∀ x ∈ S, 1 - point x ≠ 0 ∧ 1 + point x ≠ 0 := fun x hx => IsMiddle.ne_zero hx
  let Y : S → ℂ := fun x => (1 + point x) / (1 - point x)
  have hY0 : ∀ x, Y x ≠ 0 := fun x => div_ne_zero (hne x x.2).2 (hne x x.2).1
  have hYc : Continuous Y := Continuous.div (by fun_prop) (by fun_prop) fun x => (hne x x.2).1
  have hF1 : ∀ x : S, 3 / 4 * Y x ^ 2 ∈ holedAnnulus 1 := fun x => by
    have h0 : 0 < ‖1 - point x‖ := norm_pos_iff.2 (hne x x.2).1
    have h1 : 3 / 4 * Y x ^ 2 - 3 / 4 = 3 * point x / (1 - point x) ^ 2 := by
      have := (hne x x.2).1
      simp only [Y]
      field_simp
      ring
    have h2 : ‖3 / 4 * Y x ^ 2‖ = 3 / 4 * ‖1 + point x‖ ^ 2 / ‖1 - point x‖ ^ 2 := by
      simp only [Y]
      rw [norm_mul, norm_pow, norm_div (1 + point x), div_pow, mul_div_assoc]
      norm_num
    rw [mem_holedAnnulus_one, h1, h2, norm_div, norm_mul, norm_pow, Complex.norm_ofNat,
      div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    refine ⟨by linarith [x.2.2], by linarith [x.2.1], by linarith [norm_one_sub_point x]⟩
  let F : S → holedAnnulus 1 × Circle := fun x => (⟨3 / 4 * Y x ^ 2, hF1 x⟩, x.1.1.2 * dir (Y x))
  have hFc : Continuous F :=
    (Continuous.subtype_mk (by fun_prop) _).prodMk
      ((by fun_prop : Continuous fun x : S => x.1.1.2).mul
        (Jordan.continuousOn_dir.comp_continuous hYc hY0))
  have hFs : ∀ y : holedAnnulus 1 × Circle, ∃ x, F x = y := by
    rintro ⟨⟨z, hz⟩, c⟩
    obtain ⟨h1, h2, h3⟩ := mem_holedAnnulus_one.1 hz
    obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 2 = 4 / 3 * z :=
      ⟨_, Complex.cpow_nat_inv_pow (4 / 3 * z) two_ne_zero⟩
    have hyn : ‖y‖ ^ 2 = 4 / 3 * ‖z‖ := by
      rw [← norm_pow, hy, norm_mul]
      norm_num
    have hy2 : 1 / 3 ≤ ‖y - 1‖ * ‖y + 1‖ := by
      rw [← norm_mul, show (y - 1) * (y + 1) = 4 / 3 * (z - 3 / 4) by linear_combination hy,
        norm_mul]
      norm_num
      linarith
    have hp : y + 1 ≠ 0 := fun h => by
      rw [h, norm_zero, mul_zero] at hy2
      norm_num at hy2
    have hpn : 0 < ‖y + 1‖ := norm_pos_iff.2 hp
    have h4 : 1 - (y - 1) / (y + 1) = 2 / (y + 1) := by
      field_simp
      ring
    have h5 : 1 + (y - 1) / (y + 1) = 2 * y / (y + 1) := by
      field_simp
      ring
    obtain ⟨x, hx, hxw⟩ := exists_point (v := (y - 1) / (y + 1)) (by
      rw [h4, norm_div, norm_div, Complex.norm_ofNat, div_pow, mul_div_assoc',
        div_le_div_iff₀ (by positivity) hpn]
      nlinarith) (c * (dir y)⁻¹)
    rw [← hx] at h4 h5
    have hxS : x ∈ S := by
      show ‖1 - point x‖ ^ 2 ≤ 3 * ‖1 + point x‖ ^ 2 ∧ 3 * ‖1 + point x‖ ^ 2 ≤ 8 * ‖1 - point x‖ ^ 2
      rw [h4, h5, norm_div, norm_div, norm_mul, div_pow, div_pow, mul_pow, hyn, Complex.norm_ofNat,
        mul_div_assoc', mul_div_assoc']
      constructor <;> refine div_le_div_of_nonneg_right ?_ (by positivity) <;> linarith
    have hY : Y ⟨x, hxS⟩ = y := by
      simp only [Y]
      rw [h4, h5]
      field_simp
    refine ⟨⟨x, hxS⟩, Prod.ext (Subtype.ext ?_) ?_⟩
    · simp only [F]
      rw [hY, hy]
      ring
    · simp only [F]
      rw [hY, hxw, inv_mul_cancel_right]
  obtain ⟨j, hj, hjF⟩ := exists_isClosedEmbedding hFc hFs (hP.comp continuous_subtype_val) (by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩
    have h0 := hne x hx
    have h0' := hne x' hx'
    rw [comp_apply, comp_apply, hker]
    constructor
    · intro h
      have h1 : 3 / 4 * Y ⟨x', hx'⟩ ^ 2 = 3 / 4 * Y ⟨x, hx⟩ ^ 2 :=
        congrArg (fun y : holedAnnulus 1 × Circle => (y.1 : ℂ)) h.symm
      have h2 : x.1.2 * dir (Y ⟨x, hx⟩) = x'.1.2 * dir (Y ⟨x', hx'⟩) := congrArg Prod.snd h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ (by norm_num) h1) with e | e
      · rw [e] at h2
        rw [div_eq_div_iff h0'.1 h0.1] at e
        refine Or.inl (eq_of_point_eq ?_ (mul_right_cancel h2).symm)
        linear_combination e / 2
      · rw [e, dir_neg (hY0 _), mul_neg, ← neg_mul] at h2
        rw [← neg_div, div_eq_div_iff h0'.1 h0.1] at e
        refine Or.inr (eq_of_point_eq ?_ ?_)
        · rw [point_flip]
          refine eq_inv_of_mul_eq_one_left ?_
          linear_combination - e / 2
        · show x'.1.2 = -x.1.2
          rw [mul_right_cancel h2, neg_neg]
    · rintro (rfl | rfl)
      · rfl
      · have h1 : Y ⟨flip x, hx'⟩ = -Y ⟨x, hx⟩ := by
          rw [point_flip] at h0'
          simp only [Y]
          rw [point_flip, ← neg_div, div_eq_div_iff h0'.1 h0.1]
          linear_combination -2 * mul_inv_cancel₀ (point_ne_zero x)
        refine Prod.ext (Subtype.ext ?_) ?_
        · show 3 / 4 * Y ⟨x, hx⟩ ^ 2 = 3 / 4 * Y ⟨flip x, hx'⟩ ^ 2
          rw [h1, neg_sq]
        · show x.1.2 * dir (Y ⟨x, hx⟩) = -x.1.2 * dir (Y ⟨flip x, hx'⟩)
          rw [h1, dir_neg (hY0 _), neg_mul_neg])
  refine ⟨j, hj, fun x hx => ⟨_, ⟨rfl, rfl⟩, hjF ⟨x, hx⟩⟩, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hFs y
  exact ⟨x, x.2, ⟨rfl, rfl⟩, hjF x⟩

/-- A solid torus near a branch point is attached to the middle part along the torus over a
boundary circle, with the given slope. -/
theorem exists_filling {ε : ℂ} (hε : ε ^ 2 = 1) {k : ℝ} (hk : 8 / 3 ≤ k ^ 2) (hk0 : 0 < k)
    {j : holedAnnulus 1 × Circle → X} (hj1 : ∀ x, IsMiddle x → ∃ y, IsPantsCoord x y ∧ j y = P x)
    (hj2 : ∀ y, ∃ x, IsMiddle x ∧ IsPantsCoord x y ∧ j y = P x) {i : Fin 3} {r : ℚ}
    (hT : ∀ x y, IsMiddle x → IsPantsCoord x y →
      (y.1 ∈ range (boundaryCircle 1 i) ↔ k * ‖1 - ε * point x‖ = ‖1 + ε * point x‖))
    (hle : ∀ x, IsMiddle x → k * ‖1 - ε * point x‖ ≤ ‖1 + ε * point x‖ →
      k * ‖1 - ε * point x‖ = ‖1 + ε * point x‖)
    (hm : ∀ x, k * ‖1 - ε * point x‖ = ‖1 + ε * point x‖ → IsMiddle x)
    (hr : ∀ x u, IsMiddle x → IsDiscCoord ε k x (solidTorusMeridian u) →
      IsPantsCoord x (slopeCurve (boundaryCircle 1 i) r u)) :
    ∃ g : closedBall (0 : ℂ) 1 × Circle → X, IsClosedEmbedding g ∧
      range g = P '' {x | k * ‖1 - ε * point x‖ ≤ ‖1 + ε * point x‖} ∧
      range j ∩ range g = j '' boundaryTorus 1 i ∧
      g '' {y | ‖(y.1 : ℂ)‖ = 1} = j '' boundaryTorus 1 i ∧
      ∀ u, g (solidTorusMeridian u) = j (slopeCurve (boundaryCircle 1 i) r u) := by
  obtain ⟨g, hg, hg1, hg2⟩ := exists_disc_chart hP hker hε hk hk0
  -- the norm of the disc coordinate
  have hnorm : ∀ x y, k * ‖1 - ε * point x‖ ≤ ‖1 + ε * point x‖ → IsDiscCoord ε k x y →
      (‖(y.1 : ℂ)‖ = 1 ↔ k * ‖1 - ε * point x‖ = ‖1 + ε * point x‖) := fun x y hx hy => by
    have h0 : 0 < ‖1 + ε * point x‖ := norm_pos_iff.2 (one_add_ne_zero hk0 hx)
    rw [hy.1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hk0.le, norm_div, mul_div_assoc', div_eq_one_iff_eq h0.ne']
  -- a torus point comes from a point of both parts
  have htorus : ∀ y ∈ boundaryTorus 1 i, ∃ a, ‖(a.1 : ℂ)‖ = 1 ∧ g a = j y := fun y hy => by
    obtain ⟨x, hx, hxy, hjy⟩ := hj2 y
    have he := (hT x y hx hxy).1 hy
    obtain ⟨a, ha, hga⟩ := hg1 x he.le
    exact ⟨a, (hnorm x a he.le ha).2 he, hga.trans hjy.symm⟩
  refine ⟨g, hg, ?_, ?_, ?_, fun u => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx, -, h⟩ := hg2 y
      exact ⟨x, hx, h.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, -, h⟩ := hg1 x hx
      exact ⟨y, h⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, rfl⟩, a, ha⟩
      obtain ⟨x, hx, hxy, hjy⟩ := hj2 y
      obtain ⟨x', hx', -, hga⟩ := hg2 a
      refine ⟨y, (hT x y hx hxy).2 (hle x hx ?_), rfl⟩
      rcases (hker x x').1 (hjy.symm.trans (ha.symm.trans hga)) with rfl | rfl
      · exact hx'
      · exact (le_flip_iff hε k x).1 hx'
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, -, ha⟩ := htorus y hy
      exact ⟨⟨y, rfl⟩, a, ha⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨x, hx, hxa, hga⟩ := hg2 a
      have he := (hnorm x a hx hxa).1 ha
      obtain ⟨y, hxy, hjy⟩ := hj1 x (hm x he)
      exact ⟨y, (hT x y (hm x he) hxy).2 he, hjy.trans hga.symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, h⟩ := htorus y hy
      exact ⟨a, ha, h⟩
  · obtain ⟨x, hx, hxa, hga⟩ := hg2 (solidTorusMeridian u)
    have he := (hnorm x _ hx hxa).1 (Circle.norm_coe u)
    obtain ⟨y, hxy, hjy⟩ := hj1 x (hm x he)
    have h := hr x u (hm x he) hxa
    rw [hga, ← hjy, show y = slopeCurve (boundaryCircle 1 i) r u from
      Prod.ext (Subtype.ext (hxy.1.trans h.1.symm)) (hxy.2.trans h.2.symm)]

end Charts

/-- The quotient of the torus times the interval by the involution is the product of a sphere with
three holes and the circle with solid tori attached along two of its boundary tori. -/
theorem exists_gluing {X : Type*} [TopologicalSpace X] [T2Space X]
    {P : (Circle × Circle) × unitInterval → X} (hP : Continuous P) (hs : Surjective P)
    (hker : ∀ x y, P x = P y ↔ y = x ∨ y = flip x) :
    ∃ (j : holedAnnulus 1 × Circle → X) (g : Fin 2 → closedBall (0 : ℂ) 1 × Circle → X),
      IsDehnFillingGluing j g (fun i => boundaryTorus 1 (i.castLE (by omega)))
        (fun i => slopeCurve (boundaryCircle 1 (i.castLE (by omega)))
          ([1 / 2, -1 / 2].getD i 0)) ∧ ∀ y, ∃ x, IsPantsCoord x y ∧ j y = P x := by
  obtain ⟨j, hj, hj1, hj2⟩ := exists_pants_chart hP hker
  have hT0 : ∀ z : holedAnnulus 1, z ∈ range (boundaryCircle 1 0) ↔ ‖(z : ℂ)‖ = 2 := fun z => by
    constructor
    · rintro ⟨u, rfl⟩
      show ‖((2 : ℝ) : ℂ) * (u : ℂ)‖ = 2
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg two_pos.le]
    · intro h
      refine ⟨dir z, Subtype.ext ?_⟩
      have h0 : (z : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [h]; norm_num)
      have h1 := Jordan.norm_mul_dir h0
      rwa [h] at h1
  have hT1 : ∀ z : holedAnnulus 1, z ∈ range (boundaryCircle 1 1) ↔ ‖(z : ℂ)‖ = 1 / 4 := fun z => by
    constructor
    · rintro ⟨u, rfl⟩
      show ‖((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ)‖ = 1 / 4
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    · intro h
      refine ⟨(dir z)⁻¹, Subtype.ext ?_⟩
      have h0 : (z : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [h]; norm_num)
      have h1 := Jordan.norm_mul_dir h0
      rw [h, ← inv_inv (dir z)] at h1
      exact h1
  have hsq : ∀ {k a b : ℝ}, 0 ≤ k → 0 ≤ a → 0 ≤ b → (k * a = b ↔ k ^ 2 * a ^ 2 = b ^ 2) :=
    fun hk ha hb => by rw [← mul_pow, sq_eq_sq₀ (by positivity) hb]
  have hsq' : ∀ {k a b : ℝ}, 0 ≤ k → 0 ≤ a → 0 ≤ b → (k * a ≤ b ↔ k ^ 2 * a ^ 2 ≤ b ^ 2) :=
    fun hk ha hb => by rw [← mul_pow, sq_le_sq₀ (by positivity) hb]
  obtain ⟨g₀, hg₀, hr₀, hj₀, ht₀, hm₀⟩ := exists_filling hP hker (ε := 1) (k := √(8 / 3))
    (i := 0) (r := 1 / 2) (one_pow 2) (by rw [Real.sq_sqrt (by norm_num)]) (by positivity) hj1 hj2
    (fun x y hx hxy => by
      have h1 := hxy.norm_mul hx
      have h2 : 0 < ‖1 - point x‖ := norm_pos_iff.2 hx.ne_zero.1
      rw [hT0, one_mul, hsq (by positivity) (norm_nonneg _) (norm_nonneg _),
        Real.sq_sqrt (by norm_num)]
      constructor
      · intro h
        rw [h] at h1
        linarith
      · intro h
        refine mul_right_cancel₀ (pow_ne_zero 2 h2.ne') ?_
        linarith)
    (fun x hx h => by
      rw [one_mul, hsq' (by positivity) (norm_nonneg _) (norm_nonneg _),
        Real.sq_sqrt (by norm_num)] at h
      rw [one_mul, hsq (by positivity) (norm_nonneg _) (norm_nonneg _),
        Real.sq_sqrt (by norm_num)]
      linarith [hx.2])
    (fun x h => by
      rw [one_mul, hsq (by positivity) (norm_nonneg _) (norm_nonneg _),
        Real.sq_sqrt (by norm_num)] at h
      constructor <;> linarith [sq_nonneg ‖1 - point x‖])
    (fun x u hx h => by
      obtain ⟨h1, h2⟩ := h.meridian (by positivity)
      have h3 : (1 + point x) / (1 - point x) = (√(8 / 3) : ℝ) * ((u * x.1.2 : Circle) : ℂ) := by
        rw [one_mul] at h1
        rw [← inv_div, h1, mul_inv, ← Complex.ofReal_inv, inv_inv, ← Circle.coe_inv, mul_inv,
          inv_inv, inv_eq_of_mul_eq_one_left h2, mul_comm u]
      have h4 : (1 / 2 : ℚ).den = 2 := by norm_num
      have h5 : (1 / 2 : ℚ).num = 1 := by norm_num
      constructor
      · rw [h3]
        show ((2 : ℝ) : ℂ) * ((u ^ (1 / 2 : ℚ).den : Circle) : ℂ) = _
        rw [h4, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), ← Circle.coe_pow,
          mul_pow, sq x.1.2, h2, mul_one]
        push_cast
        ring
      · rw [h3, Jordan.dir_ofReal_mul (by positivity)]
        show u ^ (1 / 2 : ℚ).num = _
        rw [h5, zpow_one, mul_left_comm, h2, mul_one])
  obtain ⟨g₁, hg₁, hr₁, hj₁, ht₁, hm₁⟩ := exists_filling hP hker (ε := -1) (k := √3)
    (i := 1) (r := -1 / 2) (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (by positivity) hj1 hj2
    (fun x y hx hxy => by
      have h1 := hxy.norm_mul hx
      have h2 : 0 < ‖1 - point x‖ := norm_pos_iff.2 hx.ne_zero.1
      rw [hT1, neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, hsq (by positivity) (norm_nonneg _)
        (norm_nonneg _), Real.sq_sqrt (by norm_num)]
      constructor
      · intro h
        rw [h] at h1
        linarith
      · intro h
        refine mul_right_cancel₀ (pow_ne_zero 2 h2.ne') ?_
        linarith)
    (fun x hx h => by
      rw [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, hsq' (by positivity) (norm_nonneg _)
        (norm_nonneg _), Real.sq_sqrt (by norm_num)] at h
      rw [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, hsq (by positivity) (norm_nonneg _)
        (norm_nonneg _), Real.sq_sqrt (by norm_num)]
      linarith [hx.1])
    (fun x h => by
      rw [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, hsq (by positivity) (norm_nonneg _)
        (norm_nonneg _), Real.sq_sqrt (by norm_num)] at h
      constructor <;> linarith [sq_nonneg ‖1 - point x‖])
    (fun x u hx h => by
      obtain ⟨h1, h2⟩ := h.meridian (by positivity)
      rw [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg] at h1
      have h4 : (-1 / 2 : ℚ).den = 2 := by norm_num
      have h5 : (-1 / 2 : ℚ).num = -1 := by norm_num
      constructor
      · rw [h1]
        show ((1 / 4 : ℝ) : ℂ) * (((u ^ (-1 / 2 : ℚ).den)⁻¹ : Circle) : ℂ) = _
        rw [h4, mul_pow, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num),
          ← Circle.coe_pow, mul_pow, sq x.1.2, h2, one_mul, inv_pow]
        push_cast
        ring
      · rw [h1, Jordan.dir_ofReal_mul (by positivity)]
        show u ^ (-1 / 2 : ℚ).num = _
        rw [h5, zpow_neg_one, ← mul_assoc, h2, one_mul])
  have hdisj : Disjoint (range g₀) (range g₁) := by
    rw [hr₀, hr₁, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    replace hx' : √3 * ‖1 - -1 * point x‖ ≤ ‖1 + -1 * point x‖ := by
      rcases (hker x' x).1 he with rfl | rfl
      · exact hx'
      · exact (le_flip_iff (by norm_num) _ x').2 hx'
    replace hx : √(8 / 3) * ‖1 - 1 * point x‖ ≤ ‖1 + 1 * point x‖ := hx
    have h0 : 0 < ‖1 + 1 * point x‖ := norm_pos_iff.2 (one_add_ne_zero (by positivity) hx)
    rw [hsq' (by positivity) (norm_nonneg _) (norm_nonneg _), Real.sq_sqrt (by norm_num)] at hx hx'
    rw [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg] at hx'
    rw [one_mul] at hx h0
    nlinarith
  have hcover : range j ∪ (range g₀ ∪ range g₁) = univ := by
    refine eq_univ_of_forall fun m => ?_
    obtain ⟨x, rfl⟩ := hs m
    rw [hr₀, hr₁]
    by_cases h0 : √(8 / 3) * ‖1 - 1 * point x‖ ≤ ‖1 + 1 * point x‖
    · exact Or.inr (Or.inl ⟨x, h0, rfl⟩)
    by_cases h1 : √3 * ‖1 - -1 * point x‖ ≤ ‖1 + -1 * point x‖
    · exact Or.inr (Or.inr ⟨x, h1, rfl⟩)
    rw [hsq' (by positivity) (norm_nonneg _) (norm_nonneg _), Real.sq_sqrt (by norm_num),
      not_le] at h0 h1
    rw [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg] at h1
    rw [one_mul] at h0
    obtain ⟨y, -, hy⟩ := hj1 x ⟨h1.le, by linarith⟩
    exact Or.inl ⟨y, hy⟩
  refine ⟨j, ![g₀, g₁], ⟨hj, Fin.forall_fin_two.2 ⟨hg₀, hg₁⟩, Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun h => (h rfl).elim, fun _ => hdisj⟩, Fin.forall_fin_two.2
      ⟨fun _ => hdisj.symm, fun h => (h rfl).elim⟩⟩, ?_, Fin.forall_fin_two.2 ⟨hj₀, hj₁⟩,
    Fin.forall_fin_two.2 ⟨ht₀, ht₁⟩, Fin.forall_fin_two.2 ⟨hm₀, hm₁⟩⟩, fun y => ?_⟩
  · rw [← hcover]
    congr 1
    ext m
    simp [Fin.exists_fin_two]
  · obtain ⟨x, -, hx⟩ := hj2 y
    exact ⟨x, hx⟩

/-- **The interval bundle over the Klein bottle.**  The quotient of the torus times the interval by
the involution `(z, w, t) ↦ (z⁻¹, -w, 1 - t)` is the Seifert manifold `M(0, 1; 1/2, -1/2)`. -/
theorem isSeifertManifold {X : Type*} [TopologicalSpace X] [T2Space X]
    {P : (Circle × Circle) × unitInterval → X} (hP : Continuous P) (hs : Surjective P)
    (hker : ∀ x y, P x = P y ↔ y = x ∨ y = ((x.1.1⁻¹, -x.1.2), unitInterval.symm x.2)) :
    IsSeifertManifold 0 1 [1 / 2, -1 / 2] X := by
  have hq : IsQuotientMap P := hP.isClosedMap.isQuotientMap hP hs
  let e : Quotient (Setoid.ker P) ≃ₜ X := IsQuotientMap.homeomorph (f := ⟨P, hP⟩) hq
  have : T2Space (Quotient (Setoid.ker P)) := e.symm.t2Space
  let p : (Circle × Circle) × unitInterval → Quotient (Setoid.ker P) := Quotient.mk _
  have hp : Continuous p := continuous_quot_mk
  have hpk : ∀ x y, p x = p y ↔ y = x ∨ y = flip x := fun x y =>
    Quotient.eq.trans (hker x y)
  obtain ⟨j, g, hg, -⟩ := exists_gluing hp Quotient.exists_rep hpk
  refine ⟨Quotient (Setoid.ker P), inferInstance, j, e, ⟨g, hg⟩, e.isQuotientMap, fun y y' => ?_⟩
  refine e.injective.eq_iff.trans ⟨Or.inl, ?_⟩
  rintro (h | ⟨x, x', ⟨i, i', u, t, -, h⟩, -⟩)
  · exact h
  · rw [if_pos le_rfl] at h
    obtain ⟨⟨k, hk⟩, -⟩ := h
    have h1 := i.isLt
    have h2 := i'.isLt
    have h3 : genusHoles 0 = 0 := rfl
    simp only [List.length_cons, List.length_nil, h3] at h1 h2 hk
    omega

end FurtherTheory.TwistedProduct

end
