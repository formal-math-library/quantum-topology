import Canon.Lemmas.FurtherTheory.TwistedProduct
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.HoledAnnulus
import Canon.Lemmas.Manifold3.PantsFilling
import Canon.Lemmas.Manifold3.SeifertFillingThree

/-!
# The two Seifert fibrations of the prism manifolds

The Seifert manifolds over the sphere with the slopes `1/2`, `-1/2` and `r` are the Seifert
manifolds over the projective plane with the slope `1/r`: `M(0, 0; 1/2, -1/2, r)` is
`M(-1, 0; 1/r)`.  Both are the interval bundle over the Klein bottle with a solid torus attached.
The model is a solid torus, as the product of an annulus and the circle filled along the outer
torus, with the inner torus folded by `(x, t) ↦ (-x, t⁻¹)`.

## Main results

* `FurtherTheory.CrosscapFilling.isSeifertManifold_iff`
-/

open Set Metric Topology Function Manifold3
open Manifold3.AnnulusOuterFilling (Ann)
open Manifold3.PantsFilling (OffAnn slideHomeomorph)
open Jordan (dir)
open FurtherTheory.TwistedProduct hiding isSeifertManifold
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.CrosscapFilling

/-- The ends of the interval are the boundary of the band. -/
theorem norm_one_sub_point_eq_iff (x : (Circle × Circle) × unitInterval) :
    ‖1 - point x‖ ^ 2 = 12 * ‖point x‖ ↔ x.2 = 0 ∨ x.2 = 1 := by
  have hr := radius_pos ((2 * x.2 - 1) * width x.1.1)
  have hd := radius_sub_inv ((2 * x.2 - 1) * width x.1.1)
  have h1 := mul_inv_cancel₀ hr.ne'
  have hw := width_sq x.1.1
  have hz := re_mem x.1.1
  rw [norm_point, point, sq_norm_one_sub_mul]
  generalize radius ((2 * x.2 - 1) * width x.1.1) = r at *
  generalize (x.1.1 : ℂ).re = c at *
  have hi := inv_pos.2 hr
  have h2 : (1 + r ^ 2 - 2 * r * c - 12 * r) * (r⁻¹ * (r + r⁻¹ + (12 + 2 * c))) =
      16 * ((6 + c) ^ 2 - 1) * (x.2 * (x.2 - 1)) := by
    have h3 : (r - r⁻¹) ^ 2 = (2 * x.2 - 1) ^ 2 * (4 * ((6 + c) ^ 2 - 1)) := by
      rw [hd, mul_pow, hw]
    have h4 : (1 + r ^ 2 - 2 * r * c - 12 * r) * r⁻¹ = r + r⁻¹ - (12 + 2 * c) := by
      linear_combination (r - 2 * c - 12) * h1
    rw [← mul_assoc, h4]
    linear_combination h3 + 4 * h1
  have h5 : 0 < r⁻¹ * (r + r⁻¹ + (12 + 2 * c)) := by
    refine mul_pos hi ?_
    linarith
  have h6 : 0 < 16 * ((6 + c) ^ 2 - 1) := by nlinarith
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right h5.ne', h2, mul_eq_zero_iff_left h6.ne', mul_eq_zero,
    sub_eq_zero, Icc.coe_eq_zero, Icc.coe_eq_one]

/-- The value of the Moebius transformation `v ↦ (1 + v) / (1 - v)` at the boundary point of the
band in the direction `z`. -/
def edge (z : Circle) : ℂ := (1 + point ((z, 1), 0)) / (1 - point ((z, 1), 0))

/-- The boundary points of the band lie in the open unit disc. -/
theorem norm_point_zero_lt (z : Circle) : ‖point ((z, 1), 0)‖ < 1 := by
  have h1 := radius_pos (width z)
  have h2 := radius_sub_inv (width z)
  have h3 := mul_inv_cancel₀ h1.ne'
  have h4 := width_pos z
  have h5 := inv_pos.2 h1
  rw [norm_point]
  simp only [Icc.coe_zero, mul_zero, zero_sub, neg_one_mul]
  rw [radius_neg]
  nlinarith

/-- The Moebius transformation has no pole on the boundary of the band. -/
theorem one_sub_ne_zero (z : Circle) : 1 - point ((z, 1), 0) ≠ 0 := fun h => by
  have h1 := norm_point_zero_lt z
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

/-- The values on the boundary of the band have positive real part. -/
theorem re_edge_pos (z : Circle) : 0 < (edge z).re := by
  have h1 := norm_point_zero_lt z
  have h2 : 0 < Complex.normSq (1 - point ((z, 1), 0)) := Complex.normSq_pos.2 (one_sub_ne_zero z)
  have h3 : Complex.normSq (point ((z, 1), 0)) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (point ((z, 1), 0))]
  rw [edge, Complex.div_re, ← add_div]
  refine div_pos ?_ h2
  rw [Complex.normSq_apply] at h3
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im]
  linarith

/-- The square of a value on the boundary of the band lies on a circle around `1`. -/
theorem norm_edge_sq_sub_one (z : Circle) : ‖edge z ^ 2 - 1‖ = 1 / 3 := by
  have h0 := one_sub_ne_zero z
  have h1 := (norm_one_sub_point_eq_iff ((z, 1), 0)).2 (Or.inl rfl)
  have h2 : edge z ^ 2 - 1 = 4 * point ((z, 1), 0) / (1 - point ((z, 1), 0)) ^ 2 := by
    rw [edge]
    field_simp
    ring
  have h3 : 0 < ‖point ((z, 1), 0)‖ := norm_pos_iff.2 (point_ne_zero _)
  rw [h2, norm_div, norm_pow, h1, norm_mul, Complex.norm_ofNat]
  field_simp
  norm_num

/-- Conjugate directions have conjugate values. -/
theorem edge_inv (z : Circle) : edge z⁻¹ = conj (edge z) := by
  simp [edge, point, width_inv, ← Circle.coe_inv_eq_conj]

/-- The value on the boundary of the band is continuous. -/
theorem continuous_edge : Continuous edge := by
  have h : Continuous fun z : Circle => point ((z, 1), 0) := continuous_point.comp (by fun_prop)
  exact (continuous_const.add h).div (continuous_const.sub h) one_sub_ne_zero

/-- The value on the boundary of the band determines the direction. -/
theorem edge_injective : Injective edge := fun z z' h => by
  rw [edge, edge, div_eq_div_iff (one_sub_ne_zero z) (one_sub_ne_zero z')] at h
  have h1 : point ((z, 1), 0) = point ((z', 1), 0) := by linear_combination h / 2
  exact congrArg (fun x => x.1.1) (eq_of_point_eq h1 rfl)

/-- The direction of the boundary point `z` of the band, seen from the centre of the hole of the
annulus. -/
def turn (z : Circle) : Circle := (dir (edge z ^ 2 - 1))⁻¹

/-- The square of a value on the boundary of the band. -/
theorem edge_sq (z : Circle) : edge z ^ 2 = 1 + ((turn z)⁻¹ : Circle) / 3 := by
  have h1 := norm_edge_sq_sub_one z
  have h2 := Jordan.norm_mul_dir (norm_pos_iff.1 (h1.symm ▸ (by norm_num : (0 : ℝ) < 1 / 3)))
  rw [h1] at h2
  rw [turn, inv_inv]
  push_cast at h2
  linear_combination -h2

/-- Conjugate boundary points have conjugate directions. -/
theorem turn_inv (z : Circle) : turn z⁻¹ = (turn z)⁻¹ := by
  have h1 := congrArg conj (edge_sq z)
  have h2 := edge_sq z⁻¹
  rw [edge_inv, ← map_pow, h1, map_add, map_div₀, map_one, ← Circle.coe_inv_eq_conj,
    Complex.conj_ofNat] at h2
  refine (inv_inj.1 (Circle.ext ?_)).symm
  linear_combination 3 * h2

/-- The direction is injective. -/
theorem turn_injective : Injective turn := fun z z' h => by
  have h1 : edge z ^ 2 = edge z' ^ 2 := by rw [edge_sq, edge_sq, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h1 | h1
  · exact edge_injective h1
  · have h2 := re_edge_pos z
    rw [h1, Complex.neg_re] at h2
    exact absurd (re_edge_pos z') (by linarith)

/-- The direction is continuous. -/
theorem continuous_turn : Continuous turn := by
  refine (Jordan.continuousOn_dir.comp_continuous ((continuous_edge.pow 2).sub continuous_const)
    fun z => ?_).inv
  exact norm_pos_iff.1 ((norm_edge_sq_sub_one z).symm ▸ (by norm_num : (0 : ℝ) < 1 / 3))

/-- The circle of the hole. -/
theorem coe_hole_circle (u : Circle) :
    (boundaryCircle 1 2 u : ℂ) = 3 / 4 + (u⁻¹ : Circle) / 4 := by
  rw [← holeCentre_one]
  show holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * (u⁻¹ : Circle) = _
  push_cast
  ring

/-- The circle of the hole lies between the other two boundary circles. -/
theorem norm_hole_circle (u : Circle) :
    1 / 2 ≤ ‖(boundaryCircle 1 2 u : ℂ)‖ ∧ ‖(boundaryCircle 1 2 u : ℂ)‖ ≤ 1 := by
  have h1 : ‖((u⁻¹ : Circle) : ℂ) / 4‖ = 1 / 4 := by
    rw [norm_div, Circle.norm_coe, Complex.norm_ofNat]
  have h2 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  have h3 := norm_add_le (3 / 4 : ℂ) ((u⁻¹ : Circle) / 4)
  have h4 := norm_sub_le_norm_add (3 / 4 : ℂ) ((u⁻¹ : Circle) / 4)
  rw [h1, h2] at h3 h4
  rw [coe_hole_circle]
  constructor <;> linarith

/-- The coordinates of the points over the circle of the hole. -/
theorem exists_of_isPantsCoord {x : (Circle × Circle) × unitInterval} {u s : Circle}
    (h : IsPantsCoord x (boundaryCircle 1 2 u, s)) :
    ∃ z w, (x = ((z, w), 0) ∨ x = flip ((z, w), 0)) ∧ turn z = u ∧ w * dir (edge z) = s := by
  obtain ⟨h1, h2⟩ := h
  have h3 : ((1 + point x) / (1 - point x)) ^ 2 = 1 + (u⁻¹ : Circle) / 3 := by
    linear_combination -4 / 3 * (coe_hole_circle u).symm.trans h1
  have h0 : (1 + point x) / (1 - point x) ≠ 0 := fun h0 => by
    have h4 := congrArg norm (eq_neg_of_add_eq_zero_right (h3.symm.trans (by rw [h0]; ring)))
    rw [norm_div, Circle.norm_coe, norm_neg, norm_one] at h4
    norm_num at h4
  have h4 : 1 - point x ≠ 0 := fun h => h0 (by rw [h, div_zero])
  have h5 : ‖1 - point x‖ ^ 2 = 12 * ‖point x‖ := by
    have h6 : 12 * point x = (u⁻¹ : Circle) * (1 - point x) ^ 2 := by
      field_simp at h3
      linear_combination h3
    have h7 := congrArg norm h6
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_ofNat] at h7
    exact h7.symm
  obtain ⟨⟨z, w⟩, t⟩ := x
  rcases (norm_one_sub_point_eq_iff _).1 h5 with h6 | h6
  · obtain rfl : t = 0 := h6
    refine ⟨z, w, Or.inl rfl, ?_, h2.symm⟩
    have h7 := (edge_sq z).symm.trans h3
    refine inv_inj.1 (Circle.ext ?_)
    linear_combination 3 * h7
  · obtain rfl : t = 1 := h6
    have h8 : edge z⁻¹ = -((1 + point ((z, w), 1)) / (1 - point ((z, w), 1))) := by
      have h9 : point ((z⁻¹, 1), 0) = (point ((z, w), 1))⁻¹ := by
        rw [← point_flip, TwistedProduct.flip, unitInterval.symm_one]
        rfl
      have h10 := point_ne_zero ((z, w), 1)
      have h11 := one_sub_ne_zero z⁻¹
      rw [edge, h9, ← neg_div, div_eq_div_iff (by rwa [h9] at h11) h4]
      linear_combination -2 * mul_inv_cancel₀ h10
    refine ⟨z⁻¹, -w, Or.inr ?_, ?_, ?_⟩
    · simp [TwistedProduct.flip]
    · have h7 := edge_sq z⁻¹
      rw [h8, neg_sq, h3] at h7
      refine (inv_inj.1 (Circle.ext ?_)).symm
      linear_combination 3 * h7
    · rw [h8, dir_neg h0, neg_mul_neg]
      exact h2.symm

/-- A map that folds one end of the torus times the interval extends over the double along this
end, as the quotient map of the involution. -/
theorem exists_double {X : Type*} [TopologicalSpace X] {H : (Circle × Circle) × unitInterval → X}
    (hH : Continuous H)
    (hker : ∀ x y, H x = H y ↔ y = x ∨ x.2 = 1 ∧ y = ((x.1.1⁻¹, -x.1.2), x.2)) :
    ∃ P : (Circle × Circle) × unitInterval → X, Continuous P ∧ range P = range H ∧
      (∀ x, P (x, 0) = H (x, 0)) ∧ ∀ x y, P x = P y ↔ y = x ∨ y = TwistedProduct.flip x := by
  let d : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t)
  have hd : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → (d t : ℝ) = 2 * t := fun t ht => by
    rw [coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith [t.2.1])]
  have hf : ∀ x, TwistedProduct.flip (TwistedProduct.flip x) = x := fun x => by
    simp [TwistedProduct.flip]
  have hf2 : ∀ x, ((TwistedProduct.flip x).2 : ℝ) = 1 - x.2 := fun x => rfl
  let S : (Circle × Circle) × unitInterval → X := fun x => H (x.1, d x.2)
  have hSc : Continuous S := by
    refine hH.comp (continuous_fst.prodMk (continuous_projIcc.comp ?_))
    fun_prop
  have hS : ∀ x : (Circle × Circle) × unitInterval, (x.2 : ℝ) = 1 / 2 →
      S x = S (TwistedProduct.flip x) := fun x hx => by
    have h1 : d x.2 = 1 := Subtype.ext (by rw [hd _ hx.le, hx]; norm_num)
    have h2 : TwistedProduct.flip x = ((x.1.1⁻¹, -x.1.2), x.2) :=
      Prod.ext rfl (Subtype.ext (by rw [hf2, hx]; norm_num))
    rw [h2]
    exact (hker _ _).2 (Or.inr ⟨h1, rfl⟩)
  have hSk : ∀ x y : (Circle × Circle) × unitInterval, (x.2 : ℝ) ≤ 1 / 2 → (y.2 : ℝ) ≤ 1 / 2 →
      (S x = S y ↔ y = x ∨ y = TwistedProduct.flip x) := fun x y hx hy => by
    constructor
    · intro h
      rcases (hker _ _).1 h with h | ⟨h, h'⟩
      · refine Or.inl (Prod.ext (congrArg (fun x => x.1) h) (Subtype.ext ?_))
        have h1 := congrArg (fun x : (Circle × Circle) × unitInterval => (x.2 : ℝ)) h
        simp only [hd _ hx, hd _ hy] at h1
        linarith
      · refine Or.inr (Prod.ext (congrArg (fun x => x.1) h') (Subtype.ext ?_))
        have h1 := congrArg (fun x : (Circle × Circle) × unitInterval => (x.2 : ℝ)) h'
        have h2 := congrArg (fun x : unitInterval => (x : ℝ)) h
        simp only [hd _ hx, hd _ hy, Icc.coe_one] at h1 h2
        rw [hf2]
        linarith
    · rintro (rfl | rfl)
      · rfl
      · rw [hf2] at hy
        exact hS x (by linarith)
  let P : (Circle × Circle) × unitInterval → X := fun x =>
    if (x.2 : ℝ) ≤ 1 / 2 then S x else S (TwistedProduct.flip x)
  have hP : ∀ x : (Circle × Circle) × unitInterval, (x.2 : ℝ) ≤ 1 / 2 →
      P x = S x ∧ P (TwistedProduct.flip x) = S x := fun x hx => by
    refine ⟨if_pos hx, ?_⟩
    by_cases h : ((TwistedProduct.flip x).2 : ℝ) ≤ 1 / 2
    · refine (if_pos h).trans (hS x ?_).symm
      rw [hf2] at h
      linarith
    · exact (if_neg h).trans (congrArg S (hf x))
  have hx : ∀ x : (Circle × Circle) × unitInterval, ∃ y : (Circle × Circle) × unitInterval,
      (y.2 : ℝ) ≤ 1 / 2 ∧ (x = y ∨ x = TwistedProduct.flip y) := fun x => by
    rcases le_total (x.2 : ℝ) (1 / 2) with h | h
    · exact ⟨x, h, Or.inl rfl⟩
    · exact ⟨TwistedProduct.flip x, by rw [hf2]; linarith, Or.inr (hf x).symm⟩
  refine ⟨P, ?_, Subset.antisymm ?_ ?_, fun x => ?_, fun x y => ?_⟩
  · have hfc : Continuous TwistedProduct.flip := by
      unfold TwistedProduct.flip
      fun_prop
    exact hSc.if_le (hSc.comp hfc) (by fun_prop) continuous_const hS
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, rfl | rfl⟩ := hx x
    · exact ⟨_, (hP _ hy).1.symm⟩
    · exact ⟨_, (hP _ hy).2.symm⟩
  · rintro _ ⟨⟨p, t⟩, rfl⟩
    have h1 : (t : ℝ) / 2 ≤ 1 / 2 := by linarith [t.2.2]
    refine ⟨(p, ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩), (hP _ h1).1.trans ?_⟩
    refine congrArg (fun t => H (p, t)) (Subtype.ext ((hd _ h1).trans ?_))
    show 2 * ((t : ℝ) / 2) = t
    ring
  · have h1 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    refine (hP (x, 0) h1).1.trans (congrArg (fun t => H (x, t)) (Subtype.ext ((hd _ h1).trans ?_)))
    simp
  · obtain ⟨x', hx', h1⟩ := hx x
    obtain ⟨y', hy', h2⟩ := hx y
    have h3 : P x = S x' := by
      rcases h1 with rfl | rfl
      exacts [(hP _ hx').1, (hP _ hx').2]
    have h4 : P y = S y' := by
      rcases h2 with rfl | rfl
      exacts [(hP _ hy').1, (hP _ hy').2]
    rw [h3, h4, hSk x' y' hx' hy']
    have hi : Involutive TwistedProduct.flip := hf
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · rw [hi.eq_iff, hi.injective.eq_iff, or_comm]
    · rw [hf, or_comm]
    · rw [hi.injective.eq_iff, hi.injective.eq_iff]

/-- The torus times the interval as the product of the annulus and the circle: the end `0` is the
outer torus, with the coordinates of the circle of the hole. -/
def collar (x : (Circle × Circle) × unitInterval) : Ann × Circle :=
  (⟨((2 - 7 / 4 * x.2 : ℝ) : ℂ) * (x.1.2 * dir ((1 - x.2 : ℝ) * edge x.1.1 + (x.2 : ℝ)) : Circle),
    by
      have h0 := x.2.2.1
      have h1 := x.2.2.2
      rw [PantsFilling.mem_ann, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      constructor <;> linarith⟩, turn x.1.1)

/-- The norm of the first coordinate. -/
theorem norm_collar (x : (Circle × Circle) × unitInterval) :
    ‖((collar x).1 : ℂ)‖ = 2 - 7 / 4 * x.2 := by
  have h1 := x.2.2.2
  show ‖((2 - 7 / 4 * x.2 : ℝ) : ℂ) * _‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- The parametrisation is injective. -/
theorem collar_injective : Injective collar := fun x y h => by
  have h1 := congrArg (fun a : Ann × Circle => ‖(a.1 : ℂ)‖) h
  simp only [norm_collar] at h1
  have h2 : x.2 = y.2 := Subtype.ext (by linarith)
  have h3 : x.1.1 = y.1.1 := turn_injective (congrArg Prod.snd h)
  have h4 : ((2 - 7 / 4 * x.2 : ℝ) : ℂ) * _ = ((2 - 7 / 4 * y.2 : ℝ) : ℂ) * _ :=
    congrArg (fun a : Ann × Circle => (a.1 : ℂ)) h
  rw [h2, h3] at h4
  have h5 := y.2.2.2
  have h6 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) h4
  exact Prod.ext (Prod.ext h3 (mul_right_cancel (Circle.ext h6))) h2

/-- The parametrisation is continuous. -/
theorem continuous_collar : Continuous collar := by
  have h1 := continuous_edge
  have h2 : Continuous fun x : (Circle × Circle) × unitInterval =>
      dir ((1 - x.2 : ℝ) * edge x.1.1 + (x.2 : ℝ)) := by
    refine Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun x h => ?_
    have h3 := congrArg Complex.re (show (1 - x.2 : ℝ) * edge x.1.1 + (x.2 : ℝ) = (0 : ℂ) from h)
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h3
    have h4 := re_edge_pos x.1.1
    have h5 := mul_nonneg (sub_nonneg.2 x.2.2.2) h4.le
    have h6 : (x.2 : ℝ) = 0 := by linarith [x.2.2.1]
    rw [h6] at h3
    linarith
  have h3 := continuous_turn
  exact (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)

/-- The involution at the end `1` is a half turn of the annulus with an inversion of the circle. -/
theorem collar_flip {x : (Circle × Circle) × unitInterval} (hx : x.2 = 1) :
    ((collar ((x.1.1⁻¹, -x.1.2), x.2)).1 : ℂ) = -(collar x).1 ∧
      (collar ((x.1.1⁻¹, -x.1.2), x.2)).2 = (collar x).2⁻¹ := by
  refine ⟨?_, turn_inv _⟩
  simp [collar, hx]

/-- The parametrisation is onto. -/
theorem exists_collar {a : Ann × Circle} {z : Circle} (hz : turn z = a.2) :
    ∃ x, collar x = a := by
  obtain ⟨h1, h2⟩ := PantsFilling.mem_ann.1 a.1.2
  have h0 : (a.1 : ℂ) ≠ 0 := AnnulusOuterFilling.ne_zero a.1
  let t : unitInterval := ⟨4 / 7 * (2 - ‖(a.1 : ℂ)‖), by linarith, by linarith⟩
  refine ⟨((z, dir a.1 * (dir ((1 - t : ℝ) * edge z + (t : ℝ)))⁻¹), t),
    Prod.ext (Subtype.ext ?_) hz⟩
  refine Eq.trans ?_ (Jordan.norm_mul_dir h0)
  show ((2 - 7 / 4 * t : ℝ) : ℂ) * (_ : Circle) = _
  rw [inv_mul_cancel_right]
  congr 2
  show 2 - 7 / 4 * (4 / 7 * (2 - ‖(a.1 : ℂ)‖)) = ‖(a.1 : ℂ)‖
  ring

/-- The disc with two fibres of multiplicity two, as the product of the annulus and the circle with
one boundary torus folded, and a solid torus attached along the other one. -/
theorem isSeifertManifold_sphere {X : Type} [TopologicalSpace X] [T2Space X]
    {G : Ann × Circle → X} (hG : Continuous G)
    (hker : ∀ a b, G a = G b ↔ a = b ∨ ‖(a.1 : ℂ)‖ = 1 / 4 ∧ (b.1 : ℂ) = -a.1 ∧ b.2 = a.2⁻¹)
    {g : closedBall (0 : ℂ) 1 × Circle → X} (hg : IsClosedEmbedding g)
    (hcov : range G ∪ range g = univ) (hint : range G ∩ range g = G '' {a | ‖(a.1 : ℂ)‖ = 2})
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = G '' {a | ‖(a.1 : ℂ)‖ = 2}) {r : ℚ}
    (hm : ∀ (u : Circle) (a : Ann × Circle), (a.1 : ℂ) = 2 * (u ^ r.num : Circle) →
      a.2 = u ^ r.den → g (solidTorusMeridian u) = G a) :
    IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] X := by
  obtain ⟨P, hP, hPr, hP0, hPk⟩ := exists_double (H := G ∘ collar) (hG.comp continuous_collar)
    fun x y => by
      have h1 : ‖((collar x).1 : ℂ)‖ = 1 / 4 ↔ x.2 = 1 := by
        rw [norm_collar, ← Icc.coe_eq_one]
        constructor <;> intro h <;> linarith
      rw [comp_apply, comp_apply, hker, collar_injective.eq_iff, eq_comm (a := x), h1]
      refine or_congr_right (and_congr_right fun hx => ?_)
      obtain ⟨h2, h3⟩ := collar_flip hx
      rw [← h2, ← h3, ← Subtype.ext_iff, ← Prod.ext_iff, collar_injective.eq_iff]
  obtain ⟨j, g₀, hj, hj2⟩ := exists_gluing (P := rangeFactorization P) (hP.subtype_mk _)
    rangeFactorization_surjective fun x y => Subtype.ext_iff.trans (hPk x y)
  have key : ∀ u s : Circle, ∃ a : Ann × Circle, (a.1 : ℂ) = 2 * s ∧ a.2 = u ∧
      (j (boundaryCircle 1 2 u, s) : X) = G a ∧ ∃ z, turn z = u := fun u s => by
    obtain ⟨x, hx, hjx⟩ := hj2 (boundaryCircle 1 2 u, s)
    obtain ⟨z, w, hzw, hu, hs⟩ := exists_of_isPantsCoord hx
    refine ⟨collar ((z, w), 0), ?_, hu, ?_, z, hu⟩
    · rw [← hs]
      simp [collar]
    · rw [hjx, ← comp_apply (f := G), ← hP0]
      exact ((hPk _ _).2 hzw).symm
  have hT : (fun x : range P => (x : X)) '' (j '' boundaryTorus 1 2) =
      G '' {a | ‖(a.1 : ℂ)‖ = 2} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨_, s⟩, ⟨u, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨a, ha, -, h, -⟩ := key u s
      refine ⟨a, ?_, h.symm⟩
      rw [mem_ofPred_eq, ha, norm_mul, Circle.norm_coe, Complex.norm_ofNat, mul_one]
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨a', h1, h2, h, -⟩ := key a.2 (dir a.1)
      refine ⟨_, ⟨_, ⟨a.2, rfl⟩, rfl⟩, h.trans (congrArg G (Prod.ext (Subtype.ext ?_) h2))⟩
      have h3 := Jordan.norm_mul_dir (AnnulusOuterFilling.ne_zero a.1)
      rw [show ‖(a.1 : ℂ)‖ = 2 from ha] at h3
      exact h1.trans h3
  have hGr : range P = range G := hPr.trans (Surjective.range_comp (fun a => by
    obtain ⟨-, -, -, -, z, hz⟩ := key a.2 1
    exact exists_collar hz) G)
  have h := (hj.stage (j' := ((↑) : range P → X)) (g' := fun _ : Fin 1 => g)
    (T' := fun _ => boundaryTorus 1 2) (c' := fun _ => slopeCurve (boundaryCircle 1 2) r)
    ⟨(isCompact_range hP).isClosed.isClosedEmbedding_subtypeVal, fun _ => hg,
      fun i k h => (h (Subsingleton.elim i k)).elim, ?_, fun _ => ?_, fun _ => hbd.trans hT.symm,
      fun _ u => ?_⟩ ?_).comp_equiv (finSumFinEquiv (m := 2) (n := 1)).symm
  · have h1 : ∀ k : Fin 3, boundaryTorus 1 k =
        Sum.elim (fun i : Fin 2 => boundaryTorus 1 (i.castLE (by omega)))
          (fun _ : Fin 1 => boundaryTorus 1 2) (finSumFinEquiv.symm k) := fun k => by
      fin_cases k <;> rfl
    have h2 : ∀ k : Fin 3, slopeCurve (boundaryCircle 1 k) (![1 / 2, -1 / 2, r] k) =
        Sum.elim (fun i : Fin 2 => slopeCurve (boundaryCircle 1 (i.castLE (by omega)))
          ([1 / 2, -1 / 2].getD i 0)) (fun _ : Fin 1 => slopeCurve (boundaryCircle 1 2) r)
            (finSumFinEquiv.symm k) := fun k => by
      fin_cases k <;> rfl
    rw [← funext h1, ← funext h2] at h
    exact isSeifertManifold_three_of_gluing (r := ![1 / 2, -1 / 2, r]) h
  · rw [Subtype.range_coe, iUnion_const, hGr, hcov]
  · refine Eq.trans ?_ hT.symm
    rw [Subtype.range_coe, hGr, hint]
  · obtain ⟨a, h1, h2, h, -⟩ := key (u ^ r.den) (u ^ r.num)
    exact (hm u a h1 h2).trans h.symm
  · refine Fin.forall_fin_two.2 ⟨fun _ => Set.disjoint_left.2 ?_, fun _ => Set.disjoint_left.2 ?_⟩
    · rintro ⟨_, s⟩ h ⟨u, rfl⟩
      have h1 := (norm_hole_circle u).2
      rw [show ‖(boundaryCircle 1 2 u : ℂ)‖ = 2 from
        (HoledAnnulus.boundaryTorus_outer 1).le h] at h1
      norm_num at h1
    · rintro ⟨_, s⟩ h ⟨u, rfl⟩
      have h1 := (norm_hole_circle u).1
      rw [show ‖(boundaryCircle 1 2 u : ℂ)‖ = 1 / 4 from
        (HoledAnnulus.boundaryTorus_inner 1).le h] at h1
      norm_num at h1

/-- A closed subset of a compact space can be glued to itself by an involution. -/
theorem exists_selfGluing {V A : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [TopologicalSpace A] [CompactSpace A] {J : A → V} (hJ : Continuous J) (hi : Injective J)
    {σ : A → A} (hσ : Continuous σ) (hσσ : Involutive σ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (f : V → X), IsQuotientMap f ∧
      ∀ y y', f y = f y' ↔ y = y' ∨ ∃ a, y = J a ∧ y' = J (σ a) := by
  let s : Setoid V :=
    { r := fun y y' => y = y' ∨ ∃ a, y = J a ∧ y' = J (σ a)
      iseqv := by
        refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
        · rintro y y' (rfl | ⟨a, rfl, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨σ a, rfl, by rw [hσσ]⟩
        · rintro y y' y'' (rfl | ⟨a, rfl, rfl⟩) h
          · exact h
          · rcases h with rfl | ⟨b, h, rfl⟩
            · exact Or.inr ⟨a, rfl, rfl⟩
            · rw [← hi h, hσσ]
              exact Or.inl rfl }
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  have hk : ∀ y y', Quotient.mk s y = Quotient.mk s y' ↔ y = y' ∨ ∃ a, y = J a ∧ y' = J (σ a) :=
    fun y y' => Quotient.eq
  refine ⟨Quotient s, inferInstance, hq.t2Space_of_isClosed_ker ?_, _, hq, hk⟩
  have h : {p : V × V | Quotient.mk s p.1 = Quotient.mk s p.2} =
      diagonal V ∪ range fun a => (J a, J (σ a)) := by
    ext ⟨y, y'⟩
    rw [mem_ofPred_eq, hk]
    refine or_congr Iff.rfl (exists_congr fun a => ?_)
    rw [Prod.mk.injEq, eq_comm, eq_comm (a := y')]
  rw [h]
  exact isClosed_diagonal.union (isCompact_range (hJ.prodMk (hJ.comp hσ))).isClosed

/-- The annulus with one hole is compact. -/
instance : CompactSpace (holedAnnulus 1) := isCompact_iff_compactSpace.1 (HoledAnnulus.isCompact 1)

/-- The inclusion of the annulus with one hole in the disc with one hole. -/
def cap (z : holedAnnulus 1) : OffAnn :=
  ⟨z, PantsFilling.mem_offAnn.2 ⟨(mem_holedAnnulus_one.1 z.2).1, (mem_holedAnnulus_one.1 z.2).2.2⟩⟩

/-- The solid torus over the disc that closes the inner circle, with the direction of this circle
as a boundary. -/
def core (x : closedBall (0 : ℂ) 1 × Circle) : OffAnn × Circle :=
  (PantsFilling.disc ⟨conj x.1, by
    rw [mem_closedBall_zero_iff, Complex.norm_conj]
    exact mem_closedBall_zero_iff.1 x.1.2⟩, x.2)

/-- The disc with one hole times the circle is obtained from the annulus with one hole times the
circle by filling the inner torus with slope zero. -/
theorem isDehnFillingGluing_core :
    IsDehnFillingGluing (Prod.map cap id) (fun _ : Fin 1 => core) (fun _ => boundaryTorus 1 1)
      (fun _ => slopeCurve (boundaryCircle 1 1) 0) := by
  have hc : ∀ x, (core x).1 = (conj (x.1 : ℂ) / 4 : ℂ) := fun x => rfl
  have hn : ∀ x, ‖((core x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖ / 4 := fun x => by
    rw [hc, norm_div, Complex.norm_conj, Complex.norm_ofNat]
  have hs : ∀ y : OffAnn × Circle, ‖(y.1 : ℂ)‖ ≤ 1 / 4 → ∃ x, core x = y := fun y hy => by
    refine ⟨(⟨conj (4 * (y.1 : ℂ)), ?_⟩, y.2), Prod.ext (Subtype.ext ?_) rfl⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_conj, norm_mul, Complex.norm_ofNat]
      linarith
    · rw [hc, Complex.conj_conj, mul_div_cancel_left₀ _ (by norm_num)]
  have hs' : ∀ y : OffAnn × Circle, 1 / 4 ≤ ‖(y.1 : ℂ)‖ → ∃ x, Prod.map cap id x = y := fun y hy =>
    have h := PantsFilling.mem_offAnn.1 y.1.2
    ⟨(⟨y.1, mem_holedAnnulus_one.2 ⟨h.1, hy, h.2⟩⟩, y.2), rfl⟩
  have h1 : Prod.map cap id '' boundaryTorus 1 1 = {y : OffAnn × Circle | ‖(y.1 : ℂ)‖ = 1 / 4} := by
    rw [HoledAnnulus.boundaryTorus_inner]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := hs' y hy.ge
    exact ⟨x, hy, rfl⟩
  refine ⟨Continuous.isClosedEmbedding ?_ ?_, fun _ => Continuous.isClosedEmbedding ?_ ?_,
    fun i k h => (h (Subsingleton.elim i k)).elim, ?_, fun _ => ?_, fun _ => ?_, fun _ u => ?_⟩
  · exact (continuous_subtype_val.subtype_mk _).prodMap continuous_id
  · exact Injective.prodMap (fun x y h => Subtype.ext (congrArg (fun z : OffAnn => (z : ℂ)) h))
      injective_id
  · unfold core
    exact (PantsFilling.continuous_disc.comp (by fun_prop)).prodMk continuous_snd
  · intro x y h
    have h1 := congrArg (fun y : OffAnn × Circle => (y.1 : ℂ)) h
    simp only [hc] at h1
    refine Prod.ext (Subtype.ext ((starRingEnd ℂ).injective ?_)) (congrArg Prod.snd h :)
    linear_combination 4 * h1
  · refine eq_univ_of_forall fun y => ?_
    rw [iUnion_const]
    exact (le_total ‖(y.1 : ℂ)‖ (1 / 4)).symm.imp (hs' y) (hs y)
  · rw [h1]
    refine Subset.antisymm ?_ fun y hy => ⟨hs' y hy.ge, hs y hy.le⟩
    rintro _ ⟨⟨x, rfl⟩, w, hw⟩
    refine le_antisymm ?_ (mem_holedAnnulus_one.1 x.1.2).2.1
    rw [← hw, hn]
    linarith [mem_closedBall_zero_iff.1 w.1.2]
  · rw [h1]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · rw [mem_preimage, mem_ofPred_eq, hn, show ‖(x.1 : ℂ)‖ = 1 from hx]
    · obtain ⟨x, rfl⟩ := hs y hy.le
      rw [mem_ofPred_eq, hn] at hy
      exact ⟨x, show ‖(x.1 : ℂ)‖ = 1 by linarith, rfl⟩
  · refine Prod.ext (Subtype.ext ?_) (zpow_zero u).symm
    show conj (u : ℂ) / 4 = ((1 / 4 : ℝ) : ℂ) * ((u ^ (0 : ℚ).den)⁻¹ : Circle)
    rw [Rat.den_zero, pow_one, Circle.coe_inv_eq_conj]
    push_cast
    ring

/-- The inverse of a rational number gives the same curve with the coordinates exchanged, up to the
direction. -/
theorem exists_homeomorph_pow {r : ℚ} (hr : r ≠ 0) :
    ∃ ρ : Circle ≃ₜ Circle, ∀ u, ρ u ^ r.num = u ^ r⁻¹.den ∧ ρ u ^ r.den = u ^ r⁻¹.num := by
  rw [Rat.den_inv_of_ne_zero hr, Rat.num_inv]
  rcases lt_or_gt_of_ne (Rat.num_ne_zero.2 hr) with h | h
  · refine ⟨Homeomorph.inv Circle, fun u => ?_⟩
    rw [Int.sign_eq_neg_one_of_neg h, ← zpow_natCast u, Int.natCast_natAbs, abs_of_neg h]
    simp
  · refine ⟨Homeomorph.refl Circle, fun u => ?_⟩
    rw [Int.sign_eq_one_of_pos h, ← zpow_natCast u, Int.natCast_natAbs, abs_of_pos h]
    simp

/-- The annulus with one hole times the circle, filled along the first two boundary tori, with a
crosscap over the circle of the hole. -/
theorem isSeifertManifold_of_crosscap {q : ℚ} {X : Type*} [TopologicalSpace X] {Y : Type}
    [TopologicalSpace Y] {j : holedAnnulus 1 × Circle → Y}
    {g : Fin 1 ⊕ Fin 1 → closedBall (0 : ℂ) 1 × Circle → Y} {f : Y → X}
    (h : IsDehnFillingGluing j g
      (Sum.elim (fun _ => boundaryTorus 1 1) fun _ => boundaryTorus 1 0)
      (Sum.elim (fun _ => slopeCurve (boundaryCircle 1 1) 0) fun _ =>
        slopeCurve (boundaryCircle 1 0) q))
    (hf : IsQuotientMap f)
    (hk : ∀ y y', f y = f y' ↔ y = y' ∨ ∃ p : Circle × Circle,
      y = j (boundaryCircle 1 2 p.1, p.2) ∧ y' = j (boundaryCircle 1 2 (-p.1), p.2⁻¹)) :
    IsSeifertManifold (-1) 0 [q] X := by
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    (finSumFinEquiv (m := 1) (n := 1)).symm.trans (Equiv.sumComm (Fin 1) (Fin 1))
  have h1 : ∀ i : Fin 2, boundaryTorus 1 (i.castLE (by omega)) =
      Sum.elim (fun _ => boundaryTorus 1 1) (fun _ => boundaryTorus 1 0) (e i) := fun i => by
    fin_cases i <;> rfl
  have h2 : ∀ i : Fin 2, slopeCurve (boundaryCircle 1 (i.castLE (by omega))) ([q].getD i 0) =
      Sum.elim (fun _ => slopeCurve (boundaryCircle 1 1) 0)
        (fun _ => slopeCurve (boundaryCircle 1 0) q) (e i) := fun i => by
    fin_cases i <;> rfl
  have h3 := h.comp_equiv e
  rw [← funext h1, ← funext h2] at h3
  have h4 : ∀ x x' : holedAnnulus 1 × Circle, genusGluing (-1) 2 x x' ↔ ∃ p : Circle × Circle,
      x = (boundaryCircle 1 2 p.1, p.2) ∧ x' = (boundaryCircle 1 2 (-p.1), p.2⁻¹) := fun x x' => by
    constructor
    · rintro ⟨i, i', u, t, rfl, h⟩
      rw [if_neg (by norm_num)] at h
      obtain ⟨hi, -, rfl⟩ := h
      obtain rfl : i = 2 := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 i.isLt) hi)
      exact ⟨(u, t), rfl, rfl⟩
    · rintro ⟨p, rfl, rfl⟩
      refine ⟨2, 2, p.1, p.2, rfl, ?_⟩
      rw [if_neg (by norm_num)]
      exact ⟨le_rfl, rfl, rfl⟩
  refine ⟨Y, inferInstance, j, f, ⟨_, h3⟩, hf, fun y y' =>
    (hk y y').trans (or_congr_right ⟨?_, ?_⟩)⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨_, _, (h4 _ _).2 ⟨p, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨x, x', hx, rfl, rfl⟩
    obtain ⟨p, rfl, rfl⟩ := (h4 _ _).1 hx
    exact ⟨p, rfl, rfl⟩

/-- The two fibrations of a model: the solid torus, as a filling of the annulus times the circle
along the outer torus, with the inner torus folded. -/
theorem exists_model {r : ℚ} (hr : r ≠ 0) : ∃ (X : Type) (_ : TopologicalSpace X),
    IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] X ∧ IsSeifertManifold (-1) 0 [r⁻¹] X := by
  obtain ⟨a, c, hac⟩ : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 r.reduced
  let γ : Circle → Ann × Circle := fun t => (⟨2 * (t ^ r.num : Circle), by
    rw [PantsFilling.mem_ann, norm_mul, Circle.norm_coe, Complex.norm_ofNat]
    norm_num⟩, t ^ (r.den : ℤ))
  obtain ⟨j, g, hj⟩ :=
    (AnnulusOuterFilling.isDehnFilling_outer hac γ fun t => ⟨rfl, rfl⟩).exists_gluing
  let J : Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun p =>
    j (⟨(1 / 4 : ℝ) * (p.1⁻¹ : Circle), by
      rw [PantsFilling.mem_ann, norm_mul, Circle.norm_coe, Complex.norm_real]
      norm_num⟩, p.2)
  have hJ : Continuous J := by
    refine hj.1.continuous.comp ((Continuous.subtype_mk ?_ _).prodMk continuous_snd)
    fun_prop
  have hJi : Injective J := fun p q h => by
    have h1 := hj.1.injective h
    have h2 := congrArg (fun a : Ann × Circle => (a.1 : ℂ)) h1
    refine Prod.ext (inv_injective (Circle.ext ?_)) (congrArg Prod.snd h1 :)
    exact mul_left_cancel₀ (by norm_num) h2
  obtain ⟨X, _, _, f, hf, hfk⟩ := exists_selfGluing hJ hJi (σ := fun p => (-p.1, p.2⁻¹))
    (by fun_prop) fun p => by simp
  have hj' := hj
  obtain ⟨hjc, hgc, -, hcov, hint, hbd, hmer⟩ := hj
  refine ⟨X, inferInstance, ?_, ?_⟩
  · have hfg : ∀ x y, f (g 0 x) = f y ↔ g 0 x = y := fun x y => by
      refine (hfk _ _).trans (or_iff_left ?_)
      rintro ⟨p, hp, -⟩
      have h1 : g 0 x ∈ range j ∩ range (g 0) := ⟨⟨_, hp.symm⟩, x, rfl⟩
      rw [hint, hp] at h1
      obtain ⟨b, hb, hb'⟩ := h1
      rw [hjc.injective hb', mem_ofPred_eq, norm_mul, Circle.norm_coe, Complex.norm_real] at hb
      norm_num at hb
    refine isSeifertManifold_sphere (G := f ∘ j) (g := f ∘ g 0) (hf.continuous.comp hjc.continuous)
      (fun a b => ?_) ((hf.continuous.comp (hgc 0).continuous).isClosedEmbedding fun x y h =>
        (hgc 0).injective ((hfg _ _).1 h)) ?_ ?_ ?_ fun u a h1 h2 => ?_
    · refine (hfk _ _).trans (or_congr hjc.injective.eq_iff ⟨?_, ?_⟩)
      · rintro ⟨p, h1, h2⟩
        rw [hjc.injective h1, hjc.injective h2]
        refine ⟨?_, ?_, rfl⟩
        · rw [norm_mul, Circle.norm_coe, Complex.norm_real]
          norm_num
        · simp
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨u, hu⟩ : ∃ u : Circle, (a.1 : ℂ) = (1 / 4 : ℝ) * (u⁻¹ : Circle) :=
          ⟨(dir a.1)⁻¹, by
            rw [inv_inv, ← h1, Jordan.norm_mul_dir (AnnulusOuterFilling.ne_zero a.1)]⟩
        refine ⟨(u, a.2), congrArg j (Prod.ext (Subtype.ext hu) rfl),
          congrArg j (Prod.ext (Subtype.ext (h2.trans ?_)) h3)⟩
        rw [hu]
        simp
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨y, rfl⟩ := hf.surjective x
      rcases hcov.ge (mem_univ y) with ⟨a, rfl⟩ | h
      · exact Or.inl ⟨a, rfl⟩
      · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 h
        exact Or.inr ⟨x, by rw [Subsingleton.elim i 0]; rfl⟩
    · rw [image_comp, ← hint 0]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨a, rfl⟩, x, hx⟩
        exact ⟨j a, ⟨⟨a, rfl⟩, x, (hfg _ _).1 hx⟩, rfl⟩
      · rintro _ ⟨_, ⟨⟨a, rfl⟩, x, hx⟩, rfl⟩
        exact ⟨⟨a, rfl⟩, x, congrArg f hx⟩
    · rw [image_comp, hbd, image_comp]
    · refine congrArg f ((hmer 0 u).trans (congrArg j (Prod.ext (Subtype.ext h1.symm) ?_)))
      exact (zpow_natCast _ _).trans h2.symm
  · let e : OffAnn × Circle ≃ₜ Ann × Circle := slideHomeomorph.prodCongr (Homeomorph.refl Circle)
    have he : ∀ x : holedAnnulus 1 × Circle, ‖(x.1 : ℂ)‖ = 2 →
        ((e (Prod.map cap id x)).1 : ℂ) = x.1 := fun x hx => PantsFilling.slide_of_two_le_norm hx.ge
    obtain ⟨ρ, hρ⟩ := exists_homeomorph_pow hr
    obtain ⟨ρ', hρn, hρb⟩ := exists_homeomorph_disc_of_circle ρ
    have hm : ∀ u, (ρ'.prodCongr (Homeomorph.refl Circle)) (solidTorusMeridian u) =
        solidTorusMeridian (ρ u) := fun u => Prod.ext (hρb u) rfl
    have h1 := (hj'.comp_homeomorph (c' := fun _ u => γ (ρ u))
      (fun _ => ρ'.prodCongr (Homeomorph.refl Circle)) (fun _ x => hρn x.1) fun i u => by
        rw [hm]
        exact hmer i (ρ u)).of_homeomorph e.symm
    have hn : ∀ x ∈ boundaryTorus 1 0, ‖(x.1 : ℂ)‖ = 2 := (HoledAnnulus.boundaryTorus_outer 1).le
    have hT : e.symm '' {a | ‖(a.1 : ℂ)‖ = 2} = Prod.map cap id '' boundaryTorus 1 0 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        have h2 := Jordan.norm_mul_dir (AnnulusOuterFilling.ne_zero a.1)
        rw [show ‖(a.1 : ℂ)‖ = 2 from ha] at h2
        have h3 : (boundaryCircle 1 0 (dir a.1), a.2) ∈ boundaryTorus 1 0 := ⟨_, rfl⟩
        exact ⟨_, h3, (e.symm_apply_eq.2
          (Prod.ext (Subtype.ext ((he _ (hn _ h3)).trans h2)) rfl).symm).symm⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨e (Prod.map cap id x), (congrArg norm (he x (hn x hx))).trans (hn x hx),
          e.symm_apply_apply _⟩
    have hc : ∀ u, e.symm (γ (ρ u)) =
        Prod.map cap id (slopeCurve (boundaryCircle 1 0) r⁻¹ u) := fun u => by
      rw [e.symm_apply_eq]
      refine (Prod.ext (Subtype.ext ((he _ (hn _ ⟨_, rfl⟩)).trans ?_)) ?_).symm
      · show ((2 : ℝ) : ℂ) * (u ^ r⁻¹.den : Circle) = 2 * (ρ u ^ r.num : Circle)
        rw [(hρ u).1, Complex.ofReal_ofNat]
      · exact (hρ u).2.symm.trans (zpow_natCast _ _).symm
    simp only [hT, hc] at h1
    have h2 := isDehnFillingGluing_core.stage (T' := fun _ => boundaryTorus 1 0)
      (c' := fun _ => slopeCurve (boundaryCircle 1 0) r⁻¹) h1 fun _ _ => by
        rw [HoledAnnulus.boundaryTorus_inner]
        refine Set.disjoint_left.2 fun x h h' => ?_
        rw [mem_ofPred_eq, hn x h'] at h
        norm_num at h
    have hJe : ∀ p, J p = j (e (Prod.map cap id (boundaryCircle 1 2 p.1, p.2))) := fun p => by
      refine congrArg j (Prod.ext (Subtype.ext ?_) rfl)
      refine Eq.trans ?_ (PantsFilling.slide_of_norm_le_one (norm_hole_circle p.1).2).symm
      rw [coe_hole_circle, add_sub_cancel_left]
      push_cast
      ring
    exact isSeifertManifold_of_crosscap h2 hf fun y y' => by
      rw [hfk]
      simp only [hJe]
      rfl

/-- The data determine a Seifert manifold up to homeomorphism. -/
theorem iff_nonempty_homeomorph {g : ℤ} {b : ℕ} {r : List ℚ} {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (h : IsSeifertManifold g b r X) :
    IsSeifertManifold g b r Z ↔ Nonempty (X ≃ₜ Z) := by
  obtain ⟨Y, _, j, f, hj, hf, hk⟩ := h
  constructor
  · rintro ⟨Y', _, j', f', hj', hf', hk'⟩
    obtain ⟨e, he⟩ := hj.exists_homeomorph hj'
    refine ⟨hf.homeomorphOfKerEq (hf'.comp e.isQuotientMap) fun y y' => ?_⟩
    rw [comp_apply, comp_apply, hk, hk']
    simp only [e.injective.eq_iff, ← he]
  · rintro ⟨e⟩
    exact ⟨Y, inferInstance, j, e ∘ f, hj, e.isQuotientMap.comp hf, fun y y' =>
      e.injective.eq_iff.trans (hk y y')⟩

/-- **The two fibrations of the prism manifolds.**  The Seifert manifold over the sphere with the
slopes `1/2`, `-1/2` and `r` is the Seifert manifold over the projective plane with the slope
`1/r`. -/
theorem isSeifertManifold_iff {r : ℚ} (hr : r ≠ 0) (X : Type*) [TopologicalSpace X] :
    IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] X ↔ IsSeifertManifold (-1) 0 [r⁻¹] X := by
  obtain ⟨Z, _, h1, h2⟩ := exists_model hr
  rw [iff_nonempty_homeomorph h1, iff_nonempty_homeomorph h2]

end FurtherTheory.CrosscapFilling
