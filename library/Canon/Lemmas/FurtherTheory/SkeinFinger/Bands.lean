/-
A ring with a finger crossing a second ring, and the bands of the two pictures after the crossing.
-/
import Canon.Lemmas.FurtherTheory.SkeinFinger.Profile
import Canon.Lemmas.Skein.Kink.Chart

/-!
# The bands of a crossing made by a finger

In the source of the polar covering `FurtherTheory.SkeinFinger.polar`, whose deck translations are
the multiples of `(0, 96, 0)`, two bands wind once: a vertical band about `x = 0` and a ring
`16 ≤ x ≤ 24` sending out a finger over it.  The turned band replaces the crossing by the picture
of the `0`-smoothing, and its mirror image by that of the `∞`-smoothing; each winds once.

## Main results

* `FurtherTheory.SkeinFinger.isBandFamilyMod_crossingBands`, `isBandFamilyMod_zeroBands`,
  `isBandFamilyMod_inftyBands`: the three families are families of bands modulo the lattice.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.SkeinFinger

open Skein (smoothAbs hill contDiff_hill hillWave contDiff_hillWave one_le_smoothAbs
  abs_le_smoothAbs smoothAbs_eq_abs_of_le smoothAbs_le IsBandFamilyMod)

/-! ### The covering -/

/-- The linear map `(x, y, z) ↦ (x + y, y - x, z)`. -/
def tilt : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  (Matrix.toLpLin 2 2 (!![1, 1, 0; -1, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ))
    |>.toContinuousLinearMap

/-- The coordinates of a tilted point. -/
theorem tilt_apply (p : EuclideanSpace ℝ (Fin 3)) :
    tilt p 0 = p 0 + p 1 ∧ tilt p 1 = p 1 - p 0 ∧ tilt p 2 = p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [tilt, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The tilt has determinant `2`. -/
theorem det_tilt : tilt.det = 2 := by
  rw [ContinuousLinearMap.det, tilt, LinearMap.coe_toContinuousLinearMap,
    Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
  norm_num [Matrix.cons_val_two]

/-- The covering: the point `(x, y, z)` goes to radius `exp (π x / 48)`, angle `π y / 48` and
height `z`. -/
def polar (p : EuclideanSpace ℝ (Fin 3)) : (EuclideanSpace ℝ (Fin 3)) :=
  Skein.Kink.cover (tilt p)

/-- The covering keeps the height. -/
theorem polar_apply_two (p : EuclideanSpace ℝ (Fin 3)) : polar p 2 = p 2 := by
  rw [polar, Skein.Kink.cover_apply_two, (tilt_apply p).2.2]

/-- The deck translations of the covering. -/
def turnLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
  AddSubgroup.zmultiples !₂[0, 96, 0]

/-- The deck translations are the integer multiples of `(0, 96, 0)`. -/
theorem mem_turnLattice_iff (γ : EuclideanSpace ℝ (Fin 3)) :
    γ ∈ turnLattice ↔ ∃ k : ℤ, γ 0 = 0 ∧ γ 1 = 96 * k ∧ γ 2 = 0 := by
  rw [turnLattice, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp, by simp [mul_comm], by simp⟩
  · rintro ⟨k, h0, h1, h2⟩
    refine ⟨k, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1, mul_comm]
    · simp [h2]

/-- The covering is smooth. -/
theorem contDiff_polar : ContDiff ℝ ∞ polar :=
  Skein.Kink.contDiff_cover.comp tilt.contDiff

/-- The covering has positive Jacobian. -/
theorem det_fderiv_polar_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < (fderiv ℝ polar p).det := by
  have h : HasFDerivAt polar ((fderiv ℝ Skein.Kink.cover (tilt p)).comp tilt) p :=
    (Skein.Kink.contDiff_cover.differentiable (by simp) _).hasFDerivAt.comp p tilt.hasFDerivAt
  have hc := Skein.Kink.det_fderiv_cover_pos (tilt p)
  have ht : 0 < tilt.det := by rw [det_tilt]; norm_num
  rw [h.fderiv]
  show 0 < LinearMap.det ((fderiv ℝ Skein.Kink.cover (tilt p) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
    (tilt : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
  rw [LinearMap.det_comp]
  exact mul_pos hc ht

/-- The covering preserves the orientation. -/
theorem preserves_polar :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) polar :=
  fun p => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_polar_pos p)

/-- The covering is a lattice covering with the translations by `turnLattice`. -/
theorem isLatticeCover_polar :
    Skein.IsLatticeCover (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) polar turnLattice := by
  refine ⟨contDiff_polar.contMDiff, fun p => ?_, fun p => BoundarylessManifold.isInteriorPoint,
    fun p q => ?_⟩
  · rw [mfderiv_eq_fderiv]
    let A := LinearMap.equivOfDetNeZero
      (fderiv ℝ polar p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (det_fderiv_polar_pos p).ne'
    intro a b hab
    exact A.injective hab
  · rw [polar, polar, Skein.Kink.cover_eq_iff, ← map_sub, Skein.Kink.mem_lattice_iff,
      mem_turnLattice_iff]
    obtain ⟨e0, e1, e2⟩ := tilt_apply (p - q)
    rw [e0, e1, e2]
    constructor <;> rintro ⟨k, h0, h1, h2⟩ <;>
      exact ⟨k, by linarith, by linarith, by linarith⟩

/-- A nonzero translation moves some coordinate by more than `6`. -/
theorem polar_lattice_coord_lt (γ : EuclideanSpace ℝ (Fin 3)) (hγ : γ ∈ turnLattice) (h0 : γ ≠ 0) :
    ∃ k, 6 * (1 : ℝ) < |γ k| := by
  obtain ⟨k, h₀, h₁, h₂⟩ := (mem_turnLattice_iff γ).1 hγ
  have hk : k ≠ 0 := by
    rintro rfl
    apply h0
    ext i
    fin_cases i <;> simp_all
  refine ⟨1, ?_⟩
  have : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  rw [h₁, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 96)]
  linarith

/-! ### The planar bands -/

/-- The parametrisation of the finger domain. -/
def domainPoint (q : ℝ × ℝ) : ℝ × ℝ :=
  (96 * q.1, lower (96 * q.1) + (q.2 + 1) / 2 * (24 - lower (96 * q.1)))

/-- The parametrisation lands in the finger domain. -/
theorem lower_le_domainPoint {q : ℝ × ℝ} (h : |q.2| ≤ 1) :
    lower (domainPoint q).1 ≤ (domainPoint q).2 ∧ (domainPoint q).2 ≤ 24 := by
  have hl := lower_le (96 * q.1)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [domainPoint]
  constructor <;> nlinarith

/-- The parametrisation reaches every point of the finger domain. -/
theorem exists_domainPoint_eq {X v : ℝ} (h : lower X ≤ v) (h' : v ≤ 24) :
    ∃ q : ℝ × ℝ, |q.2| ≤ 1 ∧ domainPoint q = (X, v) := by
  have hl : 0 < 24 - lower X := by linarith [lower_le X]
  refine ⟨(X / 96, 2 * (v - lower X) / (24 - lower X) - 1), ?_, ?_⟩
  · have h0 : 0 ≤ 2 * (v - lower X) / (24 - lower X) := by
      apply div_nonneg <;> linarith
    have h2 : 2 * (v - lower X) / (24 - lower X) ≤ 2 := by
      rw [div_le_iff₀ hl]; linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [domainPoint, mul_div_cancel₀ X (by norm_num : (96 : ℝ) ≠ 0)]
    refine Prod.ext rfl ?_
    show lower X + _ = v
    field_simp
    ring

/-- The point of the plane of a point of the finger domain. -/
def layout (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, fingerY p.1 p.2)

/-- The ring with its finger in the plane. -/
def fingerPlane (q : ℝ × ℝ) : ℝ × ℝ :=
  layout (domainPoint q)

/-- The turned band in the plane. -/
def turnedPlane (q : ℝ × ℝ) : ℝ × ℝ :=
  shift (fingerPlane q)

/-- The mirror image of the turned band in the plane. -/
def mirroredPlane (q : ℝ × ℝ) : ℝ × ℝ :=
  ((turnedPlane q).1, -(turnedPlane q).2)

/-- The layout is smooth. -/
theorem contDiff_layout : ContDiff ℝ ∞ layout :=
  contDiff_snd.prodMk (contDiff_fst.sub ((contDiff_const.sub
    (contDiff_scale.comp contDiff_snd)).mul (contDiff_offset.comp contDiff_fst)))

/-- The parametrisation of the domain is smooth. -/
theorem contDiff_domainPoint : ContDiff ℝ ∞ domainPoint := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => lower (96 * q.1) :=
    contDiff_lower.comp (contDiff_const.mul contDiff_fst)
  exact (contDiff_const.mul contDiff_fst).prodMk
    (h.add (((contDiff_snd.add contDiff_const).div_const 2).mul (contDiff_const.sub h)))

/-- The ring with its finger is smooth. -/
theorem contDiff_fingerPlane : ContDiff ℝ ∞ fingerPlane :=
  contDiff_layout.comp contDiff_domainPoint

/-- The turned band is smooth. -/
theorem contDiff_turnedPlane : ContDiff ℝ ∞ turnedPlane :=
  contDiff_shift.comp contDiff_fingerPlane

/-- The mirrored band is smooth. -/
theorem contDiff_mirroredPlane : ContDiff ℝ ∞ mirroredPlane :=
  (contDiff_fst.comp contDiff_turnedPlane).prodMk (contDiff_snd.comp contDiff_turnedPlane).neg

/-- One turn of the ring raises it by one period. -/
theorem fingerPlane_add_one (τ t : ℝ) :
    fingerPlane (τ + 1, t) = fingerPlane (τ, t) + (0, 96) := by
  have e : 96 * (τ + 1) = 96 * τ + 96 * ((1 : ℤ) : ℝ) := by push_cast; ring
  simp only [fingerPlane, domainPoint, layout, e, lower_add, fingerY_add]
  refine Prod.ext ?_ ?_ <;> simp

/-- One turn of the turned band raises it by one period. -/
theorem turnedPlane_add_one (τ t : ℝ) :
    turnedPlane (τ + 1, t) = turnedPlane (τ, t) + (0, 96) := by
  have h := shift_add (fingerPlane (τ, t)) 1
  rw [Int.cast_one, mul_one] at h
  rw [turnedPlane, turnedPlane, fingerPlane_add_one, h]

/-- The layout is injective on the domain modulo the period. -/
theorem layout_mod {X v X' v' : ℝ} {k : ℤ} (h : lower X ≤ v) (h' : lower X' ≤ v')
    (he : layout (X, v) = layout (X', v') + (0, 96 * (k : ℝ))) :
    v = v' ∧ X = X' + 96 * k := by
  simp only [layout, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at he
  obtain ⟨rfl, hY⟩ := he
  refine ⟨rfl, ?_⟩
  rw [← fingerY_add] at hY
  rw [← lower_add X' k] at h'
  generalize X' + 96 * (k : ℝ) = Z at hY h'
  rcases le_or_gt 15 v with hv | hv
  · rwa [fingerY_of_le hv, fingerY_of_le hv] at hY
  · obtain ⟨m, -, e, ha, -⟩ := exists_window h hv
    obtain ⟨n, -, e', ha', -⟩ := exists_window h' hv
    rw [e, e'] at hY
    rw [abs_lt] at ha ha'
    have h1 : ((m - n : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h2 : -1 < ((m - n : ℤ) : ℝ) := by push_cast; linarith
    have hmn : m - n = 0 := by
      have h1' : m - n < 1 := by exact_mod_cast h1
      have h2' : -1 < m - n := by exact_mod_cast h2
      omega
    obtain rfl : m = n := by omega
    have := mul_left_cancel₀ (scale_pos v).ne' (add_left_cancel hY)
    linarith

/-- The ring with its finger is injective modulo the period. -/
theorem fingerPlane_mod {τ t τ' t' : ℝ} {k : ℤ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (he : fingerPlane (τ, t) = fingerPlane (τ', t') + (0, 96 * (k : ℝ))) :
    t = t' ∧ τ = τ' + k := by
  obtain ⟨hv, hX⟩ := layout_mod (X := (domainPoint (τ, t)).1) (v := (domainPoint (τ, t)).2)
    (X' := (domainPoint (τ', t')).1) (v' := (domainPoint (τ', t')).2) (k := k)
    (lower_le_domainPoint ht).1 (lower_le_domainPoint ht').1 he
  simp only [domainPoint] at hv hX
  refine ⟨?_, by linarith⟩
  rw [hX, lower_add] at hv
  have hl : (24 - lower (96 * τ')) ≠ 0 := by linarith [lower_le (96 * τ')]
  have : (t + 1) / 2 = (t' + 1) / 2 := mul_right_cancel₀ hl (by linarith)
  linarith

/-! ### The middle piece of the turned band -/

/-- The picture of the `0`-smoothing in the plane. -/
def ZeroPicture (x y : ℝ) : Prop :=
  |(|y - x|) - smoothAbs (x + y)| ≤ 1 / 2

/-- Bounds on the coordinate along the turned finger over the middle piece. -/
theorem along_mem {v a : ℝ} (hv : |v| < 4) (ha : |a| ≤ 1 / 4) :
    -101 < along (v, a) ∧ along (v, a) < 5 ∧ along (v, a) - a ≤ v ∧
      v ≤ along (v, a) + 96 - a := by
  obtain ⟨v1, v2⟩ := abs_lt.1 hv
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  have h0 : 0 ≤ drop v := smoothTransition.nonneg _
  have h1 : drop v ≤ 1 := smoothTransition.le_one _
  simp only [along]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The middle piece of the finger is turned into the middle slab, into the picture of the
`0`-smoothing there or one period below. -/
theorem turn_slab {v a : ℝ} (hv : |v| < 4) (ha : |a| ≤ 1 / 4) :
    |(turn (v, a)).1| < 4 ∧ ∃ j : ℤ, |(turn (v, a)).2 - 96 * j| ≤ 64 ∧
      ZeroPicture (turn (v, a)).1 ((turn (v, a)).2 - 96 * j) := by
  obtain ⟨hU1, hU2, hUv, hUv'⟩ := along_mem hv ha
  obtain ⟨v1, v2⟩ := abs_lt.1 hv
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  simp only [turn, ZeroPicture]
  generalize along (v, a) = U at hU1 hU2 hUv hUv' ⊢
  rcases le_or_gt (-48) U with h | h
  · rw [fold_of_le (by linarith)]
    have s1 := one_le_smoothAbs U
    have s3 := smoothAbs_le U
    obtain ⟨s2, s2'⟩ := abs_le.1 (abs_le_smoothAbs U)
    have s4 : U ≤ 3 / 2 ∨ smoothAbs U = U := by
      rcases le_or_gt U (3 / 2) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ((smoothAbs_eq_abs_of_le (by rw [le_abs]; left; linarith)).trans
          (abs_of_nonneg (by linarith)))
    refine ⟨abs_lt.2 ⟨by linarith, ?_⟩, 0, ?_, ?_⟩
    · rcases s4 with h' | h'
      · rcases abs_choice U with e | e <;> rw [e] at s3 <;> linarith
      · linarith
    · rw [abs_le]
      push_cast
      rcases abs_choice U with e | e <;> rw [e] at s3 <;> constructor <;> linarith
    · push_cast
      rw [show (U + (-smoothAbs U + 2 * a)) / 2 - 96 * 0 - (U - (-smoothAbs U + 2 * a)) / 2 =
          -smoothAbs U + 2 * a by ring,
        show (U - (-smoothAbs U + 2 * a)) / 2 + ((U + (-smoothAbs U + 2 * a)) / 2 - 96 * 0) = U by
          ring,
        abs_of_nonpos (by linarith : -smoothAbs U + 2 * a ≤ 0)]
      rw [show -(-smoothAbs U + 2 * a) - smoothAbs U = -(2 * a) by ring, abs_neg, abs_le]
      constructor <;> linarith
  · rw [fold_of_ge (by linarith)]
    have s1 := one_le_smoothAbs (U + 96)
    have s3 := smoothAbs_le (U + 96)
    obtain ⟨s2, s2'⟩ := abs_le.1 (abs_le_smoothAbs (U + 96))
    have s4 : -3 / 2 ≤ U + 96 ∨ smoothAbs (U + 96) = -(U + 96) := by
      rcases le_or_gt (-3 / 2) (U + 96) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ((smoothAbs_eq_abs_of_le (by rw [le_abs]; right; linarith)).trans
          (abs_of_nonpos (by linarith)))
    refine ⟨abs_lt.2 ⟨?_, by linarith⟩, -1, ?_, ?_⟩
    · rcases s4 with h' | h'
      · rcases abs_choice (U + 96) with e | e <;> rw [e] at s3 <;> linarith
      · linarith
    · rw [abs_le]
      push_cast
      rcases abs_choice (U + 96) with e | e <;> rw [e] at s3 <;> constructor <;> linarith
    · push_cast
      rw [show (U + (smoothAbs (U + 96) - 96 + 2 * a)) / 2 - 96 * -1 -
          (U - (smoothAbs (U + 96) - 96 + 2 * a)) / 2 = smoothAbs (U + 96) + 2 * a by ring,
        show (U - (smoothAbs (U + 96) - 96 + 2 * a)) / 2 +
          ((U + (smoothAbs (U + 96) - 96 + 2 * a)) / 2 - 96 * -1) = U + 96 by ring,
        abs_of_nonneg (by linarith : 0 ≤ smoothAbs (U + 96) + 2 * a)]
      rw [add_sub_cancel_left, abs_le]
      constructor <;> linarith

/-- Every point of the picture of the `0`-smoothing in the middle slab is reached. -/
theorem exists_turn_eq {x y : ℝ} (hx : |x| < 4) (hy : |y| ≤ 64) (h : ZeroPicture x y) :
    ∃ (v a : ℝ) (j : ℤ), |v| < 4 ∧ |a| ≤ 1 / 4 ∧ turn (v, a) = (x, y + 96 * j) := by
  obtain ⟨x1, x2⟩ := abs_lt.1 hx
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have key : ∀ (U a : ℝ), |a| ≤ 1 / 4 → -100 < U - a → U - a < 4 →
      ∃ v, |v| < 4 ∧ along (v, a) = U := by
    intro U a _ hlo hhi
    have hc : Continuous fun v : ℝ => along (v, a) :=
      contDiff_along.continuous.comp (continuous_id.prodMk continuous_const)
    have e1 : along (-4, a) = -100 + a := by
      simp only [along, drop, smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ (3 - -4) / 6)]
      ring
    have e2 : along (4, a) = 4 + a := by
      simp only [along, drop, smoothTransition.zero_of_nonpos (by norm_num : ((3:ℝ) - 4) / 6 ≤ 0)]
      ring
    obtain ⟨v, hv, hvU⟩ := intermediate_value_Ioo (by norm_num : (-4 : ℝ) ≤ 4) hc.continuousOn
      (show U ∈ Ioo (along (-4, a)) (along (4, a)) by rw [e1, e2]; constructor <;> linarith)
    exact ⟨v, abs_lt.2 hv, hvU⟩
  have s1 := one_le_smoothAbs (x + y)
  rcases le_or_gt (y - x) 0 with hV | hV
  · rw [abs_of_nonpos hV] at h1 h2
    have ha : |(y - x + smoothAbs (x + y)) / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨v, hv, hU⟩ := key (x + y) _ ha (by linarith) (by
      rcases le_or_gt (x + y) (3 / 2) with h' | h'
      · linarith
      · rw [smoothAbs_eq_abs_of_le (by rw [le_abs]; left; linarith),
          abs_of_nonneg (by linarith)]
        linarith)
    refine ⟨v, _, 0, hv, ha, ?_⟩
    simp only [turn, hU, fold_of_le (by linarith : -92 ≤ x + y)]
    refine Prod.ext ?_ ?_ <;> push_cast <;> ring
  · rw [abs_of_pos hV] at h1 h2
    have ha : |(y - x - smoothAbs (x + y)) / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨v, hv, hU⟩ := key (x + y - 96) _ ha (by
      rcases le_or_gt (-3 / 2) (x + y) with h' | h'
      · linarith
      · rw [smoothAbs_eq_abs_of_le (by rw [le_abs]; right; linarith),
          abs_of_nonpos (by linarith)]
        linarith) (by linarith)
    refine ⟨v, _, -1, hv, ha, ?_⟩
    simp only [turn, hU, fold_of_ge (by linarith : x + y - 96 ≤ -4), sub_add_cancel]
    refine Prod.ext ?_ ?_ <;> push_cast <;> ring

/-- Two points of the middle piece are never one period apart after turning. -/
theorem turn_ne_add {v a v' a' : ℝ} (hv : |v| < 4) (hv' : |v'| < 4) (ha : |a| ≤ 1 / 4)
    (ha' : |a'| ≤ 1 / 4) : turn (v, a) ≠ turn (v', a') + (0, 96) := by
  intro h
  have h' := congrArg unturn h
  rw [unturn_turn] at h'
  have hq := unturn_turn (v', a')
  simp only [unturn, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at h' hq
  obtain ⟨e1, e2⟩ := h'
  obtain ⟨q1, q2⟩ := hq
  rw [show (turn (v', a')).1 + ((turn (v', a')).2 + 96) = along (v', a') + 96 by linarith] at e1 e2
  obtain ⟨hU1, hU2, -, -⟩ := along_mem hv ha
  obtain ⟨hW1, hW2, -, -⟩ := along_mem hv' ha'
  rw [q1] at q2
  rw [fold_of_le (U := along (v', a') + 96) (by linarith)] at e2
  rw [fold_of_ge (U := along (v', a')) (by linarith)] at q2
  have s1 := one_le_smoothAbs (along (v', a') + 96)
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 ha'
  linarith

/-- Modulo the period the turned middle piece has no double point. -/
theorem turn_slab_mod {v a v' a' : ℝ} {i : ℤ} (hv : |v| < 4) (hv' : |v'| < 4) (ha : |a| ≤ 1 / 4)
    (ha' : |a'| ≤ 1 / 4) (h : turn (v, a) = turn (v', a') + (0, 96 * (i : ℝ))) : i = 0 := by
  have h' := congrArg (fun q : ℝ × ℝ => q.1 + q.2) h
  have hp := congrArg Prod.fst (unturn_turn (v, a))
  have hq := congrArg Prod.fst (unturn_turn (v', a'))
  simp only [unturn, Prod.fst_add, Prod.snd_add, add_zero] at h' hp hq
  obtain ⟨hU1, hU2, -, -⟩ := along_mem hv ha
  obtain ⟨hW1, hW2, -, -⟩ := along_mem hv' ha'
  have h1 : ((i : ℤ) : ℝ) < 2 := by linarith
  have h2 : -2 < ((i : ℤ) : ℝ) := by linarith
  have h1' : i < 2 := by exact_mod_cast h1
  have h2' : -2 < i := by exact_mod_cast h2
  obtain rfl | rfl | rfl : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  · refine absurd ?_ (turn_ne_add hv' hv ha' ha)
    rw [h]
    refine Prod.ext ?_ ?_ <;> simp
  · rfl
  · refine absurd ?_ (turn_ne_add hv hv' ha ha')
    simpa using h

/-- A point of the finger domain below height `4` lies in a window. -/
theorem exists_window_four {X v : ℝ} (h : lower X ≤ v) (hv : v < 4) :
    ∃ (m : ℤ) (a : ℝ), |a| ≤ 1 / 4 ∧ fingerY X v = 96 * m + a ∧
      shift (v, fingerY X v) = turn (v, a) + (0, 96 * (m : ℝ)) := by
  obtain ⟨m, -, e, -, h13⟩ := exists_window h (by linarith)
  have ha := h13 (by linarith)
  refine ⟨m, _, ha, e, ?_⟩
  rw [e, shift_window (m := m) (by rw [add_sub_cancel_left]; linarith), add_sub_cancel_left]

/-- The three ranges of the finger. -/
theorem shift_layout_cases {X v : ℝ} (h : lower X ≤ v) :
    (4 ≤ v ∧ shift (layout (X, v)) = layout (X, v)) ∨
      (v ≤ -4 ∧ shift (layout (X, v)) = layout (X, v) + (0, 96 * ((-1 : ℤ) : ℝ))) ∨
      (|v| < 4 ∧ |(shift (layout (X, v))).1| < 4) := by
  rcases le_or_gt 4 v with hv | hv
  · exact Or.inl ⟨hv, shift_of_ge (by linarith)⟩
  rcases le_or_gt v (-4) with hv' | hv'
  · refine Or.inr (Or.inl ⟨hv', ?_⟩)
    show shift (v, fingerY X v) = _
    rw [shift_of_le (by linarith)]
    refine Prod.ext ?_ ?_ <;> simp [layout]
    ring
  · refine Or.inr (Or.inr ⟨abs_lt.2 ⟨hv', hv⟩, ?_⟩)
    obtain ⟨m, a, ha, -, e⟩ := exists_window_four h hv
    show |(shift (v, fingerY X v)).1| < 4
    rw [e, Prod.fst_add, add_zero]
    exact (turn_slab (abs_lt.2 ⟨hv', hv⟩) ha).1

/-- The turned band is injective on the domain modulo the period. -/
theorem shift_layout_mod {X v X' v' : ℝ} {k : ℤ} (h : lower X ≤ v) (h' : lower X' ≤ v')
    (he : shift (layout (X, v)) = shift (layout (X', v')) + (0, 96 * (k : ℝ))) :
    v = v' ∧ X = X' + 96 * k := by
  have hx : (shift (layout (X, v))).1 = (shift (layout (X', v'))).1 := by
    rw [he, Prod.fst_add, add_zero]
  have he1 : ∀ (p : ℝ × ℝ) (y : ℝ), (p + (0, y)).1 = p.1 := fun p y => add_zero _
  rcases shift_layout_cases h with ⟨hv, e⟩ | ⟨hv, e⟩ | ⟨hv, hs⟩ <;>
    rcases shift_layout_cases h' with ⟨hv', e'⟩ | ⟨hv', e'⟩ | ⟨hv', hs'⟩
  · rw [e, e'] at he
    exact layout_mod h h' he
  · rw [e, e', he1] at hx
    have : v = v' := hx
    linarith
  · rw [e] at hx
    have : v < 4 := (congrArg (· < 4) hx).mpr (abs_lt.1 hs').2
    linarith
  · rw [e, e', he1] at hx
    have : v = v' := hx
    linarith
  · rw [e, e'] at he
    refine layout_mod h h' ?_
    rwa [add_right_comm, add_left_inj] at he
  · rw [e, he1] at hx
    have : -4 < v := (congrArg (-4 < ·) hx).mpr (abs_lt.1 hs').1
    linarith
  · rw [e'] at hx
    have : v' < 4 := (congrArg (· < 4) hx).mp (abs_lt.1 hs).2
    linarith
  · rw [e', he1] at hx
    have : -4 < v' := (congrArg (-4 < ·) hx).mp (abs_lt.1 hs).1
    linarith
  · obtain ⟨m, a, ha, eY, es⟩ := exists_window_four h (abs_lt.1 hv).2
    obtain ⟨n, a', ha', eY', es'⟩ := exists_window_four h' (abs_lt.1 hv').2
    simp only [layout] at he
    rw [es, es'] at he
    have he' : turn (v, a) = turn (v', a') + (0, 96 * ((n + k - m : ℤ) : ℝ)) := by
      rw [Prod.ext_iff] at he ⊢
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at he ⊢
      push_cast
      exact ⟨he.1, by linarith [he.2]⟩
    have hi := turn_slab_mod hv hv' ha ha' he'
    obtain rfl : m = n + k := by omega
    rw [hi, Int.cast_zero, mul_zero, ← Prod.zero_eq_mk, add_zero] at he'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (injective_turn he')
    refine layout_mod h h' ?_
    simp only [layout, eY, eY']
    push_cast
    refine Prod.ext ?_ ?_ <;> simp
    ring

/-- The turned band is injective modulo the period. -/
theorem turnedPlane_mod {τ t τ' t' : ℝ} {k : ℤ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (he : turnedPlane (τ, t) = turnedPlane (τ', t') + (0, 96 * (k : ℝ))) :
    t = t' ∧ τ = τ' + k := by
  obtain ⟨hv, hX⟩ := shift_layout_mod (X := (domainPoint (τ, t)).1)
    (v := (domainPoint (τ, t)).2)
    (X' := (domainPoint (τ', t')).1) (v' := (domainPoint (τ', t')).2) (k := k)
    (lower_le_domainPoint ht).1 (lower_le_domainPoint ht').1 he
  refine fingerPlane_mod ht ht' ?_
  show layout ((domainPoint (τ, t)).1, (domainPoint (τ, t)).2) = _
  rw [hv, hX]
  simp only [fingerPlane, layout, fingerY_add]
  refine Prod.ext ?_ ?_ <;> simp

/-! ### The differentials -/

/-- The ring with its finger is immersed. -/
theorem injective_fderiv_fingerPlane {τ t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ fingerPlane (τ, t)) := by
  have hl := lower_le_domainPoint (q := (τ, t)) ht
  have hL : Function.Injective (fderiv ℝ layout (domainPoint (τ, t))) := by
    generalize domainPoint (τ, t) = p at hl
    obtain ⟨X, v⟩ := p
    have hd : DifferentiableAt ℝ offset X := contDiff_offset.differentiable (by simp) _
    have hsd : DifferentiableAt ℝ scale v := contDiff_scale.differentiable (by simp) _
    have hA : HasDerivAt (fun x => layout (x, v))
        ((0 : ℝ), 1 - (1 - scale v) * deriv offset X) X :=
      (hasDerivAt_const X v).prodMk ((hasDerivAt_id X).sub (hd.hasDerivAt.const_mul (1 - scale v)))
    have hB : HasDerivAt (fun w => layout (X, w))
        ((1 : ℝ), -(-deriv scale v * offset X)) v :=
      (hasDerivAt_id v).prodMk (((hsd.hasDerivAt.const_sub 1).mul_const (offset X)).const_sub X)
    refine injective_fderiv_of_partials (contDiff_layout.differentiable (by simp) _) hA hB ?_
    have hpos : 0 < 1 - (1 - scale v) * deriv offset X := by
      rcases le_or_gt 15 v with hv | hv
      · rw [scale_eq_one hv]; norm_num
      · obtain ⟨m, hm, -⟩ := exists_window hl.1 hv
        have hev : offset =ᶠ[𝓝 X] fun x => x - 96 * (m : ℝ) := by
          have hc : ContinuousAt (fun x : ℝ => |x - 96 * (m : ℝ)|) X := by fun_prop
          filter_upwards [hc.eventually_lt continuousAt_const hm] with x hx
          exact offset_eq hx.le
        rw [hev.deriv_eq, deriv_sub_const, deriv_id'']
        linarith [scale_pos v]
    simp only
    intro h
    linarith
  have hD : Function.Injective (fderiv ℝ domainPoint (τ, t)) := by
    have hd : DifferentiableAt ℝ lower (96 * τ) := contDiff_lower.differentiable (by simp) _
    have h96 : HasDerivAt (fun s : ℝ => 96 * s) 96 τ := by
      simpa using (hasDerivAt_id τ).const_mul (96 : ℝ)
    have hlow := hd.hasDerivAt.comp τ h96
    refine injective_fderiv_of_partials (contDiff_domainPoint.differentiable (by simp) _)
      (h96.prodMk (hlow.add ((hlow.const_sub 24).const_mul ((t + 1) / 2))))
      ((hasDerivAt_const t (96 * τ)).prodMk (((((hasDerivAt_id t).add_const 1).div_const
        2).mul_const (24 - lower (96 * τ))).const_add (lower (96 * τ)))) ?_
    simp only
    intro h
    linarith [lower_le (96 * τ)]
  have e : fderiv ℝ fingerPlane (τ, t) =
      (fderiv ℝ layout (domainPoint (τ, t))).comp (fderiv ℝ domainPoint (τ, t)) :=
    fderiv_comp _ (contDiff_layout.differentiable (by simp) _)
      (contDiff_domainPoint.differentiable (by simp) _)
  rw [e]
  exact hL.comp hD

/-- The turned band is immersed. -/
theorem injective_fderiv_turnedPlane {τ t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ turnedPlane (τ, t)) := by
  have e : fderiv ℝ turnedPlane (τ, t) =
      (fderiv ℝ shift (fingerPlane (τ, t))).comp (fderiv ℝ fingerPlane (τ, t)) :=
    fderiv_comp _ (contDiff_shift.differentiable (by simp) _)
      (contDiff_fingerPlane.differentiable (by simp) _)
  rw [e]
  show Function.Injective (⇑(fderiv ℝ shift (fingerPlane (τ, t))) ∘
    ⇑(fderiv ℝ fingerPlane (τ, t)))
  refine Function.Injective.comp ?_ (injective_fderiv_fingerPlane ht)
  have hl := (lower_le_domainPoint (q := (τ, t)) ht).1
  show Function.Injective (fderiv ℝ shift ((domainPoint (τ, t)).2,
    fingerY (domainPoint (τ, t)).1 (domainPoint (τ, t)).2))
  generalize domainPoint (τ, t) = p at hl ⊢
  obtain ⟨X, v⟩ := p
  rcases lt_or_ge 3 v with hv | hv
  · have hev : shift =ᶠ[𝓝 (v, fingerY X v)] id := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hv)] with q hq
      exact shift_of_ge (le_of_lt hq)
    rw [hev.fderiv_eq, fderiv_id]
    exact fun _ _ h => h
  · obtain ⟨m, -, e, ha, -⟩ := exists_window hl (by linarith : v < 15)
    have hin : |(v, fingerY X v).2 - 96 * (m : ℝ)| < 9 / 10 := by
      simp only [e, add_sub_cancel_left]
      exact ha
    have hev : shift =ᶠ[𝓝 (v, fingerY X v)]
        fun q => turn (q - (0, 96 * (m : ℝ))) + (0, 96 * (m : ℝ)) := by
      have hc : ContinuousAt (fun q : ℝ × ℝ => |q.2 - 96 * (m : ℝ)|) (v, fingerY X v) := by
        fun_prop
      filter_upwards [hc.eventually_lt continuousAt_const hin] with q hq
      obtain ⟨q1, q2⟩ := q
      rw [shift_window hq.le]
      congr 2
      simp
    simp only [sub_eq_add_neg] at hev
    rw [hev.fderiv_eq, fderiv_add_const, fderiv_comp_add_right]
    exact injective_fderiv_turn _

/-! ### The bands -/

/-- The band in space over a band in the plane, at height `h`. -/
def spaceBand (P : ℝ × ℝ → ℝ × ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  !₂[(P q).1, (P q).2, h q]

/-- A band in space over smooth data is smooth. -/
theorem contDiff_spaceBand {P : ℝ × ℝ → ℝ × ℝ} {h : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (spaceBand P h) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp [spaceBand]
    exact contDiff_fst.comp hP
  · simp [spaceBand]
    exact contDiff_snd.comp hP
  · simp [spaceBand]
    exact hh

/-- A band over an immersed band in the plane is immersed. -/
theorem injective_fderiv_spaceBand {P : ℝ × ℝ → ℝ × ℝ} {h : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hh : ContDiff ℝ ∞ h) {q : ℝ × ℝ} (hq : Function.Injective (fderiv ℝ P q)) :
    Function.Injective (fderiv ℝ (spaceBand P h) q) := by
  refine injective_fderiv_of_comp (P := fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1))
    (by fun_prop)
    ((contDiff_spaceBand hP hh).differentiable (by simp) _) ?_
  have e : (fun p : (EuclideanSpace ℝ (Fin 3)) => (p 0, p 1)) ∘ spaceBand P h = P := by
    funext r
    simp [spaceBand]
  rwa [e]

/-- Two points of bands in space differ by a translation when their shadows and heights do. -/
theorem spaceBand_sub_mem_iff (P Q : ℝ × ℝ → ℝ × ℝ) (g h : ℝ × ℝ → ℝ) (q r : ℝ × ℝ) :
    spaceBand P g q - spaceBand Q h r ∈ turnLattice ↔
      ∃ k : ℤ, P q = Q r + (0, 96 * (k : ℝ)) ∧ g q = h r := by
  rw [mem_turnLattice_iff]
  simp only [spaceBand, PiLp.sub_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero]
  constructor <;> rintro ⟨k, a⟩ <;> refine ⟨k, ?_⟩ <;> simp at a ⊢
  · exact ⟨⟨by linarith [a.1], by linarith [a.2.1]⟩, by linarith [a.2.2]⟩
  · exact ⟨by linarith [a.1.1], by linarith [a.1.2], by linarith [a.2]⟩

/-- The vertical band, lengthwise along the second axis, dipping at the multiples of `96`. -/
def verticalPlane (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2 / 4, 96 * q.1)

/-- The band of the ring with its finger, which rises over the middle slab. -/
def fingerBand : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  spaceBand fingerPlane fun q => hill (fingerPlane q).1

/-- The vertical band, dipping under the fingers. -/
def verticalBand : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  spaceBand verticalPlane fun q => -hillWave (1 / 96) q.1

/-- The two bands of the crossing: the ring with its finger, and the vertical band. -/
def crossingBands : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fingerBand, verticalBand]

/-- The first band of the crossing is the ring with its finger. -/
theorem crossingBands_zero : crossingBands 0 = fingerBand :=
  rfl

/-- The second band of the crossing is the vertical band. -/
theorem crossingBands_one : crossingBands 1 = verticalBand :=
  rfl

/-- The band with the picture of the `0`-smoothing. -/
def zeroBands : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun _ => spaceBand turnedPlane fun _ => 0

/-- The band with the picture of the `∞`-smoothing. -/
def inftyBands : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun _ => spaceBand mirroredPlane fun _ => 0

/-- One turn of a band in space is a translation if it is so in the plane and in height. -/
theorem spaceBand_add_one {P : ℝ × ℝ → ℝ × ℝ} {h : ℝ × ℝ → ℝ} {τ t : ℝ} (k : ℤ)
    (hP : P (τ + 1, t) = P (τ, t) + (0, 96 * (k : ℝ))) (hh : h (τ + 1, t) = h (τ, t)) :
    spaceBand P h (τ + 1, t) - spaceBand P h (τ, t) ∈ turnLattice :=
  (spaceBand_sub_mem_iff P P h h _ _).2 ⟨k, hP, hh⟩

/-- The vertical band in the plane is smooth. -/
theorem contDiff_verticalPlane : ContDiff ℝ ∞ verticalPlane :=
  (contDiff_snd.div_const 4).prodMk (contDiff_const.mul contDiff_fst)

/-- The vertical band is immersed. -/
theorem injective_fderiv_verticalPlane (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ verticalPlane q) := by
  obtain ⟨τ, t⟩ := q
  refine injective_fderiv_of_partials (contDiff_verticalPlane.differentiable (by simp) _)
    ((hasDerivAt_const τ (t / 4)).prodMk ((hasDerivAt_id τ).const_mul 96))
    (((hasDerivAt_id t).div_const 4).prodMk (hasDerivAt_const t (96 * τ))) ?_
  norm_num

/-- The band of the ring with its finger is smooth. -/
theorem contDiff_fingerBand : ContDiff ℝ ∞ fingerBand :=
  contDiff_spaceBand contDiff_fingerPlane
    (contDiff_hill.comp (contDiff_fst.comp contDiff_fingerPlane))

/-- The band of the vertical ring is smooth. -/
theorem contDiff_verticalBand : ContDiff ℝ ∞ verticalBand :=
  contDiff_spaceBand contDiff_verticalPlane
    (((contDiff_hillWave (by norm_num) (by norm_num)).comp contDiff_fst).neg)

/-- The two rings are disjoint. -/
theorem finger_sub_vertical_notMem {τ t τ' t' : ℝ} (ht' : |t'| ≤ 1) :
    fingerBand (τ, t) - verticalBand (τ', t') ∉ turnLattice := by
  intro h
  obtain ⟨k, e, ez⟩ := (spaceBand_sub_mem_iff _ _ _ _ _ _).1 h
  have e1 : (fingerPlane (τ, t)).1 = t' / 4 := (congrArg Prod.fst e).trans (add_zero _)
  obtain ⟨t1, t2⟩ := abs_le.1 ht'
  have hp : 0 < hill (fingerPlane (τ, t)).1 := by
    rw [e1]
    exact Skein.hill_pos_iff.2 (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith [Skein.hillWave_nonneg (1 / 96) τ']

/-- The bands of the crossing are a family of bands modulo the lattice. -/
theorem isBandFamilyMod_crossingBands : IsBandFamilyMod turnLattice crossingBands := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two, crossingBands_zero, crossingBands_one]
    exact ⟨contDiff_fingerBand, contDiff_verticalBand⟩
  · rw [Fin.forall_fin_two, crossingBands_zero, crossingBands_one]
    refine ⟨fun τ t => spaceBand_add_one 1 ?_ ?_, fun τ t => spaceBand_add_one 1 ?_ ?_⟩
    · rw [fingerPlane_add_one, Int.cast_one, mul_one]
    · simp [fingerPlane_add_one]
    · simp [verticalPlane, mul_add]
    · have h := Skein.hillWave_add_int (1 / 96) τ 1
      rw [Int.cast_one] at h
      simp only [h]
  · rw [Fin.forall_fin_two, crossingBands_zero, crossingBands_one]
    exact ⟨fun τ t ht => injective_fderiv_spaceBand contDiff_fingerPlane
        (contDiff_hill.comp (contDiff_fst.comp contDiff_fingerPlane))
        (injective_fderiv_fingerPlane ht),
      fun τ t _ => injective_fderiv_spaceBand contDiff_verticalPlane
        (((contDiff_hillWave (by norm_num) (by norm_num)).comp contDiff_fst).neg)
        (injective_fderiv_verticalPlane _)⟩
  · rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, crossingBands_zero,
      crossingBands_one]
    refine ⟨⟨fun τ t τ' t' ht ht' h => ?_, fun τ t τ' t' ht ht' h => ?_⟩,
      fun τ t τ' t' ht ht' h => ?_, fun τ t τ' t' ht ht' h => ?_⟩
    · obtain ⟨k, e, -⟩ := (spaceBand_sub_mem_iff _ _ _ _ _ _).1 h
      obtain ⟨e1, e2⟩ := fingerPlane_mod ht ht' e
      exact ⟨rfl, e1, -k, by push_cast; linarith⟩
    · exact absurd h (finger_sub_vertical_notMem ht')
    · refine absurd ?_ (finger_sub_vertical_notMem (τ := τ') (t := t') (τ' := τ) ht)
      rw [← neg_mem_iff, neg_sub]
      exact h
    · obtain ⟨k, e, -⟩ := (spaceBand_sub_mem_iff _ _ _ _ _ _).1 h
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only [verticalPlane, Prod.fst_add, Prod.snd_add, add_zero] at e1 e2
      exact ⟨rfl, by linarith, -k, by push_cast; linarith⟩

/-- The turned band is a family of bands modulo the lattice. -/
theorem isBandFamilyMod_zeroBands : IsBandFamilyMod turnLattice zeroBands := by
  refine ⟨fun _ => contDiff_spaceBand contDiff_turnedPlane contDiff_const, fun _ τ t => ?_,
    fun _ τ t ht => injective_fderiv_spaceBand contDiff_turnedPlane contDiff_const
      (injective_fderiv_turnedPlane ht),
    fun i j τ t τ' t' ht ht' h => ?_⟩
  · exact spaceBand_add_one 1 (by rw [turnedPlane_add_one, Int.cast_one, mul_one]) rfl
  · obtain ⟨k, e, -⟩ := (spaceBand_sub_mem_iff _ _ _ _ _ _).1 h
    obtain ⟨e1, e2⟩ := turnedPlane_mod ht ht' e
    exact ⟨Subsingleton.elim _ _, e1, -k, by push_cast; linarith⟩

/-- The mirror image of the turned band is a family of bands modulo the lattice. -/
theorem isBandFamilyMod_inftyBands : IsBandFamilyMod turnLattice inftyBands := by
  refine ⟨fun _ => contDiff_spaceBand contDiff_mirroredPlane contDiff_const, fun _ τ t => ?_,
    fun _ τ t ht => injective_fderiv_spaceBand contDiff_mirroredPlane contDiff_const ?_,
    fun i j τ t τ' t' ht ht' h => ?_⟩
  · refine spaceBand_add_one (-1) ?_ rfl
    simp only [mirroredPlane, turnedPlane_add_one]
    refine Prod.ext ?_ ?_ <;> simp
    ring
  · refine injective_fderiv_of_comp (P := fun p : ℝ × ℝ => (p.1, -p.2)) (by fun_prop)
      (contDiff_mirroredPlane.differentiable (by simp) _) ?_
    have e : (fun p : ℝ × ℝ => (p.1, -p.2)) ∘ mirroredPlane = turnedPlane := by
      funext r
      simp [mirroredPlane]
    rw [e]
    exact injective_fderiv_turnedPlane ht
  · obtain ⟨k, e, -⟩ := (spaceBand_sub_mem_iff _ _ _ _ _ _).1 h
    simp only [mirroredPlane, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
    obtain ⟨e1, e2⟩ := turnedPlane_mod (k := -k) ht ht' (Prod.ext (by simpa using e.1)
      (by push_cast; simp; linarith [e.2]))
    exact ⟨Subsingleton.elim _ _, e1, k, by push_cast at e2; linarith⟩

end FurtherTheory.SkeinFinger
