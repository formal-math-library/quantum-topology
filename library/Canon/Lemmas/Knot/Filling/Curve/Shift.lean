/-
Small vertical shifts of a complex curve.
-/
import Canon.Lemmas.Knot.Filling.Sheet
import Canon.Lemmas.Knot.Filling.Curve.Roots
import Canon.Lemmas.Knot.Filling.Curve.Branch

/-!
# Small shifts

For functions `a`, `b` with small Lipschitz constant the map `Knot.Filling.shift a b` is a
homeomorphism over the plane; it turns `im p` plus `b` into the height above the paraboloid
`im η = ‖w‖² / 2`.  The part in `im p ≥ 0` of the preimage of a smooth curve with simple branch
points is a sheet or a branch at every inner point.

* `Knot.Filling.shiftHomeomorph`: the homeomorphism.
* `Knot.Filling.shiftedCurve`: the preimage of a zero set in the upper half space.
* `Knot.Filling.abs_shift_sub_le`: two points over a nearly linear part of the zero set.
-/

open Topology PolyLink Filter
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Knot.Filling

/-- The shift by `a` and `b` of the point below, followed by the passage to the paraboloid. -/
def shift (a b : R3 → ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (y.1, ⟨y.2.re + a (drop y), y.2.im + b (drop y) + ‖y.1‖ ^ 2 / 2⟩)

/-- The part in `im ≥ 0` of the preimage of the zero set of `G` under the shift. -/
def shiftedCurve (G : ℂ × ℂ → ℂ) (a b : R3 → ℝ) : Set (ℂ × ℂ) :=
  {y | 0 ≤ y.2.im ∧ G (shift a b y) = 0}

variable {a b : R3 → ℝ}

@[simp] theorem shift_fst (y : ℂ × ℂ) : (shift a b y).1 = y.1 := rfl

/-- The distance of the points below is at most twice the distance. -/
theorem norm_drop_sub_le (y y' : ℂ × ℂ) : ‖drop y - drop y'‖ ≤ 2 * ‖y - y'‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, drop_zero, drop_one, drop_two, Real.norm_eq_abs, sq_abs]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h1 : (y.1.re - y'.1.re) ^ 2 + (y.1.im - y'.1.im) ^ 2 ≤ ‖y - y'‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (y - y')) 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simp only [Prod.fst_sub, Complex.sub_re, Complex.sub_im] at h
    linarith
  have h2 : (y.2.re - y'.2.re) ^ 2 ≤ ‖y - y'‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans (norm_snd_le (y - y'))) 2
    rw [sq_abs] at h
    simpa using h
  nlinarith [sq_nonneg ‖y - y'‖]

/-- The shift with small Lipschitz constants as a homeomorphism. -/
def shiftHomeomorph {κ : NNReal} (hκ : κ ≤ 1 / 16) (ha : LipschitzWith κ a)
    (hb : LipschitzWith κ b) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) :=
  have happ : ApproximatesLinearOn (fun y : ℂ × ℂ => y + ((0 : ℂ), ⟨a (drop y), b (drop y)⟩))
      ((ContinuousLinearEquiv.refl ℝ (ℂ × ℂ) : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ)
      Set.univ (4 * κ) := fun y _ y' _ => by
    have e : y + ((0 : ℂ), (⟨a (drop y), b (drop y)⟩ : ℂ)) -
        (y' + ((0 : ℂ), (⟨a (drop y'), b (drop y')⟩ : ℂ))) - (y - y') =
          ((0 : ℂ), ⟨a (drop y) - a (drop y'), b (drop y) - b (drop y')⟩) := by
      refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, e, Prod.norm_mk,
      norm_zero, max_eq_right (norm_nonneg _)]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := (ha.dist_le_mul (drop y) (drop y'))
    have h2 := (hb.dist_le_mul (drop y) (drop y'))
    rw [Real.dist_eq, dist_eq_norm] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (norm_drop_sub_le y y') κ.coe_nonneg
    push_cast
    linarith
  (happ.toHomeomorph _ (Or.inr (lt_of_le_of_lt (show 4 * κ ≤ 1 / 4 by
    rw [← NNReal.coe_le_coe] at hκ ⊢
    push_cast at hκ ⊢
    linarith) (by
      simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
        ContinuousLinearMap.nnnorm_id, inv_one]
      norm_num)))).trans
    (shearHomeomorph (φ := fun X => ‖proj X‖ ^ 2 / 2) (by have := continuous_proj; fun_prop))

theorem shiftHomeomorph_apply {κ : NNReal} (hκ : κ ≤ 1 / 16) (ha : LipschitzWith κ a)
    (hb : LipschitzWith κ b) (y : ℂ × ℂ) : shiftHomeomorph hκ ha hb y = shift a b y := by
  simp only [shiftHomeomorph, Homeomorph.trans_apply]
  show shear (fun X => ‖proj X‖ ^ 2 / 2) (y + ((0 : ℂ), (⟨a (drop y), b (drop y)⟩ : ℂ))) = _
  refine Prod.ext (by simp) (Complex.ext ?_ ?_)
  · simp [shift]
  · simp [shift, proj]

variable {G : ℂ × ℂ → ℂ} {κ : NNReal}

/-- Near a point with `im > 0` the shifted curve is the preimage of the zero set. -/
theorem eventually_mem_shiftedCurve {y : ℂ × ℂ} (hy : 0 < y.2.im) :
    ∀ᶠ z in 𝓝 y, z ∈ shift a b ⁻¹' {x | G x = 0} ↔ z ∈ shiftedCurve G a b := by
  filter_upwards [(isOpen_lt continuous_const
    (Complex.continuous_im.comp continuous_snd)).mem_nhds (show (0 : ℝ) < y.2.im from hy)]
    with z hz
  exact ⟨fun h => ⟨le_of_lt hz, h⟩, fun h => h.2⟩

/-- The preimage of the zero set is a sheet where the vertical derivative is not zero. -/
theorem sheetAt_preimage (hG : ContDiff ℂ ∞ G) (hκ : κ ≤ 1 / 16) (ha : LipschitzWith κ a)
    (hb : LipschitzWith κ b) {y : ℂ × ℂ} (hy : G (shift a b y) = 0)
    (hne : fderiv ℂ G (shift a b y) (0, 1) ≠ 0) :
    SheetAt (shift a b ⁻¹' {x | G x = 0}) y Set.univ := by
  have h := sheetAt_zeroSet hG hy hne
  rw [← shiftHomeomorph_apply hκ ha hb] at h
  have := h.preimage (shiftHomeomorph hκ ha hb) fun z => by rw [shiftHomeomorph_apply, shift_fst]
  rwa [show (shiftHomeomorph hκ ha hb : ℂ × ℂ → ℂ × ℂ) = shift a b from
    funext (shiftHomeomorph_apply hκ ha hb)] at this

/-- The inner points of the shifted curve are sheet points or branch points. -/
theorem inner_shiftedCurve (hG : ContDiff ℂ ∞ G) (hκ : κ ≤ 1 / 16) (ha : LipschitzWith κ a)
    (hb : LipschitzWith κ b)
    (hsimple : ∀ x, G x = 0 → fderiv ℂ G x (0, 1) = 0 →
      fderiv ℂ G x (1, 0) ≠ 0 ∧ fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x (0, 1) ≠ 0)
    {y : ℂ × ℂ} (hy : y ∈ shiftedCurve G a b) (hpos : 0 < y.2.im) :
    SheetAt (shiftedCurve G a b) y Set.univ ∨
      BranchAt (shiftedCurve G a b) y ∧ fderiv ℂ G (shift a b y) (0, 1) = 0 := by
  by_cases hd : fderiv ℂ G (shift a b y) (0, 1) = 0
  · obtain ⟨h1, h2⟩ := hsimple _ hy.2 hd
    refine Or.inr ⟨?_, hd⟩
    have hlt : ∀ w p p', p.re < p'.re →
        (shift a b (w, p)).2.re < (shift a b (w, p')).2.re := fun w p p' h => by
      have hl := ha.dist_le_mul (drop (w, p)) (drop (w, p'))
      rw [Real.dist_eq, dist_eq_norm] at hl
      have hn : ‖drop (w, p) - drop (w, p')‖ = p'.re - p.re := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, drop_zero, drop_one, drop_two, Real.norm_eq_abs, sq_abs,
          sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        rw [show (p.re - p'.re) ^ 2 = (p'.re - p.re) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hk : (κ : ℝ) ≤ 1 / 16 := by
        rw [← NNReal.coe_le_coe] at hκ
        push_cast at hκ
        exact hκ
      show p.re + a (drop (w, p)) < p'.re + a (drop (w, p'))
      rw [hn] at hl
      have := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ p'.re - p.re)
      linarith [(abs_le.1 hl).2]
    have h := branchAt_zeroSet hG hy.2 hd h1 h2
    rw [← shiftHomeomorph_apply hκ ha hb] at h
    have h' := h.preimage (shiftHomeomorph hκ ha hb)
      (fun z => by rw [shiftHomeomorph_apply, shift_fst]) (fun w p p' => ?_) fun w p p' he => ?_
    · rw [show (shiftHomeomorph hκ ha hb : ℂ × ℂ → ℂ × ℂ) = shift a b from
        funext (shiftHomeomorph_apply hκ ha hb)] at h'
      exact h'.congr (eventually_mem_shiftedCurve hpos)
    · simp only [shiftHomeomorph_apply]
      refine ⟨fun hle => le_of_not_gt fun hgt => (hlt w p' p hgt).not_ge hle, fun hle => ?_⟩
      rcases hle.lt_or_eq with h' | h'
      · exact (hlt w p p' h').le
      · have he : drop (w, p) = drop (w, p') := ext3 (by simp) (by simp) (by simpa using h')
        simp [shift, he, h']
    · have hd' : drop (w, p) = drop (w, p') := ext3 (by simp) (by simp) (by simpa using he)
      simp [shiftHomeomorph_apply, shift, hd']
  · exact Or.inl ((sheetAt_preimage hG hκ ha hb hy.2 hd).congr (eventually_mem_shiftedCurve hpos))

/-- The inner points that are no sheet points are finite when the critical zeros are. -/
theorem finite_branch_shiftedCurve (hG : ContDiff ℂ ∞ G) (hκ : κ ≤ 1 / 16)
    (ha : LipschitzWith κ a) (hb : LipschitzWith κ b)
    (hsimple : ∀ x, G x = 0 → fderiv ℂ G x (0, 1) = 0 →
      fderiv ℂ G x (1, 0) ≠ 0 ∧ fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x (0, 1) ≠ 0)
    {R : ℝ} (hR : ∀ y ∈ shiftedCurve G a b, ‖shift a b y‖ ≤ R)
    (hfin : {x | ‖x‖ ≤ R ∧ G x = 0 ∧ fderiv ℂ G x (0, 1) = 0}.Finite) :
    {y ∈ shiftedCurve G a b | 0 < y.2.im ∧
      ¬SheetAt (shiftedCurve G a b) y Set.univ}.Finite := by
  refine (hfin.preimage (f := shift a b) ?_).subset fun y ⟨hy, hpos, hns⟩ =>
    ⟨hR y hy, hy.2, ((inner_shiftedCurve hG hκ ha hb hsimple hy hpos).resolve_left hns).2⟩
  rw [← show (shiftHomeomorph hκ ha hb : ℂ × ℂ → ℂ × ℂ) = shift a b from
    funext (shiftHomeomorph_apply hκ ha hb)]
  exact (shiftHomeomorph hκ ha hb).injective.injOn

/-- A bounded shifted curve is compact. -/
theorem isCompact_shiftedCurve (hG : Continuous G) (hκ : κ ≤ 1 / 16) (ha : LipschitzWith κ a)
    (hb : LipschitzWith κ b) {R : ℝ} (hR : ∀ y ∈ shiftedCurve G a b, ‖shift a b y‖ ≤ R) :
    IsCompact (shiftedCurve G a b) := by
  set Θ := shiftHomeomorph hκ ha hb
  have hΘ : ∀ y, Θ y = shift a b y := shiftHomeomorph_apply hκ ha hb
  refine (((isCompact_closedBall (0 : ℂ × ℂ) R).image Θ.symm.continuous)).of_isClosed_subset ?_
    fun y hy => ⟨Θ y, by rw [hΘ]; simpa using hR y hy, Θ.symm_apply_apply y⟩
  refine (isClosed_le continuous_const (Complex.continuous_im.comp continuous_snd)).inter
    (isClosed_eq (?_ : Continuous fun y => G (shift a b y)) continuous_const)
  rw [show (fun y => G (shift a b y)) = G ∘ Θ from funext fun y => congrArg G (hΘ y).symm]
  exact hG.comp Θ.continuous

/-- **Two points over a nearly linear part of the zero set.**  If the second coordinates differ
nearly by `A` times the first ones, the heights and fourth coordinates before the shift differ
nearly linearly in the first coordinates. -/
theorem abs_shift_sub_le (hκ : κ ≤ 1 / 16) (ha : LipschitzWith κ a) (hb : LipschitzWith κ b)
    {A W : ℂ} {k M r : ℝ} (hA : ‖A‖ ≤ M) (hk : k ≤ 1) {y y' : ℂ × ℂ}
    (hy : ‖y.1 - W‖ ≤ r) (hy' : ‖y'.1 - W‖ ≤ r)
    (hd : ‖(shift a b y').2 - (shift a b y).2 - A * (y'.1 - y.1)‖ ≤ k * ‖y'.1 - y.1‖) :
    |y'.2.re - y.2.re - (A * (y'.1 - y.1)).re| ≤ (k + κ * (2 * M + 3)) * ‖y'.1 - y.1‖ ∧
      |y'.2.im - y.2.im - ((A * (y'.1 - y.1)).im - (conj W * (y'.1 - y.1)).re)| ≤
        (k + r + κ * (2 * M + 3)) * ‖y'.1 - y.1‖ := by
  set u := y'.1 - y.1 with hu
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  have hκ' : (κ : ℝ) ≤ 1 / 16 := by
    rw [← NNReal.coe_le_coe] at hκ
    push_cast at hκ
    exact hκ
  have hk0 : 0 ≤ k * ‖u‖ := (norm_nonneg _).trans hd
  have hre := (Complex.abs_re_le_norm _).trans hd
  have him := (Complex.abs_im_le_norm _).trans hd
  simp only [shift, Complex.sub_re, Complex.sub_im] at hre him
  have hdr : ‖drop y' - drop y‖ ≤ ‖u‖ + |y'.2.re - y.2.re| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, drop_zero, drop_one, drop_two, Real.norm_eq_abs, sq_abs]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have e : (y'.1.re - y.1.re) ^ 2 + (y'.1.im - y.1.im) ^ 2 = ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hu, Complex.sub_re, Complex.sub_im]
      ring
    rw [e, add_sq, sq_abs]
    linarith [mul_nonneg (norm_nonneg u) (abs_nonneg (y'.2.re - y.2.re))]
  have hla := ha.dist_le_mul (drop y') (drop y)
  have hlb := hb.dist_le_mul (drop y') (drop y)
  rw [Real.dist_eq, dist_eq_norm] at hla hlb
  have hAu : |(A * u).re| ≤ M * ‖u‖ := (Complex.abs_re_le_norm _).trans
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  -- the height moves at most proportionally
  set dz := y'.2.re - y.2.re with hdz
  have h1 := mul_le_mul_of_nonneg_left hdr κ.coe_nonneg
  have h2 : |dz| ≤ |(A * u).re| + k * ‖u‖ + κ * (‖u‖ + |dz|) := by
    have e : dz = (A * u).re + (y'.2.re + a (drop y') - (y.2.re + a (drop y)) - (A * u).re) -
        (a (drop y') - a (drop y)) := by rw [hdz]; ring
    conv_lhs => rw [e]
    refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    linarith
  have h3 := mul_le_mul_of_nonneg_right hκ' (add_nonneg (norm_nonneg u) (abs_nonneg dz))
  have h4 := mul_le_mul_of_nonneg_right hk (norm_nonneg u)
  have h5 : ‖u‖ + |dz| ≤ (2 * M + 3) * ‖u‖ := by
    linarith [abs_nonneg dz, mul_nonneg hM (norm_nonneg u), norm_nonneg u]
  have h6 := mul_le_mul_of_nonneg_left h5 κ.coe_nonneg
  constructor
  · have e : dz - (A * u).re = (y'.2.re + a (drop y') - (y.2.re + a (drop y)) - (A * u).re) -
        (a (drop y') - a (drop y)) := by rw [hdz]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  · have hq : |(‖y'.1‖ ^ 2 / 2 - ‖y.1‖ ^ 2 / 2) - (conj W * u).re| ≤ r * ‖u‖ := by
      have e : (‖y'.1‖ ^ 2 / 2 - ‖y.1‖ ^ 2 / 2) - (conj W * u).re =
          (conj ((y.1 - W + (y'.1 - W)) / 2) * u).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [hu, Complex.normSq_apply, map_ofNat]
        ring
      rw [e]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, norm_div, Complex.norm_two]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      linarith [norm_add_le (y.1 - W) (y'.1 - W)]
    have e : y'.2.im - y.2.im - ((A * u).im - (conj W * u).re) =
        (y'.2.im + b (drop y') + ‖y'.1‖ ^ 2 / 2 -
          (y.2.im + b (drop y) + ‖y.1‖ ^ 2 / 2) - (A * u).im) -
        ((b (drop y') - b (drop y)) + ((‖y'.1‖ ^ 2 / 2 - ‖y.1‖ ^ 2 / 2) - (conj W * u).re)) := by
      ring
    rw [e]
    refine ((abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans ?_
    linarith

end Knot.Filling
