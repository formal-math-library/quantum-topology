/-
A cover of the plane by balls and horodiscs, centred in the closed disc.
-/
import Canon.Lemmas.Kleinian.FiniteArea.Cusps
import Canon.Lemmas.Kleinian.Gluing.Cusp
import Canon.Lemmas.Kleinian.Univalent.HalfPlane

/-!
# The cover of a Fuchsian model

A discrete group of the half-plane has finitely many cusps, and translates of a compact set and of
their horodiscs cover the plane.  Then the unit balls about the orbits of finitely many points and
the horodiscs cover, and at each point those through it are translates of members of one finite
family.  Read in the disc, with a ball centred at its centre and a horodisc at its tangency point,
the squared distance of a point from the centre of a member through it is at most a fixed multiple
of `1 - ‖u‖²`: a point close to the circle is close to all those centres.

## Main definitions

* `Kleinian.AreaBound.discMoebius`: a real matrix acting on the closed disc.
* `Kleinian.AreaBound.cuspPoint`: the tangency point of the horodisc of a chart.
* `Kleinian.AreaBound.coverSet`, `Kleinian.AreaBound.coverCentre`,
  `Kleinian.AreaBound.coverSMul`: the cover, its centres and the action on the indices.

## Main results

* `Kleinian.AreaBound.exists_cover`: the properties of the cover.
* `Kleinian.AreaBound.exists_disc_cover`: the cover as a family of open sets of the disc.
-/

open Complex Metric Set Matrix UpperHalfPlane Kleinian.Univalent Kleinian.FiniteArea
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

noncomputable section

namespace Kleinian.AreaBound

/-! ### The action on the disc -/

/-- The upper left entry of a real matrix in the disc coordinate. -/
def discAlpha (x : SL(2, ℝ)) : ℂ := (x 0 0 + x 1 1) + (x 0 1 - x 1 0) * Complex.I

/-- The upper right entry of a real matrix in the disc coordinate. -/
def discBeta (x : SL(2, ℝ)) : ℂ := (x 0 0 - x 1 1) - (x 0 1 + x 1 0) * Complex.I

/-- A real matrix acting on the closed disc. -/
def discMoebius (x : SL(2, ℝ)) (u : ℂ) : ℂ :=
  (discAlpha x * u + discBeta x) / (conj (discBeta x) * u + conj (discAlpha x))

/-- The tangency point of the horodisc of the chart `g`: the image of `∞`, read in the disc. -/
def cuspPoint (g : SL(2, ℝ)) : ℂ := (g 0 0 - g 1 0 * Complex.I) / (g 0 0 + g 1 0 * Complex.I)

/-- The denominator on the closed disc does not vanish. -/
theorem discMoebius_denom_ne_zero (x : SL(2, ℝ)) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    conj (discBeta x) * u + conj (discAlpha x) ≠ 0 := by
  intro h
  have h1 : normSq (discAlpha x) - normSq (discBeta x) = 4 := by
    simp [discAlpha, discBeta, normSq_apply]
    linear_combination 4 * det_eq_one x
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h1
  have h2 : ‖discAlpha x‖ = ‖discBeta x‖ * ‖u‖ := by
    rw [← norm_conj, show conj (discAlpha x) = -(conj (discBeta x) * u) by linear_combination h,
      norm_neg, norm_mul, norm_conj]
  have h3 := mul_le_of_le_one_right (norm_nonneg (discBeta x)) hu
  nlinarith [norm_nonneg (discAlpha x), norm_nonneg (discBeta x)]

/-- The action is continuous on the closed disc. -/
theorem continuousOn_discMoebius (x : SL(2, ℝ)) : ContinuousOn (discMoebius x) (closedBall 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hu =>
    discMoebius_denom_ne_zero x (mem_closedBall_zero_iff.1 hu)

/-- On the disc it is the action on the half-plane. -/
theorem discMoebius_discCoord (x : SL(2, ℝ)) (z : ℍ) :
    discMoebius x (discCoord UpperHalfPlane.I z) = discCoord UpperHalfPlane.I (x • z) := by
  have hz : ∀ w : ℍ, (w : ℂ) + Complex.I ≠ 0 := fun w h => by
    have := congrArg Complex.im h
    simp at this
    linarith [w.im_pos]
  have hden : (x 1 0 : ℂ) * z + x 1 1 ≠ 0 := by
    have := denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ x : GL (Fin 2) ℝ) z
    simpa [denom] using this
  have e : ∀ w : ℍ,
      discCoord UpperHalfPlane.I w = ((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I) :=
    fun w => by simp [discCoord]
  have h := discMoebius_denom_ne_zero x
    (mem_ball_zero_iff.1 (discCoord_mem_ball UpperHalfPlane.I z)).le
  have hw := hz (x • z)
  rw [e] at h
  rw [e, e, discMoebius, div_eq_div_iff h hw, coe_specialLinearGroup_apply]
  simp only [discAlpha, discBeta, map_sub, map_add, map_mul, conj_ofReal, conj_I,
    Algebra.algebraMap_self, RingHom.id_apply]
  field_simp [hz z]
  linear_combination
    (-4 * Complex.I * (x 0 1 : ℂ) * ((x 1 1 : ℂ) + x 1 0 * z)) * Complex.I_sq

/-- The denominator of the tangency point does not vanish. -/
theorem cuspPoint_denom_ne_zero (g : SL(2, ℝ)) :
    (g 0 0 : ℂ) + g 1 0 * Complex.I ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  have hdet := det_eq_one g
  simp at h1 h2
  simp [h1, h2] at hdet

/-- The tangency point is on the circle. -/
theorem norm_cuspPoint (g : SL(2, ℝ)) : ‖cuspPoint g‖ = 1 := by
  rw [cuspPoint, norm_div, show (g 0 0 : ℂ) - g 1 0 * Complex.I = conj ((g 0 0 : ℂ) + g 1 0 *
    Complex.I) by simp; ring, norm_conj, div_self (norm_ne_zero_iff.2 (cuspPoint_denom_ne_zero g))]

/-- Tangency points move with the matrices. -/
theorem discMoebius_cuspPoint (x g : SL(2, ℝ)) :
    discMoebius x (cuspPoint g) = cuspPoint (x * g) := by
  have hm := cuspPoint_denom_ne_zero g
  have h := discMoebius_denom_ne_zero x (norm_cuspPoint g).le
  rw [cuspPoint, mul_div_assoc', div_add' _ _ _ hm, div_ne_zero_iff] at h
  rw [cuspPoint, discMoebius, cuspPoint, mul_div_assoc', mul_div_assoc', div_add' _ _ _ hm,
    div_add' _ _ _ hm, div_div_div_cancel_right₀ hm,
    div_eq_div_iff h.1 (cuspPoint_denom_ne_zero _)]
  simp only [discAlpha, discBeta, map_sub, map_add, map_mul, conj_ofReal, conj_I,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination (-4 * (x 0 1 : ℂ) * g 1 0 * (x 1 0 * g 0 0 + x 1 1 * g 1 0) * Complex.I) *
    Complex.I_sq

/-- One centre, one tangency point. -/
theorem cuspPoint_eq_of_apply_one_zero_eq_zero {g h : SL(2, ℝ)} (e : (g⁻¹ * h) 1 0 = 0) :
    cuspPoint h = cuspPoint g := by
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply] at e
  have e' : ((g 0 0 : ℂ) * h 1 0) = g 1 0 * h 0 0 := by
    rw [← ofReal_mul, ← ofReal_mul, ofReal_inj]; linarith
  rw [cuspPoint, cuspPoint,
    div_eq_div_iff (cuspPoint_denom_ne_zero h) (cuspPoint_denom_ne_zero g)]
  linear_combination (-2 * Complex.I) * e'

/-! ### Points and centres in the disc -/

/-- `1 - ‖u‖²` at the disc coordinate `u` of a point. -/
theorem one_sub_sq_norm_discCoord (z : ℍ) :
    1 - ‖discCoord UpperHalfPlane.I z‖ ^ 2 = 4 * z.im / normSq ((z : ℂ) + Complex.I) := by
  have hz : normSq ((z : ℂ) + Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.im (normSq_eq_zero.1 h)
    simp at this
    linarith [z.im_pos]
  rw [← normSq_eq_norm_sq, discCoord, map_div₀]
  simp only [UpperHalfPlane.coe_I, conj_I, sub_neg_eq_add]
  rw [one_sub_div hz]
  congr 1
  simp [normSq_apply]
  ring

/-- Two points at bounded distance are close in the disc near the circle. -/
theorem sq_norm_discCoord_sub_le (z w : ℍ) :
    ‖discCoord UpperHalfPlane.I z - discCoord UpperHalfPlane.I w‖ ^ 2
      ≤ Real.sinh (dist z w / 2) ^ 2 * (1 - ‖discCoord UpperHalfPlane.I z‖ ^ 2) := by
  have hne : ∀ z : ℍ, (z : ℂ) + Complex.I ≠ 0 := fun z h => by
    have := congrArg Complex.im h
    simp at this
    linarith [z.im_pos]
  have hw0 : 0 ≤ 1 - ‖discCoord UpperHalfPlane.I z‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.1 (discCoord_mem_ball UpperHalfPlane.I z),
      norm_nonneg (discCoord UpperHalfPlane.I z)]
  have hw1 : 1 - ‖discCoord UpperHalfPlane.I w‖ ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (mul_nonneg (sq_nonneg _) hw0) hw1)
  rw [UpperHalfPlane.sinh_half_dist, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    one_sub_sq_norm_discCoord, one_sub_sq_norm_discCoord, Complex.dist_eq, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq]
  have e : discCoord UpperHalfPlane.I z - discCoord UpperHalfPlane.I w =
      2 * Complex.I * ((z : ℂ) - w) / (((z : ℂ) + Complex.I) * ((w : ℂ) + Complex.I)) := by
    simp only [discCoord, UpperHalfPlane.coe_I, conj_I, sub_neg_eq_add]
    rw [div_sub_div _ _ (hne z) (hne w)]
    congr 1
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul, normSq_I]
  have hz' : normSq ((z : ℂ) + Complex.I) ≠ 0 := by simpa using hne z
  have hw' : normSq ((w : ℂ) + Complex.I) ≠ 0 := by simpa using hne w
  have h2 : normSq (2 : ℂ) = 4 := by simp; norm_num
  rw [h2]
  field_simp
  ring

/-- A point of a horodisc is close to its tangency point near the circle: by the height of `i` in
the chart. -/
theorem sq_norm_discCoord_sub_cuspPoint_le (g : SL(2, ℝ)) {z : ℍ} (hz : z ∈ horodisc g) :
    ‖discCoord UpperHalfPlane.I z - cuspPoint g‖ ^ 2
      ≤ (g⁻¹ • UpperHalfPlane.I).im / 2 * (1 - ‖discCoord UpperHalfPlane.I z‖ ^ 2) := by
  have hzI : (z : ℂ) + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith [z.im_pos]
  have hq : 0 < g 0 0 ^ 2 + g 1 0 ^ 2 := by
    have hdet := det_eq_one g
    by_contra h
    have h1 : g 0 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
    have h2 : g 1 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
    simp [h1, h2] at hdet
  have hgI := cuspPoint_denom_ne_zero g
  have e1 : (g⁻¹ • z).im = z.im / normSq ((g 1 0 : ℂ) * z - g 0 0) := by
    rw [im_smul_sl]
    simp [Matrix.adjugate_fin_two, normSq_apply]
    ring
  have e2 : (g⁻¹ • UpperHalfPlane.I).im = 1 / (g 0 0 ^ 2 + g 1 0 ^ 2) := by
    rw [im_smul_sl]
    simp [Matrix.adjugate_fin_two]
  have hne : normSq ((g 1 0 : ℂ) * z - g 0 0) ≠ 0 := fun h => by
    have := hz
    rw [horodisc, mem_ofPred_eq, e1, h, div_zero] at this
    linarith
  have h2 : 2 * normSq ((g 1 0 : ℂ) * z - g 0 0) ≤ z.im := by
    have := hz
    rw [horodisc, mem_ofPred_eq, e1,
      lt_div_iff₀ (lt_of_le_of_ne (normSq_nonneg _) hne.symm)] at this
    exact this.le
  have e : discCoord UpperHalfPlane.I z - cuspPoint g = 2 * Complex.I *
      ((g 1 0 : ℂ) * z - g 0 0) / (((z : ℂ) + Complex.I) * ((g 0 0 : ℂ) + g 1 0 * Complex.I)) := by
    simp only [discCoord, cuspPoint, UpperHalfPlane.coe_I, conj_I, sub_neg_eq_add]
    rw [div_sub_div _ _ hzI hgI]
    congr 1
    ring
  rw [e, e2, one_sub_sq_norm_discCoord, ← normSq_eq_norm_sq, map_div₀, map_mul, map_mul, map_mul,
    normSq_I, normSq_add_mul_I, show normSq (2 : ℂ) = 4 by simp; norm_num]
  have hz' : 0 < normSq ((z : ℂ) + Complex.I) := normSq_pos.2 hzI
  rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hq' := mul_inv_cancel₀ hq.ne'
  rw [one_div, mul_inv]
  linear_combination 2 * mul_le_mul_of_nonneg_right h2 hz'.le -
    2 * z.im * normSq ((z : ℂ) + Complex.I) * hq'

/-! ### Heights -/

variable {Γ : Subgroup SL(2, ℝ)}

/-- Charts with one centre give one height. -/
theorem im_inv_smul_eq {g h : SL(2, ℝ)} (hg : IsCuspChart Γ g) (hh : IsCuspChart Γ h)
    (hc : (g⁻¹ * h) 1 0 = 0) (z : ℍ) : (g⁻¹ • z).im = (h⁻¹ • z).im := by
  have h' : HasUnitTranslation (inCoords (inCoords Γ g) (g⁻¹ * h)) := by
    rwa [inCoords_inCoords, mul_inv_cancel_left]
  obtain ⟨-, hd⟩ := HasUnitTranslation.sq_apply_zero_zero_eq_one hg h' hc
  have e := (smul_of_translation hc hd (h⁻¹ • z)).2
  rwa [← mul_smul, mul_assoc, mul_inv_cancel, mul_one] at e

/-- The heights of a point in the charts of all cusps are bounded. -/
theorem exists_forall_im_le (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (p : ℍ) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ g, IsCuspChart Γ g → (g⁻¹ • p).im ≤ B := by
  by_cases h : ∃ g₀, IsCuspChart Γ g₀ ∧ p ∈ horodisc g₀
  · obtain ⟨g₀, hg₀, hp⟩ := h
    refine ⟨(g₀⁻¹ • p).im, le_of_lt hp, fun g hg => ?_⟩
    by_contra hlt
    have hpg : p ∈ horodisc g := (lt_trans hp (not_le.1 hlt) : 2 < (g⁻¹ • p).im)
    exact hlt (im_inv_smul_eq hg₀ hg (hg₀.apply_one_zero_eq_zero hg hp hpg) p).ge
  · exact ⟨2, le_rfl, fun g hg => not_lt.1 fun hlt => h ⟨g, hg, hlt⟩⟩

/-- A point of the strip of width two between two heights is at bounded distance from `i`. -/
theorem exists_forall_dist_le_of_mem_strip {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ D : ℝ, ∀ w : ℍ, |w.re| ≤ 2 → lo ≤ w.im → w.im ≤ hi → dist UpperHalfPlane.I w ≤ D := by
  refine ⟨1 + (4 + (hi + 1) ^ 2) / (2 * lo), fun w hre h1 h2 => ?_⟩
  have hlin : dist UpperHalfPlane.I w ≤ Real.cosh (dist UpperHalfPlane.I w) :=
    (Real.self_le_sinh_iff.2 dist_nonneg).trans (Real.sinh_lt_cosh _).le
  refine hlin.trans ?_
  rw [cosh_dist, Complex.dist_eq]
  refine add_le_add le_rfl (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
  · rw [Complex.sq_norm, normSq_apply]
    simp
    nlinarith [sq_le_sq' (abs_le.1 hre).1 (abs_le.1 hre).2, w.im_pos]
  · simp
    linarith

/-- The group moves a point into a strip of a chart without changing the height or the centre. -/
theorem exists_mem_strip {g : SL(2, ℝ)} (hg : IsCuspChart Γ g) (w : ℍ) :
    ∃ x ∈ Γ, |(g⁻¹ • x • w).re| ≤ 2 ∧ (g⁻¹ • x • w).im = (g⁻¹ • w).im ∧
      cuspPoint (x * g) = cuspPoint g := by
  have hmem : ∀ n : ℤ, slTranslation (2 * (n : ℝ)) ∈ inCoords Γ g := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      convert one_mem (inCoords Γ g)
      refine sl_ext ?_ ?_ ?_ ?_ <;> simp [val_slTranslation]
    | succ k ih =>
      convert mul_mem ih (HasUnitTranslation.two_mem hg) using 1
      refine sl_ext ?_ ?_ ?_ ?_ <;> simp [val_slTranslation]; ring
    | pred k ih =>
      convert mul_mem ih (inv_mem (HasUnitTranslation.two_mem hg)) using 1
      refine sl_ext ?_ ?_ ?_ ?_ <;> simp [val_slTranslation, Matrix.adjugate_fin_two]; ring
  set n : ℤ := -⌊(g⁻¹ • w).re / 2⌋
  set t := slTranslation (2 * (n : ℝ))
  have h10 : t 1 0 = 0 := by simp [t, val_slTranslation]
  have hd : t 0 0 = t 1 1 := by simp [t, val_slTranslation]
  have e : g⁻¹ • (g * t * g⁻¹) • w = t • g⁻¹ • w := by
    rw [← mul_smul, ← mul_smul]; congr 1; group
  refine ⟨g * t * g⁻¹, mem_inCoords.1 (hmem n), ?_, ?_, ?_⟩
  · rw [e, (smul_of_translation h10 hd _).1]
    have h1 := Int.floor_le ((g⁻¹ • w).re / 2)
    have h2 := Int.lt_floor_add_one ((g⁻¹ • w).re / 2)
    simp [t, val_slTranslation, n]
    rw [abs_le]
    constructor <;> linarith
  · rw [e, (smul_of_translation h10 hd _).2]
  · refine cuspPoint_eq_of_apply_one_zero_eq_zero ?_
    rw [show g⁻¹ * (g * t * g⁻¹ * g) = t by group]
    exact h10

/-- The group takes a point into a bounded set by finitely many elements only. -/
theorem finite_setOf_dist_smul_le (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (p : ℍ) (D : ℝ) :
    {γ : SL(2, ℝ) | γ ∈ Γ ∧ dist UpperHalfPlane.I (γ • p) ≤ D}.Finite :=
  (Gluing.finite_setOf_dist_le Γ p (dist p UpperHalfPlane.I + D)).subset fun _ hγ =>
    ⟨hγ.1, (dist_triangle _ UpperHalfPlane.I _).trans (add_le_add le_rfl hγ.2)⟩

/-- Only finitely many tangency points belong to horodiscs in which a point has height above a
given positive number. -/
theorem finite_setOf_cuspPoint (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (T : Finset SL(2, ℝ)) (hT : ∀ g ∈ T, IsCuspChart Γ g)
    (hrep : ∀ h, IsCuspChart Γ h → ∃ g ∈ T, ∃ γ ∈ Γ, ((γ * g)⁻¹ * h) 1 0 = 0)
    (p : ℍ) {lo : ℝ} (hlo : 0 < lo) :
    {q : ℂ | ∃ h, IsCuspChart Γ h ∧ cuspPoint h = q ∧ lo ≤ (h⁻¹ • p).im}.Finite := by
  obtain ⟨B, -, hB⟩ := exists_forall_im_le Γ p
  obtain ⟨D, hD⟩ := exists_forall_dist_le_of_mem_strip (hi := B) hlo
  refine (T.finite_toSet.biUnion fun g _ => (finite_setOf_dist_smul_le Γ p
    (dist UpperHalfPlane.I (g • UpperHalfPlane.I) + D)).image
      fun γ => discMoebius γ⁻¹ (cuspPoint g)).subset ?_
  rintro q ⟨h, hh, rfl, hlow⟩
  obtain ⟨g, hgT, γ, hγ, hc⟩ := hrep h hh
  obtain ⟨x, hx, hre, him, hpt⟩ := exists_mem_strip (hT g hgT) (γ⁻¹ • p)
  have him' : (g⁻¹ • x • γ⁻¹ • p).im = (h⁻¹ • p).im := by
    rw [him, ← mul_smul, ← _root_.mul_inv_rev, im_inv_smul_eq ((hT g hgT).mul_left hγ) hh hc]
  refine mem_iUnion₂.2 ⟨g, hgT, x * γ⁻¹, ⟨mul_mem hx (inv_mem hγ), ?_⟩, ?_⟩
  · refine (dist_triangle _ (g • UpperHalfPlane.I) _).trans (add_le_add le_rfl ?_)
    rw [← dist_smul g⁻¹, inv_smul_smul, mul_smul]
    exact hD _ hre (him' ▸ hlow) (him' ▸ hB h hh)
  · show discMoebius (x * γ⁻¹)⁻¹ (cuspPoint g) = cuspPoint h
    rw [← hpt, discMoebius_cuspPoint, cuspPoint_eq_of_apply_one_zero_eq_zero hc]
    congr 1
    group

/-! ### The cover -/

/-- The indices: orbit points, as centres of unit balls, and tangency points of horodiscs. -/
def CoverIndex (Γ : Subgroup SL(2, ℝ)) (F : Finset ℍ) : Type :=
  {c : ℍ // ∃ γ ∈ Γ, ∃ f ∈ F, γ • f = c} ⊕ {q : ℂ // ∃ g, IsCuspChart Γ g ∧ cuspPoint g = q}

variable {F : Finset ℍ}

/-- The member of the cover with a given index. -/
def coverSet : CoverIndex Γ F → Set ℍ
  | .inl c => ball c.1 1
  | .inr q => {z | ∃ g, IsCuspChart Γ g ∧ cuspPoint g = q.1 ∧ z ∈ horodisc g}

/-- Its centre in the closed disc. -/
def coverCentre : CoverIndex Γ F → ℂ
  | .inl c => discCoord UpperHalfPlane.I c.1
  | .inr q => q.1

/-- The action of the group on the indices. -/
def coverSMul (γ : Γ) : CoverIndex Γ F → CoverIndex Γ F
  | .inl c => .inl ⟨(γ : SL(2, ℝ)) • c.1, by
      obtain ⟨δ, hδ, f, hf, hc⟩ := c.2
      exact ⟨γ * δ, mul_mem γ.2 hδ, f, hf, by rw [mul_smul, hc]⟩⟩
  | .inr q => .inr ⟨discMoebius γ q.1, by
      obtain ⟨g, hg, hq⟩ := q.2
      exact ⟨γ * g, hg.mul_left γ.2, by rw [← discMoebius_cuspPoint, hq]⟩⟩

/-- The members are open. -/
theorem isOpen_coverSet (a : CoverIndex Γ F) : IsOpen (coverSet a) := by
  rcases a with c | q
  · exact isOpen_ball
  · refine isOpen_iff_mem_nhds.2 fun z ⟨g, hg, hq, hz⟩ => Filter.mem_of_superset
      ((isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp
        (continuous_const_smul g⁻¹))).mem_nhds hz) fun w hw => ⟨g, hg, hq, hw⟩

/-- The centres are in the closed disc. -/
theorem norm_coverCentre_le (a : CoverIndex Γ F) : ‖coverCentre a‖ ≤ 1 := by
  rcases a with c | ⟨q, g, hg, rfl⟩
  · exact (mem_ball_zero_iff.1 (discCoord_mem_ball _ _)).le
  · exact (norm_cuspPoint g).le

/-- The group carries members to members. -/
theorem smul_mem_coverSet_iff (γ : Γ) (a : CoverIndex Γ F) (z : ℍ) :
    (γ : SL(2, ℝ)) • z ∈ coverSet (coverSMul γ a) ↔ z ∈ coverSet a := by
  rcases a with c | ⟨q, g₀, hg₀, rfl⟩
  · simp [coverSet, coverSMul, dist_smul]
  simp only [coverSet, coverSMul, mem_ofPred_eq, discMoebius_cuspPoint]
  constructor
  · rintro ⟨g, hg, hq, hz⟩
    refine ⟨(γ : SL(2, ℝ))⁻¹ * g, hg.mul_left (inv_mem γ.2), ?_, ?_⟩
    · rw [← discMoebius_cuspPoint, hq, discMoebius_cuspPoint, inv_mul_cancel_left]
    · simpa [horodisc, mul_smul] using hz
  · rintro ⟨g, hg, hq, hz⟩
    refine ⟨γ * g, hg.mul_left γ.2, ?_, ?_⟩
    · rw [← discMoebius_cuspPoint, hq, discMoebius_cuspPoint]
    · simpa [horodisc, mul_smul] using hz

/-- The centres move with the members. -/
theorem coverCentre_coverSMul (γ : Γ) (a : CoverIndex Γ F) :
    coverCentre (coverSMul γ a) = discMoebius γ (coverCentre a) := by
  rcases a with c | q
  · exact (discMoebius_discCoord _ _).symm
  · rfl

/-- **The cover of a Fuchsian model.**  With finitely many charts representing all cusps and
translates of a compact set and of their horodiscs covering the plane, the balls about finitely
many orbits and the horodiscs cover, locally finitely; near the circle every point is close to the
centres of the members through it; and at every point these are translates of members of one
finite family. -/
theorem exists_cover (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (T : Finset SL(2, ℝ))
    (hT : ∀ g ∈ T, IsCuspChart Γ g)
    (hrep : ∀ h, IsCuspChart Γ h → ∃ g ∈ T, ∃ γ ∈ Γ, ((γ * g)⁻¹ * h) 1 0 = 0) {K : Set ℍ}
    (hK : IsCompact K) (hcover : ∀ z, ∃ γ ∈ Γ, γ • z ∈ K ∨ ∃ g ∈ T, γ • z ∈ horodisc g) :
    ∃ F : Finset ℍ, (∀ z, ∃ a : CoverIndex Γ F, z ∈ coverSet a) ∧
      LocallyFinite (fun a : CoverIndex Γ F => coverSet a) ∧
      (∃ C : ℝ, ∀ (a : CoverIndex Γ F), ∀ z ∈ coverSet a,
        ‖discCoord UpperHalfPlane.I z - coverCentre a‖ ^ 2
          ≤ C * (1 - ‖discCoord UpperHalfPlane.I z‖ ^ 2)) ∧
      ∃ A₀ : Set (CoverIndex Γ F), A₀.Finite ∧
        ∀ z, ∃ γ : Γ, ∀ a, z ∈ coverSet a → ∃ a₀ ∈ A₀, coverSMul γ a₀ = a := by
  classical
  obtain ⟨S, hSK, hSfin, hKS⟩ := hK.finite_cover_balls (e := (1 : ℝ)) one_pos
  refine ⟨hSfin.toFinset, ?_⟩
  set F := hSfin.toFinset
  -- orbit points near a point are finitely many
  have horbit : ∀ D : ℝ, {c : {c : ℍ // ∃ γ ∈ Γ, ∃ f ∈ F, γ • f = c} |
      dist UpperHalfPlane.I c.1 ≤ D}.Finite := fun D => by
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (F.finite_toSet.biUnion fun f _ => (finite_setOf_dist_smul_le Γ f D).image
      fun γ => γ • f).subset ?_
    rintro _ ⟨⟨c, γ, hγ, f, hf, rfl⟩, hc, rfl⟩
    exact mem_iUnion₂.2 ⟨f, hf, γ, ⟨hγ, hc⟩, rfl⟩
  refine ⟨fun z => ?_, ?_, ?_, ?_⟩
  · obtain ⟨γ, hγ, h⟩ := hcover z
    rcases h with h | ⟨g, hg, h⟩
    · obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 (hKS h)
      refine ⟨.inl ⟨γ⁻¹ • f, γ⁻¹, inv_mem hγ, f, hSfin.mem_toFinset.2 hf, rfl⟩, ?_⟩
      show dist z (γ⁻¹ • f) < 1
      rwa [← dist_smul γ, smul_inv_smul]
    · refine ⟨.inr ⟨cuspPoint (γ⁻¹ * g), _, (hT g hg).mul_left (inv_mem hγ), rfl⟩,
        γ⁻¹ * g, (hT g hg).mul_left (inv_mem hγ), rfl, ?_⟩
      simpa [horodisc, mul_smul] using h
  · intro z
    refine ⟨ball z 1, ball_mem_nhds z one_pos, ?_⟩
    refine ((((horbit (dist UpperHalfPlane.I z + 2)).image Sum.inl).union
      (((finite_setOf_cuspPoint Γ T hT hrep z (lo := 2 * Real.exp (-1))
        (by positivity)).preimage Subtype.val_injective.injOn).image Sum.inr)).subset ?_)
    rintro (c | q) ⟨y, hy, hyz⟩
    · refine Or.inl ⟨c, ?_, rfl⟩
      show dist UpperHalfPlane.I c.1 ≤ _
      have h1 : dist y c.1 < 1 := hy
      have h2 : dist y z < 1 := hyz
      linarith [dist_triangle UpperHalfPlane.I z c.1, dist_triangle_left z c.1 y]
    · obtain ⟨g, hg, hq, hyg⟩ := hy
      refine Or.inr ⟨q, ⟨g, hg, hq, ?_⟩, rfl⟩
      have h1 : (g⁻¹ • y).im ≤ (g⁻¹ • z).im * Real.exp 1 :=
        (im_le_im_mul_exp_dist _ _).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (by rw [dist_smul]; exact (mem_ball.1 hyz).le)) (g⁻¹ • z).im_pos.le)
      have h2 : (2 : ℝ) < (g⁻¹ • y).im := hyg
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]
      linarith
  · obtain ⟨B, hB2, hB⟩ := exists_forall_im_le Γ UpperHalfPlane.I
    refine ⟨max (Real.sinh (1 / 2) ^ 2) (B / 2), fun a z hz => ?_⟩
    have hpos : 0 ≤ 1 - ‖discCoord UpperHalfPlane.I z‖ ^ 2 := by
      rw [one_sub_sq_norm_discCoord]
      exact div_nonneg (by linarith [z.im_pos]) (normSq_nonneg _)
    rcases a with c | q
    · refine (sq_norm_discCoord_sub_le z c.1).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_left ?_) hpos)
      have h1 : dist z c.1 < 1 := hz
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by positivity))
        (Real.sinh_le_sinh.2 (by linarith)) 2
    · obtain ⟨g, hg, hq, hzg⟩ := hz
      show ‖discCoord UpperHalfPlane.I z - q.1‖ ^ 2 ≤ _
      rw [← hq]
      exact (sq_norm_discCoord_sub_cuspPoint_le g hzg).trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (by linarith [hB g hg])) hpos)
  -- heights of the orbit points in the charts
  choose Bf hBf2 hBf using fun f : ℍ => exists_forall_im_le Γ f
  obtain ⟨B, hB⟩ := (F.finite_toSet.image Bf).bddAbove
  obtain ⟨DK, hDK⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
  obtain ⟨Ds, hDs⟩ := exists_forall_dist_le_of_mem_strip (hi := Real.exp 1 * B) (lo := 2) two_pos
  obtain ⟨Dg, hDg⟩ :=
    (T.finite_toSet.image fun g => dist UpperHalfPlane.I (g • UpperHalfPlane.I)).bddAbove
  refine ⟨Sum.inl '' {c | dist UpperHalfPlane.I c.1 ≤ max DK (Dg + Ds) + 1} ∪
      Sum.inr '' {q | ∃ g ∈ T, cuspPoint g = q.1}, ?_, fun z => ?_⟩
  · refine ((horbit _).image _).union (Set.Finite.image _ ?_)
    exact (((T.finite_toSet.image cuspPoint).preimage Subtype.val_injective.injOn)).subset
      fun q ⟨g, hg, hq⟩ => ⟨g, hg, hq⟩
  -- it is enough to move the point so that the members through it are in the family
  suffices h : ∃ γ ∈ Γ, ∀ a, γ • z ∈ coverSet a →
      a ∈ Sum.inl '' {c : {c : ℍ // ∃ γ ∈ Γ, ∃ f ∈ F, γ • f = c} |
        dist UpperHalfPlane.I c.1 ≤ max DK (Dg + Ds) + 1} ∪
      Sum.inr '' {q : {q : ℂ // ∃ g, IsCuspChart Γ g ∧ cuspPoint g = q} |
        ∃ g ∈ T, cuspPoint g = q.1} by
    obtain ⟨γ, hγ, h⟩ := h
    refine ⟨⟨γ⁻¹, inv_mem hγ⟩, fun a ha => ⟨coverSMul ⟨γ, hγ⟩ a, h _ ?_, ?_⟩⟩
    · exact (smul_mem_coverSet_iff ⟨γ, hγ⟩ a z).2 ha
    · rcases a with c | ⟨q, g, hg, rfl⟩
      · exact congrArg Sum.inl (Subtype.ext (inv_smul_smul γ c.1))
      · refine congrArg Sum.inr (Subtype.ext ?_)
        show discMoebius γ⁻¹ (discMoebius γ (cuspPoint g)) = cuspPoint g
        rw [discMoebius_cuspPoint, discMoebius_cuspPoint, inv_mul_cancel_left]
  by_cases hhoro : ∃ g ∈ T, ∃ γ ∈ Γ, γ • z ∈ horodisc g
  · obtain ⟨g, hgT, γ, hγ, hz⟩ := hhoro
    obtain ⟨x, hx, hre, him, -⟩ := exists_mem_strip (hT g hgT) (γ • z)
    have hzx : x • γ • z ∈ horodisc g := by
      show 2 < (g⁻¹ • x • γ • z).im
      rw [him]
      exact hz
    refine ⟨x * γ, mul_mem hx hγ, fun a ha => ?_⟩
    rw [mul_smul] at ha
    rcases a with c | q
    · refine Or.inl ⟨c, ?_, rfl⟩
      obtain ⟨δ, hδ, f, hf, hc⟩ := c.2
      have h1 : dist (x • γ • z) c.1 < 1 := ha
      have hcim : (g⁻¹ • c.1).im ≤ B := by
        rw [← hc, ← mul_smul, show g⁻¹ * δ = (δ⁻¹ * g)⁻¹ by group]
        exact (hBf f _ ((hT g hgT).mul_left (inv_mem hδ))).trans
          (hB ⟨f, hf, rfl⟩)
      have hwim : (g⁻¹ • x • γ • z).im ≤ Real.exp 1 * B := by
        refine (im_le_im_mul_exp_dist _ (g⁻¹ • c.1)).trans ?_
        rw [mul_comm, dist_smul]
        exact mul_le_mul (Real.exp_le_exp.2 h1.le) hcim (g⁻¹ • c.1).im_pos.le (Real.exp_pos 1).le
      have h2 : dist (g • UpperHalfPlane.I) (x • γ • z) ≤ Ds := by
        rw [← dist_smul g⁻¹, inv_smul_smul]
        exact hDs _ hre hzx.le hwim
      show dist UpperHalfPlane.I c.1 ≤ _
      have h3 := hDg ⟨g, hgT, rfl⟩
      linarith [dist_triangle UpperHalfPlane.I (g • UpperHalfPlane.I) (x • γ • z),
        dist_triangle UpperHalfPlane.I (x • γ • z) c.1, le_max_right DK (Dg + Ds)]
    · obtain ⟨h, hh, hq, hzh⟩ := ha
      refine Or.inr ⟨q, ⟨g, hgT, ?_⟩, rfl⟩
      rw [← hq]
      exact (cuspPoint_eq_of_apply_one_zero_eq_zero
        ((hT g hgT).apply_one_zero_eq_zero hh hzx hzh)).symm
  · obtain ⟨γ, hγ, h⟩ := hcover z
    have hzK : γ • z ∈ K := h.resolve_right fun ⟨g, hg, hgz⟩ => hhoro ⟨g, hg, γ, hγ, hgz⟩
    refine ⟨γ, hγ, fun a ha => ?_⟩
    rcases a with c | q
    · refine Or.inl ⟨c, ?_, rfl⟩
      have h1 : dist (γ • z) c.1 < 1 := ha
      show dist UpperHalfPlane.I c.1 ≤ _
      linarith [dist_triangle UpperHalfPlane.I (γ • z) c.1, mem_closedBall'.1 (hDK hzK),
        le_max_left DK (Dg + Ds)]
    · obtain ⟨k, hk, -, hzk⟩ := ha
      obtain ⟨g, hgT, δ, hδ, hc⟩ := hrep k hk
      refine absurd ⟨g, hgT, δ⁻¹ * γ, mul_mem (inv_mem hδ) hγ, ?_⟩ hhoro
      show 2 < (g⁻¹ • (δ⁻¹ * γ) • z).im
      rw [mul_smul, ← mul_smul, ← _root_.mul_inv_rev,
        im_inv_smul_eq ((hT g hgT).mul_left hδ) hk hc]
      exact hzk

/-- **The cover read in the disc.**  Open sets cover the disc, with centres in the closed disc
which tend to a point of the circle as the sets near it; at each point the centres are translates
of those of one finite family. -/
theorem exists_disc_cover (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (T : Finset SL(2, ℝ))
    (hT : ∀ g ∈ T, IsCuspChart Γ g)
    (hrep : ∀ h, IsCuspChart Γ h → ∃ g ∈ T, ∃ γ ∈ Γ, ((γ * g)⁻¹ * h) 1 0 = 0) {K : Set ℍ}
    (hK : IsCompact K) (hcover : ∀ z, ∃ γ ∈ Γ, γ • z ∈ K ∨ ∃ g ∈ T, γ • z ∈ horodisc g) :
    ∃ (A : Type) (S : A → Set ℂ) (s : A → ℂ) (A₀ : Finset A),
      (∀ a, s a ∈ closedBall (0 : ℂ) 1) ∧ (∀ a, IsOpen (S a)) ∧ ball (0 : ℂ) 1 ⊆ (⋃ a, S a) ∧
      (∀ ξ ∈ sphere (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < δ →
        ∀ a, z ∈ S a → dist (s a) ξ < ε) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∃ γ : Γ, ∀ a, z ∈ S a →
        ∃ a₀ ∈ A₀, s a = discMoebius γ (s a₀) := by
  obtain ⟨F, hcov, -, ⟨C, hC⟩, A₀, hA₀, hact⟩ := exists_cover Γ T hT hrep hK hcover
  refine ⟨CoverIndex Γ F, fun a => ball (0 : ℂ) 1 ∩
    discChart UpperHalfPlane.I ⁻¹' ((↑) '' coverSet a), coverCentre, hA₀.toFinset,
    fun a => mem_closedBall_zero_iff.2 (norm_coverCentre_le a), fun a => ?_, fun u hu => ?_,
    fun ξ hξ ε hε => ?_, fun u hu => ?_⟩
  · refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ball
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (isOpen_coverSet a))
    exact fun u hu => (hasDerivAt_discChart _
      (mem_ball_zero_iff.1 hu)).continuousAt.continuousWithinAt
  · obtain ⟨a, ha⟩ := hcov ⟨discChart UpperHalfPlane.I u, mapsTo_discChart _ hu⟩
    exact mem_iUnion.2 ⟨a, hu, _, ha, rfl⟩
  · refine ⟨min (ε / 2) (ε ^ 2 / (8 * max C 1)), lt_min (half_pos hε) (by positivity),
      fun u hu hdist a ⟨_, w, hw, hwu⟩ => ?_⟩
    have e : discCoord UpperHalfPlane.I w = u := by
      rw [← discCoord_discChart UpperHalfPlane.I hu]
      exact congrArg _ (UpperHalfPlane.ext hwu)
    have h1 := hC a w hw
    rw [e] at h1
    have hu1 := (mem_ball_zero_iff.1 hu).le
    have hξ1 := mem_sphere_zero_iff_norm.1 hξ
    have h2 : 1 - ‖u‖ ^ 2 ≤ 2 * dist u ξ := by
      rw [dist_eq_norm, norm_sub_rev]
      nlinarith [norm_sub_norm_le ξ u, norm_nonneg u, norm_nonneg (ξ - u)]
    have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h3 : ‖u - coverCentre a‖ ^ 2 ≤ max C 1 * (2 * dist u ξ) :=
      h1.trans ((mul_le_mul_of_nonneg_right (le_max_left C 1) (by nlinarith [norm_nonneg u])).trans
        (mul_le_mul_of_nonneg_left h2 hC1.le))
    have h4 := (le_div_iff₀ (by positivity)).1 (hdist.le.trans (min_le_right _ _))
    have h5 : ‖u - coverCentre a‖ ≤ ε / 2 := by
      refine abs_le_of_sq_le_sq' ?_ (half_pos hε).le |>.2
      nlinarith
    linarith [dist_triangle (coverCentre a) u ξ, hdist.trans_le (min_le_left _ _),
      show dist (coverCentre a) u = ‖u - coverCentre a‖ by rw [dist_eq_norm, norm_sub_rev]]
  · obtain ⟨γ, hγ⟩ := hact ⟨discChart UpperHalfPlane.I u, mapsTo_discChart _ hu⟩
    refine ⟨γ, fun a ⟨_, w, hw, hwu⟩ => ?_⟩
    have e : w = ⟨discChart UpperHalfPlane.I u, mapsTo_discChart _ hu⟩ := UpperHalfPlane.ext hwu
    obtain ⟨a₀, ha₀, rfl⟩ := hγ a (e ▸ hw)
    exact ⟨a₀, hA₀.mem_toFinset.2 ha₀, coverCentre_coverSMul γ a₀⟩

end Kleinian.AreaBound
