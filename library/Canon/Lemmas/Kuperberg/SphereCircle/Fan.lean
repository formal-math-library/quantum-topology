/-
The fans of the two solid tori of the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Diagram
import Canon.Lemmas.Kuperberg.SphereCircle.Push

/-!
# The fans of the two solid tori

A half space is pushed off two half balls and then inverted about the centre of the fan. The
result fills the part of the shell between two radii `a` and `64 a` on one side of the plane
`z = 0`; the two half balls go to the discs at the two radii, which are one meridian disc of
the solid torus.

## Main results

* `Kuperberg.SphereCircle.fderiv_liftFan`, `Kuperberg.SphereCircle.contMDiffAt_fan`: the
  differential of this map.
* `Kuperberg.SphereCircle.lineCos_lt_one`: the angle between the combing and the lines.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Module

namespace Kuperberg.SphereCircle

/-- The linear map `(x, y, z) ↦ (-y, -x, z)`. -/
noncomputable def swapNeg : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[-w 1, -w 0, w 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c w => by ext i; fin_cases i <;> simp }

/-- The coordinates of the image under `(x, y, z) ↦ (-y, -x, z)`. -/
theorem swapNeg_apply (w : EuclideanSpace ℝ (Fin 3)) : swapNeg w = !₂[-w 1, -w 0, w 2] := rfl

/-- The map is an involution. -/
theorem swapNeg_swapNeg (w : EuclideanSpace ℝ (Fin 3)) : swapNeg (swapNeg w) = w := by
  ext i
  fin_cases i <;> simp [swapNeg_apply]

/-- The map keeps lengths. -/
theorem norm_swapNeg (w : EuclideanSpace ℝ (Fin 3)) : ‖swapNeg w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1
  simp [swapNeg_apply]
  ring

/-- The inversion in the unit sphere followed by `(x, y, z) ↦ (-y, -x, z)`. -/
noncomputable def flipInversion (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖w‖ ^ 2)⁻¹ • swapNeg w

/-- The inversion is an involution. -/
theorem flipInversion_flipInversion (w : EuclideanSpace ℝ (Fin 3)) :
    flipInversion (flipInversion w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [flipInversion]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [flipInversion, flipInversion, map_smul, swapNeg_swapNeg, smul_smul, norm_smul, norm_swapNeg]
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
  conv_rhs => rw [← one_smul ℝ w]
  congr 1
  field_simp

/-- The inversion about the centre of a fan. -/
noncomputable def fanMap (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  centre σ + (2 * fanQ) • flipInversion w

/-- The parameter of the disc which the inversion about the centre of a fan takes to the sphere
of radius `R`. -/
noncomputable def obstacle (σ R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  discParam (2 * fanQ * fanH / (1 - R ^ 2)) (-(2 * σ * fanQ ^ 2) / (1 - R ^ 2))
    ((2 * fanQ * R / (1 - R ^ 2)) ^ 2) v

/-- The squared length of an inverted point compared with a radius. -/
theorem norm_fanMap_sq {σ R : ℝ} (hσ : σ ^ 2 = 1) (hR : R ^ 2 ≠ 1)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    ‖fanMap σ w‖ ^ 2 - R ^ 2 = (1 - R ^ 2) * (w 2 ^ 2 - obstacle σ R w) / ‖w‖ ^ 2 := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have h1 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have hR' : 1 - R ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hR)
  rw [fanMap, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [centre, flipInversion, swapNeg_apply, obstacle, discParam, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h1] at hn ⊢
  field_simp
  grind [fanH_sq_add_fanQ_sq]

/-- The parameter of the inner disc: it is small, and the disc lies far from the origin inside
the unit disc. -/
theorem obstacle_inner {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : R ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (v : EuclideanSpace ℝ (Fin 3)) :
    obstacle σ R v ≤ 1 / 8 ∧
      (0 < obstacle σ R v → 9 / 25 < v 0 ∧ v 0 ^ 2 + v 1 ^ 2 < 1 / 3) := by
  obtain ⟨h1, h2⟩ := hR
  have hd : 63 / 64 ≤ 1 - R ^ 2 := by nlinarith
  have hd' : 1 - R ^ 2 ≤ 1 := by nlinarith
  have hr0 : 0 ≤ 2 * fanQ * R / (1 - R ^ 2) := by
    norm_num [fanQ]
    exact div_nonneg (by linarith) (by linarith)
  have hr : 2 * fanQ * R / (1 - R ^ 2) ≤ 3 / 50 := by
    rw [div_le_iff₀ (by linarith)]
    norm_num [fanQ]
    linarith
  have ha : 2 * fanQ * fanH / (1 - R ^ 2) ∈ Icc (21 / 50 : ℝ) (11 / 25) := by
    constructor
    · rw [le_div_iff₀ (by linarith)]
      norm_num [fanQ, fanH]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      norm_num [fanQ, fanH]
      linarith
  have hb : |-(2 * σ * fanQ ^ 2) / (1 - R ^ 2)| ≤ 1 / 10 := by
    rw [abs_div, abs_of_pos (show 0 < 1 - R ^ 2 by linarith), div_le_iff₀ (by linarith)]
    rcases hσ with rfl | rfl <;> norm_num [fanQ] <;> linarith
  rw [obstacle]
  set a := 2 * fanQ * fanH / (1 - R ^ 2)
  set b := -(2 * σ * fanQ ^ 2) / (1 - R ^ 2)
  set r := 2 * fanQ * R / (1 - R ^ 2)
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hr2 : r ^ 2 ≤ (3 / 50) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  unfold discParam
  refine ⟨by nlinarith [sq_nonneg (v 0 - a), sq_nonneg (v 1 - b)], fun hp => ?_⟩
  have h0 : (v 0 - a) ^ 2 < (3 / 50) ^ 2 := by nlinarith [sq_nonneg (v 1 - b)]
  have h1' : (v 1 - b) ^ 2 < (3 / 50) ^ 2 := by nlinarith [sq_nonneg (v 0 - a)]
  obtain ⟨x1, x2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq h0 (by norm_num))
  obtain ⟨y1, y2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq h1' (by norm_num))
  obtain ⟨ha1, ha2⟩ := ha
  exact ⟨by linarith, by nlinarith⟩

/-- The parameter of the outer disc: it is small, and the disc contains the origin and lies in
the unit disc. -/
theorem obstacle_outer {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : R ∈ Icc (7 : ℝ) 8)
    (v : EuclideanSpace ℝ (Fin 3)) :
    obstacle σ R v ≤ 1 / 8 ∧
      (0 < obstacle σ R v → v 0 < 1 / 10 ∧ v 0 ^ 2 + v 1 ^ 2 < 1 / 3) ∧
      (v 0 = 0 → v 1 = 0 → 0 < obstacle σ R v) := by
  obtain ⟨h1, h2⟩ := hR
  have hd : 48 ≤ R ^ 2 - 1 := by nlinarith
  have hd' : R ^ 2 - 1 ≤ 63 := by nlinarith
  have e : ∀ t : ℝ, t / (1 - R ^ 2) = -(t / (R ^ 2 - 1)) := fun t => by
    rw [← neg_sub (R ^ 2) 1, div_neg]
  have hr0 : 0 ≤ 2 * fanQ * R / (R ^ 2 - 1) := by
    norm_num [fanQ]
    exact div_nonneg (by linarith) (by linarith)
  have hr : 2 * fanQ * R / (R ^ 2 - 1) ∈ Icc (1 / 25 : ℝ) (2 / 25) := by
    constructor
    · rw [le_div_iff₀ (by linarith)]
      norm_num [fanQ]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      norm_num [fanQ]
      linarith
  have ha : 2 * fanQ * fanH / (R ^ 2 - 1) ∈ Icc (0 : ℝ) (1 / 100) := by
    constructor
    · norm_num [fanQ, fanH]
      exact div_nonneg (by norm_num) (by linarith)
    · rw [div_le_iff₀ (by linarith)]
      norm_num [fanQ, fanH]
      linarith
  have hb : |-(2 * σ * fanQ ^ 2) / (R ^ 2 - 1)| ≤ 1 / 100 := by
    rw [abs_div, abs_of_pos (show 0 < R ^ 2 - 1 by linarith), div_le_iff₀ (by linarith)]
    rcases hσ with rfl | rfl <;> norm_num [fanQ] <;> linarith
  rw [obstacle, e, e, e, neg_sq]
  set a := 2 * fanQ * fanH / (R ^ 2 - 1)
  set b := -(2 * σ * fanQ ^ 2) / (R ^ 2 - 1)
  set r := 2 * fanQ * R / (R ^ 2 - 1)
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  obtain ⟨ha1, ha2⟩ := ha
  have hr2 : r ^ 2 ≤ (2 / 25) ^ 2 := pow_le_pow_left₀ hr0 hr.2 2
  have hr1 : (1 / 25) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr.1 2
  unfold discParam
  refine ⟨by nlinarith [sq_nonneg (v 0 - -a), sq_nonneg (v 1 - -b)], fun hp => ?_,
    fun z0 z1 => ?_⟩
  · have h0 : (v 0 - -a) ^ 2 < (2 / 25) ^ 2 := by nlinarith [sq_nonneg (v 1 - -b)]
    have h1' : (v 1 - -b) ^ 2 < (2 / 25) ^ 2 := by nlinarith [sq_nonneg (v 0 - -a)]
    obtain ⟨x1, x2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq h0 (by norm_num))
    obtain ⟨y1, y2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq h1' (by norm_num))
    exact ⟨by linarith, by nlinarith⟩
  · rw [z0, z1]
    nlinarith

/-- The point of the half space pushed off the two discs. -/
noncomputable def pushed (σ a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  push σ (obstacle σ a) (obstacle σ (64 * a)) v

/-- The fan before the covering map. -/
noncomputable def liftFan (σ a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  fanMap σ (pushed σ a v)

/-- The fan of a solid torus cut at the radius `a`. -/
noncomputable def fan (σ a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : Space := proj (liftFan σ a v)

variable {σ a ρ : ℝ}

/-- The range of the outer radius. -/
theorem mul_mem_outer (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) : 64 * a ∈ Icc (7 : ℝ) 8 :=
  ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- The two parameters may be pushed. -/
theorem isPushPair (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) :
    IsPushPair (obstacle σ a) (obstacle σ (64 * a)) := by
  have hc : ∀ R, ContDiff ℝ ∞ (obstacle σ R) := fun R => by
    unfold obstacle discParam
    exact (contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub
      contDiff_const).pow 2)).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.sub contDiff_const).pow 2)
  refine ⟨hc _, hc _, fun v w h0 h1 => ?_,
    fun v => ⟨(obstacle_inner hσ ha v).1, (obstacle_outer hσ (mul_mem_outer ha) v).1⟩,
    fun v => ?_⟩
  · simp [obstacle, discParam, h0, h1]
  · by_contra h
    rw [not_or, not_le, not_le] at h
    linarith [((obstacle_inner hσ ha v).2 h.1).1,
      ((obstacle_outer hσ (mul_mem_outer ha) v).2.1 h.2).1]

/-- The facts about a pushed point. -/
theorem pushed_facts (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (v : EuclideanSpace ℝ (Fin 3)) :
    pushed σ a v ≠ 0 ∧ 0 ≤ σ * pushed σ a v 2 ∧
      obstacle σ a (pushed σ a v) = obstacle σ a v ∧
      obstacle σ (64 * a) (pushed σ a v) = obstacle σ (64 * a) v ∧
      pushed σ a v 2 ^ 2 = pushSq (obstacle σ a) (obstacle σ (64 * a)) v := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hp := isPushPair hσ ha
  have e0 : pushed σ a v 0 = v 0 := rfl
  have e1 : pushed σ a v 1 = v 1 := rfl
  have e2 : pushed σ a v 2 = σ * √(pushSq (obstacle σ a) (obstacle σ (64 * a)) v) := rfl
  have hnn := (sq_nonneg (v 2)).trans (hp.le_pushSq v).1
  have hs : pushed σ a v 2 ^ 2 = pushSq (obstacle σ a) (obstacle σ (64 * a)) v := by
    rw [e2, mul_pow, hσ2, one_mul, Real.sq_sqrt hnn]
  refine ⟨fun h => ?_, ?_, (hp.2.2.1 _ _ e0 e1).1, (hp.2.2.1 _ _ e0 e1).2, hs⟩
  · have z0 : v 0 = 0 := by rw [← e0, h]; rfl
    have z1 : v 1 = 0 := by rw [← e1, h]; rfl
    have hpos := (obstacle_outer hσ (mul_mem_outer ha) v).2.2 z0 z1
    have h0 : pushSq (obstacle σ a) (obstacle σ (64 * a)) v = 0 := by
      rw [← hs, h]
      simp
    linarith [(hp.le_pushSq v).2.1, le_max_right (obstacle σ a v) (obstacle σ (64 * a) v)]
  · rw [e2, ← mul_assoc, ← sq, hσ2, one_mul]
    exact Real.sqrt_nonneg _

/-- The third coordinate of the inverted point. -/
theorem fanMap_two (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    fanMap σ w 2 = 2 * fanQ / ‖w‖ ^ 2 * w 2 := by
  simp [fanMap, centre, flipInversion, swapNeg_apply]
  ring

/-- The sign of the two comparisons of an inverted point with the radii `a` and `64 a`. -/
theorem fanMap_compare (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    (obstacle σ a w ≤ w 2 ^ 2 ↔ a ≤ ‖fanMap σ w‖) ∧
      (obstacle σ (64 * a) w ≤ w 2 ^ 2 ↔ ‖fanMap σ w‖ ≤ 64 * a) ∧
      (obstacle σ a w = w 2 ^ 2 ↔ ‖fanMap σ w‖ = a) ∧
      (obstacle σ (64 * a) w = w 2 ^ 2 ↔ ‖fanMap σ w‖ = 64 * a) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨h1, h2⟩ := ha
  have hn : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  have ea := norm_fanMap_sq hσ2 (R := a) (by nlinarith) hw
  have eb := norm_fanMap_sq hσ2 (R := 64 * a) (by nlinarith) hw
  rw [eq_div_iff hn.ne'] at ea eb
  have ha1 : 0 < 1 - a ^ 2 := by nlinarith
  have hb1 : 0 < (64 * a) ^ 2 - 1 := by nlinarith
  have hN := norm_nonneg (fanMap σ w)
  have sa := sq_le_sq₀ (show 0 ≤ a by linarith) hN
  have sb := sq_le_sq₀ hN (show 0 ≤ 64 * a by linarith)
  have qa := sq_eq_sq₀ hN (show 0 ≤ a by linarith)
  have qb := sq_eq_sq₀ hN (show 0 ≤ 64 * a by linarith)
  refine ⟨⟨fun h => sa.1 ?_, fun h => ?_⟩, ⟨fun h => sb.1 ?_, fun h => ?_⟩,
    ⟨fun h => qa.1 ?_, fun h => ?_⟩, ⟨fun h => qb.1 ?_, fun h => ?_⟩⟩
  · nlinarith
  · nlinarith [sa.2 h]
  · nlinarith
  · nlinarith [sb.2 h]
  · nlinarith
  · nlinarith [qa.2 h]
  · nlinarith
  · nlinarith [qb.2 h]

/-- The lifted fan lies in the closed shell on its side. -/
theorem liftFan_mem (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (v : EuclideanSpace ℝ (Fin 3)) :
    a ≤ ‖liftFan σ a v‖ ∧ ‖liftFan σ a v‖ ≤ 64 * a ∧ 0 ≤ σ * liftFan σ a v 2 := by
  obtain ⟨hw, hs, o1, o2, hsq⟩ := pushed_facts hσ ha v
  obtain ⟨c1, c2, -, -⟩ := fanMap_compare hσ ha hw
  have h := ((isPushPair hσ ha).le_pushSq v).2.1
  refine ⟨c1.1 (by rw [o1, hsq]; exact (le_max_left _ _).trans h),
    c2.1 (by rw [o2, hsq]; exact (le_max_right _ _).trans h), ?_⟩
  rw [liftFan, fanMap_two, mul_left_comm]
  exact mul_nonneg (div_nonneg (by norm_num [fanQ]) (sq_nonneg _)) hs

/-- The lifted fan of an interior point lies in the open shell on its side. -/
theorem liftFan_mem_open (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0) :
    a < ‖liftFan σ a v‖ ∧ ‖liftFan σ a v‖ < 64 * a ∧ 0 < σ * liftFan σ a v 2 := by
  obtain ⟨hw, hs, o1, o2, hsq⟩ := pushed_facts hσ ha v
  obtain ⟨c1, c2, c3, c4⟩ := fanMap_compare hσ ha hw
  obtain ⟨m1, m2, m3⟩ := liftFan_mem hσ ha v
  obtain ⟨p1, -, h, -⟩ := (isPushPair hσ ha).le_pushSq v
  have h' := h hv
  refine ⟨lt_of_le_of_ne m1 fun e => ?_, lt_of_le_of_ne m2 fun e => ?_, lt_of_le_of_ne m3 fun e => ?_⟩
  · have := c3.2 e.symm
    rw [o1, hsq] at this
    linarith [le_max_left (obstacle σ a v) (obstacle σ (64 * a) v)]
  · have := c4.2 e
    rw [o2, hsq] at this
    linarith [le_max_right (obstacle σ a v) (obstacle σ (64 * a) v)]
  · have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have h2 := (mul_eq_zero.1 e.symm).resolve_left hσ0
    rw [liftFan, fanMap_two, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 (div_ne_zero (by norm_num [fanQ]) (pow_ne_zero 2 (norm_ne_zero_iff.2 hw)))
    · rw [h2] at hsq
      nlinarith [sq_abs (v 2), abs_pos.2 hv]

/-- The lifted fan does not vanish. -/
theorem liftFan_ne_zero (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (v : EuclideanSpace ℝ (Fin 3)) : liftFan σ a v ≠ 0 := by
  rw [← norm_pos_iff]
  linarith [(liftFan_mem hσ ha v).1, ha.1]

/-- The lifted fan does not pass through its centre. -/
theorem liftFan_ne_centre (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (v : EuclideanSpace ℝ (Fin 3)) : liftFan σ a v ≠ centre σ := by
  intro h
  rw [liftFan, fanMap, add_eq_left] at h
  refine (pushed_facts hσ ha v).1 ?_
  have h' := (smul_eq_zero.1 h).resolve_left (by norm_num [fanQ])
  rw [← flipInversion_flipInversion (pushed σ a v), h']
  simp [flipInversion]

/-- The inversion is continuous away from the origin. -/
theorem continuousAt_fanMap {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    ContinuousAt (fanMap σ) w :=
  continuousAt_const.add ((continuousAt_const (y := 2 * fanQ)).smul
    ((((continuous_norm.continuousAt (x := w)).pow 2).inv₀
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))).smul swapNeg.continuous.continuousAt))

/-- The lifted fan is continuous. -/
theorem continuous_liftFan (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) :
    Continuous (liftFan σ a) :=
  continuous_iff_continuousAt.2 fun v => ContinuousAt.comp (g := fanMap σ)
    (continuousAt_fanMap (pushed_facts hσ ha v).1) (isPushPair hσ ha).continuous_push.continuousAt

/-- The fan is continuous. -/
theorem continuous_fan (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) :
    Continuous (fan σ a) :=
  continuous_iff_continuousAt.2 fun v => ContinuousAt.comp (g := proj)
    (contMDiffAt_proj (liftFan_ne_zero hσ ha v)).continuousAt
    (continuous_liftFan hσ ha).continuousAt

/-- The fan is injective in the open half space. -/
theorem injOn_fan (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) :
    InjOn (fan σ a) {v | 0 < σ * v 2} := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  intro v hv w hw e
  have hv2 : v 2 ≠ 0 := fun h => by simp [h] at hv
  have hw2 : w 2 ≠ 0 := fun h => by simp [h] at hw
  obtain ⟨v1, v2, -⟩ := liftFan_mem_open hσ ha hv2
  obtain ⟨w1, w2, -⟩ := liftFan_mem_open hσ ha hw2
  have e1 : liftFan σ a v = liftFan σ a w :=
    eq_of_proj_eq (liftFan_ne_zero hσ ha v) (liftFan_ne_zero hσ ha w) e (by linarith) (by linarith)
  simp only [liftFan, fanMap, add_right_inj] at e1
  have e2 := congrArg flipInversion (smul_right_injective _ (show 2 * fanQ ≠ 0 by norm_num [fanQ]) e1)
  rw [flipInversion_flipInversion, flipInversion_flipInversion] at e2
  exact (isPushPair hσ ha).injOn_push hσ0 hv hw e2

/-- The inversion about a centre has an injective differential, which takes the vertical vector
to the direction of the fan line. -/
theorem hasFDerivAt_fanMap {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fanMap σ) L w ∧ Function.Injective L ∧
        L (EuclideanSpace.single 2 1) = (2 * fanQ)⁻¹ • fanLine (centre σ) (fanMap σ w) := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have hk : (2 : ℝ) * fanQ ≠ 0 := by norm_num [fanQ]
  have h1 := (hasDerivAt_inv hn).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h2 := ((h1.fun_smul swapNeg.hasFDerivAt).const_smul (2 * fanQ)).const_add (centre σ)
  refine ⟨_, h2, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
      smul_eq_zero, hk, false_or, two_smul, smul_eq_mul] at hx
    have hx' := congrArg swapNeg hx
    simp only [map_add, map_smul, swapNeg_swapNeg, map_zero] at hx'
    have hi := congrArg (fun y => inner ℝ w y) hx'
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at hi
    have hwx : inner ℝ w x = 0 := by
      field_simp at hi
      linarith
    rw [hwx] at hx'
    simpa [hn] using hx'
  · have hT : fanMap σ w - centre σ = (2 * fanQ) • flipInversion w := add_sub_cancel_left _ _
    have he : inner ℝ w (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = w 2 := by
      simp [EuclideanSpace.inner_single_right]
    have hs : swapNeg (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
      ext i
      fin_cases i <;> simp [swapNeg_apply]
    have hf : ‖flipInversion w‖ ^ 2 = (‖w‖ ^ 2)⁻¹ := by
      rw [flipInversion, norm_smul, norm_swapNeg, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
    have h3 : ((2 * fanQ) • flipInversion w) 2 = 2 * fanQ * (‖w‖ ^ 2)⁻¹ * w 2 := by
      simp [flipInversion, swapNeg_apply, mul_assoc]
    rw [fanLine, hT, h3, norm_smul, mul_pow, hf, Real.norm_eq_abs, sq_abs, flipInversion]
    simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
      hs, he, two_smul, smul_eq_mul]
    match_scalars
    all_goals field_simp
    ring

/-- The lifted fan has at an interior point an injective differential, which takes the vertical
vector to a positive multiple of the direction of the fan line. -/
theorem fderiv_liftFan (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < σ * v 2) :
    DifferentiableAt ℝ (liftFan σ a) v ∧ Function.Injective (fderiv ℝ (liftFan σ a) v) ∧
      ∃ c : ℝ, 0 < c ∧ fderiv ℝ (liftFan σ a) v (EuclideanSpace.single 2 1) =
        c • fanLine (centre σ) (liftFan σ a v) := by
  have hv2 : v 2 ≠ 0 := fun h => by simp [h] at hv
  have hp := isPushPair hσ ha
  obtain ⟨L, hL, hLinj, hLe⟩ := hasFDerivAt_fanMap (σ := σ) (pushed_facts hσ ha v).1
  obtain ⟨c, hc, hce, hinj⟩ := hp.fderiv_push (σ := σ) hv
  have hd : DifferentiableAt ℝ (pushed σ a) v :=
    (hp.contDiffAt_push hv2).differentiableAt (by simp)
  have hcomp : HasFDerivAt (liftFan σ a) (L.comp (fderiv ℝ (pushed σ a) v)) v :=
    hL.comp v hd.hasFDerivAt
  refine ⟨hcomp.differentiableAt, ?_, c * (2 * fanQ)⁻¹, mul_pos hc (by norm_num [fanQ]), ?_⟩
  · rw [hcomp.fderiv]
    exact hLinj.comp hinj
  · rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    refine (congrArg L hce).trans ?_
    rw [map_smul, hLe, smul_smul]
    rfl

/-- The fan is smooth in the open half space, with bijective differential. -/
theorem contMDiffAt_fan (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < σ * v 2) :
    ContMDiffAt (𝓡 3) model ∞ (fan σ a) v ∧ Function.Bijective (mfderiv (𝓡 3) model (fan σ a) v) ∧
      ∀ w, mfderiv (𝓡 3) model (fan σ a) v w =
        (mfderiv (𝓡 3) model proj (liftFan σ a v) (fderiv ℝ (liftFan σ a) v w) :
          EuclideanSpace ℝ (Fin 3)) := by
  have hv2 : v 2 ≠ 0 := fun h => by simp [h] at hv
  have hw := (pushed_facts hσ ha v).1
  have hU : ContDiffAt ℝ ∞ (fanMap σ) (pushed σ a v) :=
    contDiffAt_const.add ((((contDiff_norm_sq ℝ).contDiffAt.inv
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))).smul swapNeg.contDiff.contDiffAt).const_smul _)
  have hl : ContDiffAt ℝ ∞ (liftFan σ a) v :=
    ContDiffAt.comp (g := fanMap σ) v hU ((isPushPair hσ ha).contDiffAt_push hv2)
  have hm : ContMDiffAt (𝓡 3) model ∞ (fan σ a) v :=
    ContMDiffAt.comp (g := proj) v (contMDiffAt_proj (liftFan_ne_zero hσ ha v)) hl.contMDiffAt
  obtain ⟨hd, hinj, -⟩ := fderiv_liftFan hσ ha hv
  have hc : ∀ w, mfderiv (𝓡 3) model (fan σ a) v w =
      (mfderiv (𝓡 3) model proj (liftFan σ a v) (fderiv ℝ (liftFan σ a) v w) :
        EuclideanSpace ℝ (Fin 3)) := by
    intro w
    have h : mfderiv (𝓡 3) model (fan σ a) v = _ :=
      mfderiv_comp (g := proj) v (mdifferentiableAt_proj (liftFan_ne_zero hσ ha v))
        hd.mdifferentiableAt
    rw [h, mfderiv_eq_fderiv]
    rfl
  refine ⟨hm, ?_, hc⟩
  have hb : Function.Bijective (fderiv ℝ (liftFan σ a) v) :=
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (liftFan σ a) v).toLinearMap)).1 hinj⟩
  rw [show ⇑(mfderiv (𝓡 3) model (fan σ a) v) =
    (fun w => mfderiv (𝓡 3) model proj (liftFan σ a v) w) ∘ fderiv ℝ (liftFan σ a) v from funext hc]
  exact (bijective_mfderiv_proj (liftFan_ne_zero hσ ha v)).comp hb

/-! ### The meridian disc -/

/-- The meridian disc at the radius `a`. -/
noncomputable def disc (σ ρ a : ℝ) (z : closedBall (0 : ℂ) 1) : Space :=
  proj (a • !₂[ρ * (z : ℂ).re, ρ * (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)])

/-- The direction of a point of the disc has length one. -/
theorem norm_disc_direction (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 = 1) (z : closedBall (0 : ℂ) 1) :
    ‖(!₂[ρ * (z : ℂ).re, ρ * (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h1 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h0 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [mul_pow, hσ, hρ, Real.sq_sqrt h0]
  linarith

/-- A point on the sphere of radius `a` or `64 a` on the side of the disc lies on the disc. -/
theorem proj_mem_disc (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 = 1) (ha : 0 < a)
    {u : EuclideanSpace ℝ (Fin 3)} (hn : ‖u‖ = a ∨ ‖u‖ = 64 * a) (hs : 0 ≤ σ * u 2) :
    proj u ∈ range (disc σ ρ a) := by
  have hu : 0 < ‖u‖ := by rcases hn with h | h <;> linarith
  set s := ‖u‖⁻¹ • u with hs'
  have hs1 : ‖s‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hu)
  have hsum := sum_sq_of_norm hs1
  have hre : (⟨ρ * s 0, ρ * s 1⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk]
    nlinarith [sq_nonneg (s 2)]
  refine ⟨⟨_, hre⟩, ?_⟩
  have hz : √(1 - ‖(⟨ρ * s 0, ρ * s 1⟩ : ℂ)‖ ^ 2) = σ * s 2 := by
    have h1 : (1 : ℝ) - ‖(⟨ρ * s 0, ρ * s 1⟩ : ℂ)‖ ^ 2 = (σ * s 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk, mul_pow, hσ]
      linear_combination (-(s 0) ^ 2 - (s 1) ^ 2) * hρ - hsum
    rw [h1, Real.sqrt_sq]
    show 0 ≤ σ * (‖u‖⁻¹ * u 2)
    rw [mul_left_comm]
    exact mul_nonneg (inv_nonneg.2 hu.le) hs
  have e : (!₂[ρ * (ρ * s 0), ρ * (ρ * s 1), σ * √(1 - ‖(⟨ρ * s 0, ρ * s 1⟩ : ℂ)‖ ^ 2)] :
      EuclideanSpace ℝ (Fin 3)) = s := by
    rw [hz]
    ext i
    fin_cases i <;> simp [← mul_assoc, ← sq, hσ, hρ]
  show proj (a • _) = proj u
  rw [e, hs', smul_smul]
  rcases hn with h | h
  · rw [h, mul_inv_cancel₀ ha.ne', one_smul]
  · have hu0 : u ≠ 0 := norm_pos_iff.1 hu
    rw [h, show a * (64 * a)⁻¹ = (64 : ℝ) ^ (-1 : ℤ) by rw [zpow_neg_one]; field_simp]
    exact proj_zpow_smul hu0 _

/-- A point of the open shell on the side of the disc is off the disc. -/
theorem proj_notMem_disc (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 = 1) (ha : 0 < a)
    {u : EuclideanSpace ℝ (Fin 3)} (h1 : a < ‖u‖) (h2 : ‖u‖ < 64 * a) :
    proj u ∉ range (disc σ ρ a) := by
  rintro ⟨z, hz⟩
  have hn := norm_disc_direction hσ hρ z
  set d : EuclideanSpace ℝ (Fin 3) :=
    !₂[ρ * (z : ℂ).re, ρ * (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)]
  have hd : ‖a • d‖ = a := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos ha]
  have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have e := eq_of_proj_eq (norm_pos_iff.1 (by rw [hd]; exact ha)) hu hz (by rw [hd]; linarith)
    (by rw [hd]; linarith)
  rw [← e, hd] at h1
  exact lt_irrefl _ h1

/-- The meridian disc is embedded in its solid torus and meets the other one in its boundary,
the circle of radius `a`. -/
theorem disc_facts (hσ : σ ^ 2 = 1) (hρ : ρ ^ 2 = 1) (ha : 0 < a) :
    Topology.IsEmbedding (disc σ ρ a) ∧ range (disc σ ρ a) ⊆ {p | 0 ≤ σ * height p} ∧
      (∀ z : closedBall (0 : ℂ) 1, disc σ ρ a z ∈ {p | σ * height p ≤ 0} ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → disc σ ρ a z = circleAt a ρ u := by
  set d : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3) := fun z =>
    !₂[ρ * (z : ℂ).re, ρ * (z : ℂ).im, σ * √(1 - ‖(z : ℂ)‖ ^ 2)]
  have hn : ∀ z, ‖a • d z‖ = a := fun z => by
    rw [norm_smul, norm_disc_direction hσ hρ z, mul_one, Real.norm_eq_abs, abs_of_pos ha]
  have hne : ∀ z, a • d z ≠ 0 := fun z => norm_pos_iff.1 (by rw [hn]; exact ha)
  have hh : ∀ z, σ * height (disc σ ρ a z) = √(1 - ‖(z : ℂ)‖ ^ 2) := by
    intro z
    show σ * height (proj (a • d z)) = _
    rw [height_proj (hne z), hn]
    show σ * (a⁻¹ * (a * (σ * _))) = _
    rw [← mul_assoc a⁻¹, inv_mul_cancel₀ ha.ne', one_mul, ← mul_assoc, ← sq, hσ, one_mul]
  refine ⟨?_, ?_, fun z => ?_, fun z u hzu => ?_⟩
  · have hc : Continuous (disc σ ρ a) := continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (g := proj) (f := fun z => a • d z)
        (contMDiffAt_proj (hne z)).continuousAt
        (by simp only [d]; fun_prop)
    refine (hc.isClosedEmbedding fun z w h => ?_).isEmbedding
    have e := eq_of_proj_eq (hne z) (hne w) h (by rw [hn, hn]; linarith) (by rw [hn, hn]; linarith)
    have e' := smul_right_injective _ ha.ne' e
    have hρ0 : ρ ≠ 0 := fun h0 => by rw [h0] at hρ; norm_num at hρ
    refine Subtype.ext (Complex.ext (mul_left_cancel₀ hρ0 ?_) (mul_left_cancel₀ hρ0 ?_))
    · simpa [d] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e'
    · simpa [d] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e'
  · rintro _ ⟨z, rfl⟩
    show 0 ≤ σ * height (disc σ ρ a z)
    rw [hh]
    exact Real.sqrt_nonneg _
  · have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    show σ * height (disc σ ρ a z) ≤ 0 ↔ _
    rw [hh, Real.sqrt_le_left le_rfl, zero_pow two_ne_zero]
    constructor <;> intro h <;> nlinarith [norm_nonneg (z : ℂ)]
  · show proj (a • d z) = proj (a • equator ρ u)
    simp [d, equator, hzu, Circle.norm_coe]

/-! ### The fan -/

/-- The cosine of the angle between the combing and the line of the fan through a point, times
the sign of the fan. -/
noncomputable def lineCos (σ a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  σ * inner ℝ (combing (fan σ a v)) (fanLine (centre σ) (liftFan σ a v)) /
    ‖liftFan σ a v - centre σ‖ ^ 2

/-- The length of the direction of a fan line. -/
theorem norm_fanLine (c u : EuclideanSpace ℝ (Fin 3)) : ‖fanLine c u‖ = ‖u - c‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h : ‖u - c‖ ^ 2 = (u - c) 0 ^ 2 + (u - c) 1 ^ 2 + (u - c) 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  simp only [Real.norm_eq_abs, sq_abs]
  simp [fanLine]
  simp only [PiLp.sub_apply] at h
  rw [h]
  ring

/-- The cosine is continuous. -/
theorem continuous_lineCos (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) :
    Continuous (lineCos σ a) := by
  have hL := continuous_liftFan hσ ha
  have hf : Continuous fun v => fanLine (centre σ) (liftFan σ a v) := by
    have hs : Continuous fun v => liftFan σ a v - centre σ := hL.sub continuous_const
    exact ((hs.norm.pow 2).smul continuous_const).sub
      ((continuous_const.mul ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hs)).smul hs)
  exact (continuous_const.mul ((continuous_combing.comp (continuous_fan hσ ha)).inner hf)).div
    ((hL.sub continuous_const).norm.pow 2) fun v =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (liftFan_ne_centre hσ ha v)))

/-- The cosine is less than one where the combing does not point back along the fan. -/
theorem lineCos_lt_one (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ lam : ℝ, 0 < lam →
      combing (fan σ a v) ≠ lam • σ • fanLine (centre σ) (liftFan σ a v)) :
    lineCos σ a v < 1 := by
  set L := fanLine (centre σ) (liftFan σ a v)
  set n := combing (fan σ a v)
  have hd : 0 < ‖liftFan σ a v - centre σ‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (liftFan_ne_centre hσ ha v))) 2
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hL : ‖σ • L‖ = ‖liftFan σ a v - centre σ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hσ1, one_mul, norm_fanLine]
  have hn : ‖n‖ = 1 := norm_combing _
  rw [lineCos, ← inner_smul_right, div_lt_one hd, ← hL]
  refine lt_of_le_of_ne ((real_inner_le_norm n (σ • L)).trans_eq (by rw [hn, one_mul])) fun e => ?_
  have hLpos : 0 < ‖σ • L‖ := by rw [hL]; exact hd
  have e' := (inner_eq_norm_mul_iff_real (x := n) (y := σ • L)).1 (by rw [e, hn, one_mul])
  rw [hn, one_smul] at e'
  refine h ‖σ • L‖⁻¹ (inv_pos.2 hLpos) ?_
  show n = ‖σ • L‖⁻¹ • σ • L
  calc n = ‖σ • L‖⁻¹ • (‖σ • L‖ • n) := by
        rw [smul_smul, inv_mul_cancel₀ hLpos.ne', one_smul]
    _ = _ := by rw [e']

end Kuperberg.SphereCircle
