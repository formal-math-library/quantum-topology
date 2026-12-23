/-
The arcs along which the strands of a full twist are rounded.
-/
import Canon.Lemmas.Kirby.DualHandles.SlidPolygon

/-!
# The arcs of a full twist

Under one left-handed full twist of the cylinder over the circle the strand over `(x, 0)` turns
once clockwise on its way up.  The polygon that replaces it runs through the eight vertices of a
clockwise octagon.  The smooth arc and the polygon are multiples by `x` of two loops round the
origin; a chain of seventeen straight homotopies joins the loops without coming near the origin.

## Main definitions

* `Kirby.DualHandles.Strand.twistHelix`: the vertices.
* `Kirby.DualHandles.IsTurnLoop`, `Kirby.DualHandles.turnArc`: loops and their arcs.
* `Kirby.DualHandles.twistStep`: the chain of loops.

## Main results

* `Kirby.DualHandles.IsNormal.strandArcs_turn`, `Kirby.DualHandles.isTurnLoop_step`.
* `Kirby.DualHandles.twistHelix_segment`: the last arcs are the polygons.
-/

open Real PolyLink Set
open scoped ContDiff

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ}

/-- The vertices of the strand after a left-handed full twist, from below; the first coordinate
is a multiple of ten. -/
def Strand.twistHelix (s : Strand n) : List IntPoint :=
  let x := s.x
  let d := 7 * (s.x / 10)
  [(x, 0, -800000), (x, 0, -200000), (d, -d, -150000), (0, -x, -100000), (-d, -d, -50000),
    (-x, 0, 0), (-d, d, 50000), (0, x, 100000), (d, d, 150000), (x, 0, 200000), (x, 0, 800000)]

/-- The arc over a loop round the origin, scaled to a strand. -/
def turnArc (h : ℝ → ℂ) (s : Strand n) (σ : ℝ) : R3 :=
  levelPoint (((s.x : ℝ) / 1000000) • h σ) (4 / 5 * σ)

/-- Combinations of arcs over loops are arcs over combinations. -/
theorem turnArc_combine (w : ℝ) (g h : ℝ → ℂ) (s : Strand n) (σ : ℝ) :
    (1 - w) • turnArc g s σ + w • turnArc h s σ =
      turnArc (fun t => (1 - w) • g t + w • h t) s σ := by
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [turnArc] <;> ring

/-- Loops that are one near the ends and stay between the radii `3/4` and `1`. -/
structure IsTurnLoop (h : ℝ → ℂ) : Prop where
  /-- The loop is continuous. -/
  continuous : Continuous h
  /-- It is one near the ends. -/
  ends : ∀ σ, 3 / 4 ≤ |σ| → h σ = 1
  /-- It stays away from the origin, inside the unit disc. -/
  radius : ∀ σ, ‖h σ‖ ∈ Icc (3 / 4 : ℝ) 1

/-- The arcs over a loop may replace the strands. -/
theorem IsNormal.strandArcs_turn {u : Fin (n + 1) → List IntPoint} {strands : List (Strand n)}
    (hu : IsNormal u strands) {h : ℝ → ℂ} (hh : IsTurnLoop h) :
    StrandArcs strands (turnArc h) := by
  have hx : ∀ s ∈ strands, (535 / 1000 : ℝ) ≤ (s.x : ℝ) / 1000000 ∧
      (s.x : ℝ) / 1000000 ≤ 545 / 1000 := fun s hs => by
    have h1 : (535000 : ℝ) ≤ s.x := by exact_mod_cast (hu.strand_mem s hs).1.1
    have h2 : (s.x : ℝ) ≤ 545000 := by exact_mod_cast (hu.strand_mem s hs).1.2
    constructor <;> linarith
  refine ⟨fun s _ => ?_, fun s _ σ a _ => ?_, fun s _ => ⟨4 / 5, by norm_num,
    fun σ σ' _ _ _ => le_of_eq (by simp [turnArc]; ring)⟩, fun s hs σ _ => ?_,
    fun s hs s' hs' σ σ' _ _ e => ?_⟩
  · have h1 := Complex.continuous_re.comp hh.continuous
    have h2 := Complex.continuous_im.comp hh.continuous
    simp only [Function.comp_def] at h1 h2
    unfold turnArc levelPoint
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    fun_prop
  · rw [turnArc, hh.ends σ a]
    refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [vertPoint]
  · rw [← norm_sq_horiz, turnArc, horiz_levelPoint, norm_smul,
      Real.norm_of_nonneg (by linarith [(hx s hs).1])]
    obtain ⟨h1, h2⟩ := hh.radius σ
    have lo := mul_le_mul (hx s hs).1 h1 (by norm_num) (by linarith [(hx s hs).1])
    have hi := mul_le_mul (hx s hs).2 h2 (norm_nonneg _) (by norm_num)
    constructor <;> nlinarith
  · obtain rfl : σ = σ' := by
      have := congrArg (fun p : R3 => p 2) e
      simp [turnArc] at this
      linarith
    have e' := congrArg horiz e
    simp only [turnArc, horiz_levelPoint] at e'
    have hne : h σ ≠ 0 := fun h0 => by
      have := (hh.radius σ).1
      rw [h0, norm_zero] at this
      linarith
    refine hu.strand_eq hs hs' ?_
    have e'' := smul_left_injective ℝ hne e'
    exact_mod_cast (by linarith : (s.x : ℝ) = s'.x)

/-- A pairing of at least `3/4` with a unit keeps away from the origin. -/
theorem three_quarters_le_norm {p : ℂ} {φ : ℝ} (h : 3 / 4 ≤ planeDot p (unitDir φ)) :
    3 / 4 ≤ ‖p‖ := by
  have := (le_abs_self _).trans (abs_planeDot_le p (unitDir φ))
  rw [norm_unitDir, mul_one] at this
  linarith

/-! ### The angles -/

/-- The angle of the twist at a level: that of the cylinder twist over the heights `|z| ≤ 3/5`. -/
def twistAngle (σ : ℝ) : ℝ := 2 * π * smoothTransition ((4 / 3 * σ + 1) / 2)

/-- The angles lie between zero and one turn. -/
theorem angle_mem (σ : ℝ) :
    twistAngle σ ∈ Icc (0 : ℝ) (2 * π) ∧ rampAngle σ ∈ Icc (0 : ℝ) (2 * π) := by
  refine ⟨⟨mul_nonneg two_pi_pos.le (smoothTransition.nonneg _), ?_⟩,
    ⟨mul_nonneg two_pi_pos.le (le_max_left _ _), ?_⟩⟩
  · exact mul_le_of_le_one_right two_pi_pos.le (smoothTransition.le_one _)
  · exact mul_le_of_le_one_right two_pi_pos.le (max_le zero_le_one (min_le_left _ _))

/-- Near the ends both angles are zero or one turn. -/
theorem angle_ends {σ : ℝ} (h : 3 / 4 ≤ |σ|) :
    (twistAngle σ = 0 ∧ rampAngle σ = 0) ∨ (twistAngle σ = 2 * π ∧ rampAngle σ = 2 * π) := by
  rcases le_abs.1 h with h | h
  · refine Or.inr ⟨?_, ?_⟩
    · rw [twistAngle, smoothTransition.one_of_one_le (by linarith), mul_one]
    · rw [rampAngle, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · refine Or.inl ⟨?_, ?_⟩
    · rw [twistAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · rw [rampAngle, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

/-- The smooth loop of the twist. -/
def twistLoop (σ : ℝ) : ℂ := unitDir (-twistAngle σ)

/-- The smooth arcs are smooth. -/
theorem contDiff_turnArc_twistLoop (s : Strand n) : ContDiff ℝ ∞ (turnArc twistLoop s) := by
  have ha : ContDiff ℝ ∞ twistAngle :=
    contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · simpa [turnArc, twistLoop, unitDir] using contDiff_const.mul (Real.contDiff_cos.comp ha)
  · simpa [turnArc, twistLoop, unitDir] using
      (contDiff_const (c := (s.x : ℝ) / 1000000)).mul (Real.contDiff_sin.comp ha) |>.neg
  · simpa [turnArc] using (contDiff_const (c := (4 / 5 : ℝ))).mul (contDiff_id (𝕜 := ℝ) (E := ℝ))

/-! ### The octagon -/

/-- The vertices of the clockwise octagon. -/
def octVertex : ℕ → ℂ
  | 1 => ⟨7 / 10, -(7 / 10)⟩
  | 2 => ⟨0, -1⟩
  | 3 => ⟨-(7 / 10), -(7 / 10)⟩
  | 4 => ⟨-1, 0⟩
  | 5 => ⟨-(7 / 10), 7 / 10⟩
  | 6 => ⟨0, 1⟩
  | 7 => ⟨7 / 10, 7 / 10⟩
  | _ => 1

/-- The loop round the octagon. -/
def octLoop (σ : ℝ) : ℂ :=
  octVertex 0 + ∑ k ∈ Finset.range 8,
    max 0 (min 1 (16 * σ + 4 - k)) • (octVertex (k + 1) - octVertex k)

/-- The loop round the octagon is continuous. -/
theorem continuous_octLoop : Continuous octLoop := by
  unfold octLoop
  fun_prop

/-- The vertices point along the multiples of an eighth of a turn. -/
theorem exists_octVertex_eq {k : ℕ} (hk : k ≤ 8) :
    ∃ ρ ∈ Icc (49 / 50 : ℝ) 1, octVertex k = ρ • unitDir (-(k * (π / 4))) := by
  have h2 : √(2 : ℝ) ∈ Icc (7 / 5 : ℝ) (10 / 7) :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨if Even k then 1 else 7 / 10 * √2, ?_, ?_⟩
  · split_ifs
    · norm_num
    · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · have hω : unitDir (-(π / 4)) ^ 2 = -Complex.I := by
      rw [← unitDir_natCast_mul, show ((2 : ℕ) : ℝ) * -(π / 4) = -(π / 2) by push_cast; ring]
      simp [unitDir, Complex.ext_iff]
    rw [← mul_neg, unitDir_natCast_mul,
      show unitDir (-(π / 4)) ^ k = (-Complex.I) ^ (k / 2) * unitDir (-(π / 4)) ^ (k % 2) by
        rw [← hω, ← pow_mul, ← pow_add, Nat.div_add_mod]]
    interval_cases k <;>
      simp [octVertex, unitDir, pow_succ, Nat.even_iff, Complex.ext_iff] <;>
      linarith [hs]

/-- Near the ends the octagon is at its first vertex. -/
theorem octLoop_of_le_abs {σ : ℝ} (h : 1 / 4 ≤ |σ|) : octLoop σ = 1 := by
  rw [octLoop]
  rcases le_abs.1 h with h | h
  · rw [Finset.sum_congr rfl fun k hk => by
      have : (k : ℝ) + 1 ≤ 8 := by exact_mod_cast Finset.mem_range.1 hk
      rw [min_eq_left (by linarith : (1 : ℝ) ≤ 16 * σ + 4 - k), max_eq_right zero_le_one,
        one_smul],
      Finset.sum_range_sub]
    simp [octVertex]
  · rw [Finset.sum_eq_zero fun k _ => ?_, add_zero]
    · rfl
    rw [max_eq_left ((min_le_right _ _).trans ?_), zero_smul]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The octagon points along the angle of the ramp and stays in the unit disc. -/
theorem le_planeDot_octLoop (σ : ℝ) :
    9 / 10 ≤ planeDot (octLoop σ) (unitDir (-rampAngle σ)) ∧ ‖octLoop σ‖ ≤ 1 := by
  obtain ⟨k, hk, u, hu, hV, hr⟩ := exists_clamp_segment σ
  obtain ⟨ρ, hρ, eρ⟩ := exists_octVertex_eq hk.le
  obtain ⟨ρ', hρ', eρ'⟩ := exists_octVertex_eq (show k + 1 ≤ 8 from hk)
  have e : octLoop σ = (1 - u) • (ρ • unitDir (-(k * (π / 4)))) +
      u • (ρ' • unitDir (-((k + 1 : ℕ) * (π / 4)))) := by
    rw [← eρ, ← eρ']
    exact hV octVertex
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  refine ⟨?_, ?_⟩
  · rw [e, planeDot_add, planeDot_smul, planeDot_smul, planeDot_smul, planeDot_smul,
      planeDot_unitDir, planeDot_unitDir, hr]
    set y := u * (π / 4)
    set y' := (1 - u) * (π / 4)
    have e1 : -((k : ℝ) * (π / 4)) - -((k + u) * (π / 4)) = y := by simp only [y]; ring
    have e2 : -(((k + 1 : ℕ) : ℝ) * (π / 4)) - -((k + u) * (π / 4)) = -y' := by
      simp only [y']; push_cast; ring
    rw [e1, e2, Real.cos_neg]
    have hπ : (π / 4) ^ 2 ≤ 63 / 100 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have c1 : 1 - u ^ 2 * (63 / 200) ≤ cos y := le_trans (by
      simp only [y]
      nlinarith [mul_le_mul_of_nonneg_left hπ (sq_nonneg u)])
      (Real.one_sub_sq_div_two_le_cos (x := y))
    have c2 : 1 - (1 - u) ^ 2 * (63 / 200) ≤ cos y' := le_trans (by
      simp only [y']
      nlinarith [mul_le_mul_of_nonneg_left hπ (sq_nonneg (1 - u))])
      (Real.one_sub_sq_div_two_le_cos (x := y'))
    have q1 : (0 : ℝ) ≤ 1 - u ^ 2 * (63 / 200) := by nlinarith [hu.2]
    have q2 : (0 : ℝ) ≤ 1 - (1 - u) ^ 2 * (63 / 200) := by nlinarith
    have d1 := mul_le_mul hρ.1 c1 q1 (by linarith [hρ.1])
    have d2 := mul_le_mul hρ'.1 c2 q2 (by linarith [hρ'.1])
    nlinarith [mul_le_mul_of_nonneg_left d1 hu1, mul_le_mul_of_nonneg_left d2 hu0,
      sq_nonneg (2 * u - 1)]
  · rw [e]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg hu1,
      Real.norm_of_nonneg hu0, Real.norm_of_nonneg (le_trans (by norm_num) hρ.1),
      Real.norm_of_nonneg (le_trans (by norm_num) hρ'.1)]
    nlinarith [mul_le_mul_of_nonneg_left hρ.2 hu1, mul_le_mul_of_nonneg_left hρ'.2 hu0]

/-! ### The chain of loops -/

/-- The `j`-th loop: for `j ≤ 16` directions between the two angles, then the octagon. -/
def twistStep (j : ℕ) (σ : ℝ) : ℂ :=
  if j ≤ 16 then unitDir (-((1 - (j : ℝ) / 16) * twistAngle σ + (j : ℝ) / 16 * rampAngle σ))
  else octLoop σ

/-- The chain starts at the smooth loop. -/
theorem twistStep_zero : twistStep 0 = twistLoop := by
  funext σ
  simp [twistStep, twistLoop]

/-- It ends at the octagon. -/
theorem twistStep_last : twistStep 17 = octLoop := by
  funext σ
  simp [twistStep]

/-- The loops of the chain are continuous. -/
theorem continuous_twistStep (j : ℕ) : Continuous (twistStep j) := by
  unfold twistStep
  by_cases h : j ≤ 16
  · simp only [if_pos h]
    have hu : Continuous unitDir := by
      have : unitDir = fun φ => (cos φ : ℂ) + (sin φ : ℂ) * Complex.I := by
        funext φ
        apply Complex.ext <;> simp [unitDir, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      rw [this]
      fun_prop
    have ha : Continuous twistAngle :=
      continuous_const.mul (smoothTransition.continuous.comp (by fun_prop))
    exact hu.comp ((continuous_const.mul ha).add (continuous_const.mul continuous_rampAngle)).neg
  · simp only [if_neg h]
    exact continuous_octLoop

/-- The loops of the chain are one near the ends. -/
theorem twistStep_of_le_abs (j : ℕ) {σ : ℝ} (h : 3 / 4 ≤ |σ|) : twistStep j σ = 1 := by
  unfold twistStep
  split_ifs
  · rcases angle_ends h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · simp [unitDir, Complex.ext_iff]
    · rw [show -((1 - (j : ℝ) / 16) * (2 * π) + (j : ℝ) / 16 * (2 * π)) = -(2 * π) by ring]
      simp [unitDir, Complex.ext_iff]
  · exact octLoop_of_le_abs (le_trans (by norm_num) h)

/-- **A step of the chain** is a family of loops. -/
theorem isTurnLoop_step {j : ℕ} (hj : j ≤ 16) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsTurnLoop fun σ => (1 - w) • twistStep j σ + w • twistStep (j + 1) σ := by
  refine ⟨((continuous_twistStep j).const_smul (1 - w)).add
    ((continuous_twistStep (j + 1)).const_smul w),
    fun σ h => by rw [twistStep_of_le_abs j h, twistStep_of_le_abs _ h, ← add_smul,
      sub_add_cancel, one_smul], fun σ => ?_⟩
  have hw0 := hw.1
  have hw1 : 0 ≤ 1 - w := by linarith [hw.2]
  set φ := -((1 - (j : ℝ) / 16) * twistAngle σ + (j : ℝ) / 16 * rampAngle σ) with hφ
  have e : twistStep j σ = unitDir φ := by simp [twistStep, hj, hφ]
  have key : 3 / 4 ≤ planeDot (twistStep (j + 1) σ) (unitDir φ) ∧ ‖twistStep (j + 1) σ‖ ≤ 1 := by
    rcases hj.eq_or_lt with rfl | hlt
    · rw [show twistStep (16 + 1) σ = octLoop σ by simp [twistStep],
        show φ = -rampAngle σ by rw [hφ]; norm_num]
      exact ⟨le_trans (by norm_num) (le_planeDot_octLoop σ).1, (le_planeDot_octLoop σ).2⟩
    · rw [twistStep, if_pos (Nat.succ_le_of_lt hlt), norm_unitDir, planeDot_unitDir]
      refine ⟨?_, le_rfl⟩
      push_cast
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := angle_mem σ
      have hd : |(twistAngle σ - rampAngle σ) / 16| ≤ 2 / 5 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), div_le_iff₀ (by norm_num), abs_le]
        constructor <;> linarith [Real.pi_lt_d2]
      refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos (x := _))
      rw [hφ, show -((1 - ((j : ℝ) + 1) / 16) * twistAngle σ + ((j : ℝ) + 1) / 16 * rampAngle σ) -
        -((1 - (j : ℝ) / 16) * twistAngle σ + (j : ℝ) / 16 * rampAngle σ) =
          (twistAngle σ - rampAngle σ) / 16 by ring]
      have := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs] at this
      linarith
  refine ⟨three_quarters_le_norm (φ := φ) ?_, ?_⟩
  · rw [e, planeDot_add, planeDot_smul, planeDot_smul, planeDot_unitDir, sub_self, Real.cos_zero]
    nlinarith [mul_le_mul_of_nonneg_left key.1 hw0]
  · refine (norm_add_le _ _).trans ?_
    rw [e, norm_smul, norm_smul, norm_unitDir, Real.norm_of_nonneg hw1, Real.norm_of_nonneg hw0]
    nlinarith [mul_le_mul_of_nonneg_left key.2 hw0]

/-- The arcs over the octagon are the polygons. -/
theorem twistHelix_segment (s : Strand n) (hx : 10 ∣ s.x) {j : ℕ} (hj : j < 10) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    turnArc octLoop s ((1 - u) * (2 * cutFrac j - 1) + u * (2 * cutFrac (j + 1) - 1)) =
      (1 - u) • intPoint (s.twistHelix.getD j (0, 0, 0)) +
        u • intPoint (s.twistHelix.getD (j + 1) (0, 0, 0)) := by
  have hd : ((s.x / 10 : ℤ) : ℝ) = (s.x : ℝ) / 10 := by
    rw [Int.cast_div hx (by norm_num)]
    norm_num
  have hvert : ∀ i ≤ 10, intPoint (s.twistHelix.getD i (0, 0, 0)) =
      levelPoint (((s.x : ℝ) / 1000000) • octVertex (min (i - 1) 8))
        (4 / 5 * (2 * cutFrac i - 1)) := by
    intro i hi
    interval_cases i <;> refine PolyLink.ext3 ?_ ?_ ?_ <;>
      simp [Strand.twistHelix, octVertex, cutFrac, intPoint, hd] <;> ring
  rw [hvert j hj.le, hvert (j + 1) hj, Nat.add_sub_cancel]
  set σ := (1 - u) * (2 * cutFrac j - 1) + u * (2 * cutFrac (j + 1) - 1) with hσ
  have hh : octLoop σ =
      (1 - u) • octVertex (min (j - 1) 8) + u • octVertex (min j 8) := by
    have hv : ∀ i, (i = 0 ∨ i = 8) → octVertex i = 1 := fun i hi => by
      rcases hi with rfl | rfl <;> rfl
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [octLoop_of_le_abs, show min (0 - 1) 8 = 0 from rfl,
        hv _ (Or.inl rfl), ← add_smul, sub_add_cancel, one_smul]
      refine le_abs.2 (Or.inr ?_)
      rw [hσ, cutFrac_zero, show cutFrac (0 + 1) = 3 / 8 by norm_num [cutFrac]]
      linarith [hu.1, hu.2]
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj9
    · rw [octLoop_of_le_abs, show min (9 - 1) 8 = 8 from rfl, show min 9 8 = 8 from rfl,
        hv _ (Or.inr rfl), ← add_smul, sub_add_cancel, one_smul]
      refine le_abs.2 (Or.inl ?_)
      rw [hσ, cutFrac_ten, show cutFrac 9 = 5 / 8 by norm_num [cutFrac]]
      linarith [hu.1, hu.2]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [min_eq_left (by omega : k + 1 - 1 ≤ 8), min_eq_left (by omega : k + 1 ≤ 8),
      Nat.add_sub_cancel, octLoop]
    have ht : 16 * σ + 4 = k + u := by
      rw [hσ, show cutFrac (k + 1) = 3 / 8 + (k : ℝ) / 32 by
          rw [cutFrac, if_neg (by omega), if_neg (by omega)]; push_cast; ring,
        show cutFrac (k + 1 + 1) = 3 / 8 + ((k : ℝ) + 1) / 32 by
          rw [cutFrac, if_neg (by omega), if_neg (by omega)]; push_cast; ring]
      ring
    refine sum_clamp_eq octVertex (by omega) ?_ (fun i hi => ?_) (fun i hi _ => ?_)
    · rw [ht, add_sub_cancel_left, min_eq_right hu.2, max_eq_right hu.1]
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      rw [ht, min_eq_left (by linarith [hu.1]), max_eq_right zero_le_one]
    · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hi
      rw [ht, max_eq_left ((min_le_right _ _).trans (by linarith [hu.2]))]
  refine PolyLink.ext3 ?_ ?_ ?_
  · simp [turnArc, hh]
    ring
  · simp [turnArc, hh]
    ring
  · simp [turnArc, hσ]
    ring

end Kirby.DualHandles

end
