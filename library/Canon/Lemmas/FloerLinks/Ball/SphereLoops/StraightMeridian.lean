/-
Small loops of points round a straight strand, as turned arcs.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Interface
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PoleChange
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PoleMotion
import Canon.Lemmas.QuantumTrace.Unique.SmoothAngle
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Loops round a straight strand

A link meets the closed unit ball in the vertical diameter.  Seen from a point `v` near the
origin, the strand is a large circle; when `v` turns once about the axis the views deform, by
holding back the rest of the link and undoing an affine map, to one full turn of an arc outside
the ball.  So when turned arcs are forgotten, so is every loop of points of the ball off the axis.

## Main definitions and results

* `FloerLinks.SphereLoops.IsStraight`: the normal form of the link;
* `FloerLinks.SphereLoops.sphereTurn_stereoInv`: a point seen from a point of space;
* `FloerLinks.SphereLoops.forgotten_of_straight`.
-/

open scoped Manifold ContDiff RealInnerProductSpace Real
open Knot Metric Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The link meets the closed unit ball in one strand, the vertical diameter. -/
structure IsStraight {n : ℕ} (K : Link (𝓡 3) E₃ n) (i : Fin n) (a b : ℝ) : Prop where
  lt : a < b
  lt_period : b < a + 2 * π
  line : ∀ θ ∈ Icc a b, K i θ 0 = 0 ∧ K i θ 1 = 0
  start : ‖K i a‖ = 1
  finish : ‖K i b‖ = 1
  inside : ∀ θ ∈ Ioo a b, ‖K i θ‖ < 1
  outside : ∀ j θ, OffArc i a b j θ → 1 ≤ ‖K j θ‖

/-- The affine map that the point seen from `v` differs by from the inversion about `v`. -/
def blowUp (v x : E₃) : E₃ :=
  (1 - ‖v‖ ^ 2) • x + (2 * ⟪v, x⟫) • v +
    (2 : ℝ) • !₂[v 1 * x 2 - v 2 * x 1, v 2 * x 0 - v 0 * x 2, v 0 * x 1 - v 1 * x 0] - v

/-- About the origin the affine map is the identity. -/
theorem blowUp_zero (x : E₃) : blowUp 0 x = x := by
  ext i
  fin_cases i <;> simp [blowUp]

/-- **A point seen from another point of space.** -/
theorem sphereTurn_stereoInv {v y : E₃} (h : y ≠ v) :
    Lasagna.Pole.sphereTurn (stereoInv v) (stereoInv y) =
      stereoInv (blowUp v (antipode (y - v))) := by
  set W : E₄ := Lasagna.Pole.mulConj (stereoInv v : E₄) (stereoInv y : E₄) with hW
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := norm_sq_eq_sum_three v
  have hy : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := norm_sq_eq_sum_three y
  have hd : ‖y - v‖ ^ 2 = (y 0 - v 0) ^ 2 + (y 1 - v 1) ^ 2 + (y 2 - v 2) ^ 2 := by
    simpa using norm_sq_eq_sum_three (y - v)
  have hd0 : ‖y - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h))
  have hv0 : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  have hy0 : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  have h3 : 1 - W 3 = 2 * ‖y - v‖ ^ 2 / ((‖v‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1)) := by
    rw [hW, stereoInv_apply, stereoInv_apply]
    simp [Lasagna.Pole.mulConj]
    rw [eq_div_iff (mul_ne_zero hv0 hy0)]
    field_simp
    rw [hv, hy, hd]
    ring
  refine Subtype.ext ?_
  rw [Lasagna.Pole.coe_sphereTurn, ← hW]
  have hne : W 3 ≠ 1 := fun e => by
    rw [e, sub_self] at h3
    exact hd0 (by
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h3.symm).resolve_right (mul_ne_zero hv0 hy0)) with
        h' | h'
      · norm_num at h'
      · exact h')
  have hn : ‖W‖ = 1 := by
    rw [hW, Lasagna.Pole.norm_mulConj, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]
  rw [← stereoInv_stereoProj hn hne]
  refine congrArg (fun z => (stereoInv z : E₄)) ?_
  unfold stereoProj
  rw [h3]
  ext i
  simp only [blowUp, antipode, PiLp.inner_apply, Fin.sum_univ_three, hW, stereoInv_apply]
  fin_cases i <;> simp [Lasagna.Pole.mulConj] <;> field_simp <;>
    rw [div_sub' hd0, div_left_inj' hd0, hv, hy, hd] <;> ring

/-- The affine maps as a motion over points of the open ball. -/
def blowMotion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (v : P → E₃)
    (hv : ContDiff ℝ ∞ v) (hlt : ∀ p, ‖v p‖ < 1) : Lasagna.SpaceMotion P :=
  have hadd : ∀ p (x y : E₃), blowUp (v p) (x + y) + blowUp (v p) 0 =
      blowUp (v p) x + blowUp (v p) y := fun p x y => by
    ext i
    fin_cases i <;> simp [blowUp, inner_add_right] <;> ring
  have hker : ∀ p (u : E₃), blowUp (v p) u = blowUp (v p) 0 → u = 0 := fun p u h => by
    have h' : ∀ i, blowUp (v p) u i = blowUp (v p) 0 i := fun i => by rw [h]
    have c0 := h' 0; have c1 := h' 1; have c2 := h' 2
    have hq := norm_sq_eq_sum_three (v p)
    have hu := norm_sq_eq_sum_three u
    have hl : ‖v p‖ ^ 2 < 1 := by nlinarith [hlt p, norm_nonneg (v p)]
    simp [blowUp, PiLp.inner_apply, Fin.sum_univ_three] at c0 c1 c2
    have hdot : v p 0 * u 0 + v p 1 * u 1 + v p 2 * u 2 = 0 := by
      have : (1 + ‖v p‖ ^ 2) * (v p 0 * u 0 + v p 1 * u 1 + v p 2 * u 2) = 0 := by
        rw [hq]
        linear_combination (norm := skip) v p 0 * c0 + v p 1 * c1 + v p 2 * c2
        rw [hq]; ring
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have : (1 - ‖v p‖ ^ 2) * ‖u‖ ^ 2 = 0 := by
      rw [hu]
      linear_combination u 0 * c0 + u 1 * c1 + u 2 * c2 -
        2 * (v p 0 * u 0 + v p 1 * u 1 + v p 2 * u 2) * hdot
    simpa using (mul_eq_zero.1 this).resolve_left (by linarith)
  { toFun := fun p x => blowUp (v p) x
    contDiff' := by
      have hc : ∀ i, ContDiff ℝ ∞ fun q : P × E₃ => v q.1 i := fun i =>
        (contDiff_euclidean.1 hv i).comp contDiff_fst
      have hx : ∀ i, ContDiff ℝ ∞ fun q : P × E₃ => q.2 i := fun i =>
        contDiff_euclidean.1 contDiff_snd i
      rw [contDiff_euclidean]
      intro i
      simp only [blowUp, norm_sq_eq_sum_three, PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> simp <;> fun_prop
    injective' := fun p x y h => by
      dsimp only at h
      rw [← sub_eq_zero]
      refine hker p _ ?_
      have := hadd p (x - y) y
      rw [sub_add_cancel, h] at this
      exact add_right_cancel (this.symm.trans (add_comm _ _))
    fderiv_injective' := fun p x => by
      let A : E₃ →ₗ[ℝ] E₃ :=
        { toFun := fun u => blowUp (v p) u - blowUp (v p) 0
          map_add' := fun u u' => by
            rw [eq_sub_of_add_eq (hadd p u u')]
            abel
          map_smul' := fun c u => by
            ext i
            fin_cases i <;> simp [blowUp, inner_smul_right] <;> ring }
      let A' := LinearMap.toContinuousLinearMap A
      have : (fun u => blowUp (v p) u) = fun u => A' u + blowUp (v p) 0 := funext fun u => by
        simp [A', A]
      rw [this, fderiv_add_const, A'.fderiv]
      intro u u' e
      rw [← sub_eq_zero]
      refine hker p _ (sub_eq_zero.1 ?_)
      show A (u - u') = 0
      rw [map_sub, sub_eq_zero]
      exact e }

/-- A bump at the origin supported in the closed unit ball. -/
def pushWeight (y : E₃) : ℝ := expNegInvGlue (1 - ‖y‖ ^ 2) / expNegInvGlue 1

/-- The bump is smooth. -/
theorem contDiff_pushWeight : ContDiff ℝ ∞ pushWeight :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))).div_const _

/-- The bump is not negative. -/
theorem pushWeight_nonneg (y : E₃) : 0 ≤ pushWeight y :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- The bump is at most one. -/
theorem pushWeight_le_one (y : E₃) : pushWeight y ≤ 1 := by
  rw [pushWeight, div_le_one (expNegInvGlue.pos_of_pos one_pos)]
  exact expNegInvGlue.monotone (by nlinarith [norm_nonneg y])

/-- The bump is one at the origin. -/
theorem pushWeight_zero : pushWeight 0 = 1 := by
  simp [pushWeight, (expNegInvGlue.pos_of_pos one_pos).ne']

/-- The bump vanishes outside the open ball. -/
theorem pushWeight_of_one_le {y : E₃} (h : 1 ≤ ‖y‖) : pushWeight y = 0 := by
  rw [pushWeight, expNegInvGlue.zero_of_nonpos (by nlinarith), zero_div]

/-- The bump is positive in the open ball. -/
theorem pushWeight_pos {y : E₃} (h : ‖y‖ < 1) : 0 < pushWeight y :=
  div_pos (expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg y]))
    (expNegInvGlue.pos_of_pos one_pos)

/-- The bump falls with the distance from the origin. -/
theorem pushWeight_antitone {y y' : E₃} (h : ‖y‖ ≤ ‖y'‖) : pushWeight y' ≤ pushWeight y :=
  div_le_div_of_nonneg_right (expNegInvGlue.monotone (by nlinarith [norm_nonneg y]))
    (expNegInvGlue.nonneg _)

/-- Some radius is so small that pushing by it is injective and keeps the strand in the ball. -/
theorem exists_radius : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    (∀ y : E₃, ‖y‖ < 1 → ‖y‖ ^ 2 + ρ ^ 2 * pushWeight y ^ 2 < 1) ∧
    ∀ y y' : E₃, ρ * |pushWeight y - pushWeight y'| ≤ ‖y - y'‖ / 2 := by
  have hs : HasCompactSupport pushWeight :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E₃) 1) fun y hy =>
      pushWeight_of_one_le (by simpa using (not_le.1 fun h => hy (by simpa using h)).le)
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K pushWeight :=
    ContDiff.lipschitzWith_of_hasCompactSupport hs (contDiff_pushWeight.of_le (by simp)) one_ne_zero
  set e : ℝ := expNegInvGlue 1 with he
  have he0 : 0 < e := expNegInvGlue.pos_of_pos one_pos
  refine ⟨min (min (1 / 2) (e / 2)) (1 / (2 * (K + 1))), by positivity, ?_, ?_, ?_⟩
  · linarith [min_le_left (min (1 / 2) (e / 2)) (1 / (2 * ((K : ℝ) + 1))),
      min_le_left (1 / 2 : ℝ) (e / 2)]
  · intro y hy
    set ρ := min (min (1 / 2) (e / 2)) (1 / (2 * ((K : ℝ) + 1)))
    have hρ : ρ ≤ e / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hρ0 : 0 ≤ ρ := by positivity
    set u := 1 - ‖y‖ ^ 2 with hu
    have hu0 : 0 < u := by nlinarith [norm_nonneg y]
    have hu1 : u ≤ 1 := by nlinarith [norm_nonneg y]
    have hE : expNegInvGlue u ≤ u := by
      rw [expNegInvGlue, if_neg (not_le.2 hu0)]
      have := Real.add_one_le_exp u⁻¹
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hu0]
      linarith
    have hg : ρ * pushWeight y ≤ u / 2 := by
      rw [pushWeight, ← he, ← hu, ← mul_div_assoc, div_le_iff₀ he0]
      nlinarith [expNegInvGlue.nonneg u]
    have hg0 : 0 ≤ ρ * pushWeight y := mul_nonneg hρ0 (pushWeight_nonneg y)
    nlinarith
  · intro y y'
    have h := hK.dist_le_mul y y'
    rw [Real.dist_eq, dist_eq_norm] at h
    calc _ ≤ 1 / (2 * ((K : ℝ) + 1)) * ((K + 1) * ‖y - y'‖) := by
            refine mul_le_mul (min_le_right _ _) (h.trans ?_) (abs_nonneg _) (by positivity)
            nlinarith [norm_nonneg (y - y')]
      _ = _ := by field_simp

/-- The push by `c y • v`, a motion while the push is small. -/
def pushMotion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (v : P → E₃)
    (hv : ContDiff ℝ ∞ v) (c : P × E₃ → ℝ) (hc : ContDiff ℝ ∞ c)
    (hlip : ∀ p y y', ‖v p‖ * |c (p, y) - c (p, y')| ≤ ‖y - y'‖ / 2) : Lasagna.SpaceMotion P where
  toFun p y := y - c (p, y) • v p
  contDiff' := contDiff_snd.sub (hc.smul (hv.comp contDiff_fst))
  injective' p y y' h := by
    have h' : y - y' = (c (p, y) - c (p, y')) • v p := by
      rw [sub_smul]
      exact sub_eq_sub_iff_sub_eq_sub.1 h
    have := hlip p y y'
    rw [h', norm_smul, Real.norm_eq_abs, mul_comm] at this
    rw [← sub_eq_zero, h', ← norm_eq_zero, norm_smul, Real.norm_eq_abs]
    linarith [mul_nonneg (abs_nonneg (c (p, y) - c (p, y'))) (norm_nonneg (v p))]
  fderiv_injective' p y := by
    have hcy : ContDiff ℝ ∞ fun y => c (p, y) := hc.comp (contDiff_const.prodMk contDiff_id)
    have hd : HasFDerivAt (fun y => y - c (p, y) • v p)
        (ContinuousLinearMap.id ℝ E₃ - (fderiv ℝ (fun y => c (p, y)) y).smulRight (v p)) y :=
      (hasFDerivAt_id y).sub ((hcy.differentiable (by simp) y).hasFDerivAt.smul_const (v p))
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have hu' : u = fderiv ℝ (fun y => c (p, y)) y u • v p := by simpa [sub_eq_zero] using hu
    have key : ‖fderiv ℝ (fun y => c (p, y)) y u‖ * ‖v p‖ ≤ ‖u‖ / 2 := by
      rcases eq_or_ne (v p) 0 with hv0 | hv0
      · simp only [hv0, norm_zero, mul_zero]; positivity
      have hpos : 0 < ‖v p‖ := norm_pos_iff.2 hv0
      have hL : LipschitzWith (Real.toNNReal (1 / (2 * ‖v p‖))) fun y => c (p, y) :=
        LipschitzWith.of_dist_le_mul fun a b => by
          rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div,
            le_div_iff₀ (by positivity)]
          linarith [hlip p a b]
      have := (ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL (x₀ := y)) (norm_nonneg u))
      rw [Real.coe_toNNReal _ (by positivity)] at this
      calc _ ≤ 1 / (2 * ‖v p‖) * ‖u‖ * ‖v p‖ := mul_le_mul_of_nonneg_right this hpos.le
        _ = _ := by field_simp
    have e := congrArg norm hu'
    rw [norm_smul] at e
    rw [← norm_eq_zero]
    linarith [norm_nonneg u]

/-- The point of the circle of radius `ρ` about the axis at the time `t`. -/
def circlePoint (ρ t : ℝ) : E₃ := ρ • Lasagna.turnColumn (2 * π * t)

/-- The circle has radius `ρ`. -/
theorem norm_circlePoint {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : ‖circlePoint ρ t‖ = ρ := by
  rw [circlePoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
  have : ‖Lasagna.turnColumn (2 * π * t)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_three]
    simp [Lasagna.turnColumn]
  rw [this, mul_one]

/-- The circle is smooth. -/
theorem contDiff_circlePoint (ρ : ℝ) : ContDiff ℝ ∞ (circlePoint ρ) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [circlePoint, Lasagna.turnColumn] <;> fun_prop

/-- The circle is passed once in each unit of time. -/
theorem circlePoint_int (ρ : ℝ) (t : ℝ) (m : ℤ) : circlePoint ρ (t + m) = circlePoint ρ t := by
  ext i
  fin_cases i <;> simp [circlePoint, Lasagna.turnColumn, mul_add, mul_comm _ (m : ℝ)]

/-- Turning about the axis keeps lengths. -/
theorem norm_axisTurn (θ : ℝ) (x : E₃) : ‖Lasagna.axisTurn θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_three, norm_sq_eq_sum_three]
  simp [Lasagna.axisTurn, Lasagna.blockMap_apply, Lasagna.turnColumn, Lasagna.turnColumn',
    Lasagna.axisVec]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

variable {n : ℕ} {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}
  (hT : HasTurnedArcs Ψ) {K : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}

/-- Points of the strand are on the axis and other points outside the ball. -/
theorem IsStraight.cases (hK : IsStraight K i a b) (j : Fin n) (θ : ℝ) :
    1 ≤ ‖K j θ‖ ∨ (K j θ 0 = 0 ∧ K j θ 1 = 0) := by
  by_cases hj : j = i
  · subst hj
    obtain ⟨θ', hθ', e⟩ := Function.Periodic.exists_mem_Ico ((K).periodic j) Real.two_pi_pos θ a
    rw [e]
    rcases le_or_gt b θ' with hb | hb
    · exact Or.inl (hK.outside j θ' (Or.inr ⟨hb, hθ'.2.le⟩))
    · exact Or.inr (hK.line θ' ⟨hθ'.1, hb.le⟩)
  · exact Or.inl (hK.outside j θ (Or.inl hj))

/-- The pushed and inverted strand is a turned arc. -/
theorem isTurnedArc_of_pushed (hK : IsStraight K i a b) {ρ : ℝ} (hρ : 0 < ρ)
    (hin : ∀ y : E₃, ‖y‖ < 1 → ‖y‖ ^ 2 + ρ ^ 2 * pushWeight y ^ 2 < 1) {M : Link (𝓡 3) E₃ n}
    (hM : ∀ j θ, M j θ = antipode (K j θ - pushWeight (K j θ) • circlePoint ρ 0))
    (hne : ∀ j θ, K j θ - pushWeight (K j θ) • circlePoint ρ 0 ≠ 0) : IsTurnedArc M i a b := by
  have hnorm : ∀ φ ∈ Icc a b, ‖K i φ‖ = |K i φ 2| := fun φ hφ => by
    obtain ⟨l0, l1⟩ := hK.line φ hφ
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_eq_sum_three, l0, l1, sq_abs]
    ring
  have hle : ∀ φ ∈ Icc a b, ‖K i φ‖ ≤ 1 := fun φ hφ => by
    rcases eq_or_lt_of_le hφ.1 with rfl | h1
    · exact hK.start.le
    · rcases eq_or_lt_of_le hφ.2 with rfl | h2
      · exact hK.finish.le
      · exact (hK.inside φ ⟨h1, h2⟩).le
  refine ⟨hK.lt, hK.lt_period, fun θ hθ => ?_, fun j θ h => ?_, fun θ hθ => ?_, fun θ hθ => ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨l0, l1⟩ := hK.line θ (Ioo_subset_Icc_self hθ)
    rw [hM, norm_antipode]
    refine one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 (hne i θ), ?_⟩
    rw [← sq_lt_one_iff₀ (norm_nonneg _)]
    have := hin _ (hK.inside θ hθ)
    rw [norm_sq_eq_sum_three] at this ⊢
    simp [circlePoint, Lasagna.turnColumn, l0, l1] at this ⊢
    nlinarith
  · rw [hM, norm_antipode, pushWeight_of_one_le (hK.outside j θ h), zero_smul, sub_zero]
    exact inv_le_one_of_one_le₀ (hK.outside j θ h)
  · obtain ⟨l0, l1⟩ := hK.line θ hθ
    simp [hM, antipode, circlePoint, Lasagna.turnColumn, l1]
  · obtain ⟨l0, l1⟩ := hK.line θ (Ioo_subset_Icc_self hθ)
    have hp := pushWeight_pos (hK.inside θ hθ)
    have hd : 0 < ‖K i θ - pushWeight (K i θ) • circlePoint ρ 0‖ := norm_pos_iff.2 (hne i θ)
    have e0 : M i θ 0 = (‖K i θ - pushWeight (K i θ) • circlePoint ρ 0‖ ^ 2)⁻¹ *
        (pushWeight (K i θ) * ρ) := by
      simp [hM, antipode, circlePoint, Lasagna.turnColumn, l0]
    rw [e0]
    positivity
  · simp [hM, antipode, pushWeight_of_one_le hK.start.ge, (hK.line a ⟨le_rfl, hK.lt.le⟩).1]
  · simp [hM, antipode, pushWeight_of_one_le hK.finish.ge, (hK.line b ⟨hK.lt.le, le_rfl⟩).1]
  · intro θ hθ θ' hθ' e
    have hf : ∀ φ ∈ Icc a b, ∃ μ : ℝ, 0 < μ ∧
        (‖M i φ‖⁻¹ • M i φ) 0 = μ * (ρ * pushWeight (K i φ)) ∧
        (‖M i φ‖⁻¹ • M i φ) 2 = -(μ * K i φ 2) := fun φ hφ => by
      set y := K i φ - pushWeight (K i φ) • circlePoint ρ 0 with hy
      have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (hne i φ)
      refine ⟨‖y‖⁻¹, by positivity, ?_, ?_⟩
      · rw [hM, ← hy, norm_antipode]
        simp [antipode, hy, circlePoint, Lasagna.turnColumn, (hK.line φ hφ).1]
        field_simp
      · rw [hM, ← hy, norm_antipode]
        simp [antipode, hy, circlePoint, Lasagna.turnColumn]
        field_simp
    obtain ⟨μ, hμ, p0, p2⟩ := hf θ hθ
    obtain ⟨μ', hμ', q0, q2⟩ := hf θ' hθ'
    have e0 : μ * (ρ * pushWeight (K i θ)) = μ' * (ρ * pushWeight (K i θ')) := by
      rw [← p0, ← q0]; exact congrArg (fun z : E₃ => z 0) e
    have e2 : μ * K i θ 2 = μ' * K i θ' 2 := neg_inj.1 (by
      rw [← p2, ← q2]; exact congrArg (fun z : E₃ => z 2) e)
    -- a longer multiple comes with a smaller weight
    have key : ∀ {φ φ' : ℝ} {l l' : ℝ}, φ ∈ Icc a b → φ' ∈ Icc a b → 0 < l → l < l' →
        l * (ρ * pushWeight (K i φ)) = l' * (ρ * pushWeight (K i φ')) →
        l * K i φ 2 = l' * K i φ' 2 → False := by
      intro φ φ' l l' hφ hφ' hl hll e0 e2
      have e0' : l * pushWeight (K i φ) = l' * pushWeight (K i φ') :=
        mul_left_cancel₀ hρ.ne' (by linear_combination e0)
      have e2' : l * ‖K i φ‖ = l' * ‖K i φ'‖ := by
        have := congrArg abs e2
        rwa [abs_mul, abs_mul, ← hnorm φ hφ, ← hnorm φ' hφ', abs_of_pos hl,
          abs_of_pos (hl.trans hll)] at this
      rcases (pushWeight_nonneg (K i φ')).eq_or_lt with hz | hz
      · have hz' : pushWeight (K i φ) = 0 := by
          rw [← hz, mul_zero] at e0'
          exact (mul_eq_zero.1 e0').resolve_left hl.ne'
        have a1 : 1 ≤ ‖K i φ‖ := not_lt.1 fun h => (pushWeight_pos h).ne' hz'
        have a2 : 1 ≤ ‖K i φ'‖ := not_lt.1 fun h => (pushWeight_pos h).ne' hz.symm
        rw [le_antisymm (hle φ hφ) a1, le_antisymm (hle φ' hφ') a2] at e2'
        linarith
      · have : ‖K i φ'‖ ≤ ‖K i φ‖ := by nlinarith [norm_nonneg (K i φ')]
        nlinarith [pushWeight_antitone this]
    have heq : K i θ 2 = K i θ' 2 := by
      rcases lt_trichotomy μ μ' with hlt | rfl | hlt
      · exact (key hθ hθ' hμ hlt e0 e2).elim
      · exact mul_left_cancel₀ hμ.ne' e2
      · exact (key hθ' hθ hμ' hlt e0.symm e2.symm).elim
    have hKeq : K i θ = K i θ' := by
      obtain ⟨l0, l1⟩ := hK.line θ hθ
      obtain ⟨m0, m1⟩ := hK.line θ' hθ'
      ext m
      fin_cases m <;> simp [l0, l1, m0, m1, heq]
    obtain ⟨-, m, hm⟩ := K.injective hKeq
    rcases lt_trichotomy m 0 with h | rfl | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, hK.lt_period, Real.pi_pos]
    · push_cast at hm; linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, hK.lt_period, Real.pi_pos]

include hT

/-- **One turn of a point round a straight strand is forgotten.** -/
theorem exists_forgotten_circle (hK : IsStraight K i a b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ Q : ℝ → Link (𝓡 3) E₃ n,
      (∀ t, SeenAt K.toSphere (stereoInv (circlePoint ρ t)) (Q t)) → Forgotten Ψ Q := by
  obtain ⟨ρ, hρ, hρ1, hin, hlip⟩ := exists_radius
  refine ⟨ρ, hρ, hρ1, fun Q hQv => ?_⟩
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hσI : ∀ r, 0 ≤ σ r ∧ σ r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  let v : ℝ × ℝ → E₃ := fun p => circlePoint ρ p.2
  have hv : ContDiff ℝ ∞ v := (contDiff_circlePoint ρ).comp contDiff_snd
  have hvn : ∀ p, ‖v p‖ = ρ := fun p => norm_circlePoint hρ.le p.2
  let c : (ℝ × ℝ) × E₃ → ℝ := fun z => (1 - σ z.1.1) + σ z.1.1 * pushWeight z.2
  have hc : ContDiff ℝ ∞ c :=
    (contDiff_const.sub (hσs.comp (contDiff_fst.comp contDiff_fst))).add
      ((hσs.comp (contDiff_fst.comp contDiff_fst)).mul (contDiff_pushWeight.comp contDiff_snd))
  let G : Lasagna.SpaceMotion (ℝ × ℝ) := pushMotion v hv c hc fun p y y' => by
    rw [hvn]
    refine le_trans ?_ (hlip y y')
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    have : c (p, y) - c (p, y') = σ p.1 * (pushWeight y - pushWeight y') := by simp [c]; ring
    rw [this, abs_mul, abs_of_nonneg (hσI _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hσI _).2
  have hc1 : ∀ p y, c (p, y) ≤ 1 ∧ 0 ≤ c (p, y) := fun p y => by
    constructor <;>
      nlinarith [hσI p.1, pushWeight_le_one y, pushWeight_nonneg y,
        mul_nonneg (hσI p.1).1 (pushWeight_nonneg y)]
  have hpush : ∀ p j θ, G.move K p j θ ≠ 0 := fun p j θ e => by
    have e' : K j θ = c (p, K j θ) • v p := sub_eq_zero.1 e
    have hn : ‖K j θ‖ = c (p, K j θ) * ρ := by
      conv_lhs => rw [e']
      rw [norm_smul, hvn, Real.norm_eq_abs, abs_of_nonneg (hc1 _ _).2]
    rcases hK.cases j θ with h | ⟨h0, h1⟩
    · nlinarith [hc1 p (K j θ)]
    · have hsq : (c (p, K j θ) * ρ) ^ 2 = 0 := by
        have f0 := congrArg (fun z : E₃ => z 0) e'
        have f1 := congrArg (fun z : E₃ => z 1) e'
        simp [v, circlePoint, Lasagna.turnColumn, h0, h1] at f0 f1
        have t := Real.sin_sq_add_cos_sq (2 * π * p.2)
        rcases f0 with f0 | f0 | f0
        · rw [f0]; ring
        · linarith
        · rcases f1 with f1 | f1 | f1
          · rw [f1]; ring
          · linarith
          · rw [f0, f1] at t; norm_num at t
      rw [sq_eq_zero_iff] at hsq
      rw [hsq, norm_eq_zero] at hn
      have hc0 : c (p, K j θ) = 0 := (mul_eq_zero.1 hsq).resolve_right hρ.ne'
      simp [c, hn, pushWeight_zero] at hc0
  obtain ⟨W, hW, hWv⟩ := exists_seen_family (U := fun p => (G.move K p).toSphere)
    (Lasagna.isLinkFamily_toSphere (G.isLinkFamily_move K))
    (w := fun _ => stereoInv 0) contMDiff_const fun p j θ e =>
      hpush p j θ (stereoInv_injective e)
  have hWe : ∀ p j θ, W p j θ = antipode (G.move K p j θ) := fun p j θ =>
    stereoInv_injective (by
      rw [(hWv p).apply, Link.toSphere_apply, sphereTurn_stereoInv (hpush p j θ), blowUp_zero,
        sub_zero])
  let B : Lasagna.SpaceMotion (ℝ × ℝ) := blowMotion (fun p => (1 - σ p.1) • v p)
    ((contDiff_const.sub (hσs.comp contDiff_fst)).smul hv) fun p => by
      rw [norm_smul, hvn, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσI p.1])]
      nlinarith [hσI p.1]
  let H : ℝ × ℝ → Link (𝓡 3) E₃ n := fun p => B.move (W p) p
  have hH : Link.IsLinkFamily H := B.isLinkFamily_move_family hW
  have hHe : ∀ p j θ, H p j θ =
      blowUp ((1 - σ p.1) • v p) (antipode (K j θ - c (p, K j θ) • v p)) := fun p j θ => by
    show blowUp _ (W p j θ) = _
    rw [hWe]
    rfl
  have hper : ∀ r, H (r, 1) = H (r, 0) := fun r => Link.ext fun j θ => by
    have : circlePoint ρ 1 = circlePoint ρ 0 := by simpa using circlePoint_int ρ 0 1
    rw [hHe, hHe]
    simp only [v, c, this]
  -- at the time zero the views, at the time one the turned arc
  have hQ : Q = fun t => H (0, t) := funext fun t => Link.ext fun j θ => stereoInv_injective (by
    have hne : K j θ ≠ circlePoint ρ t := fun e => by
      refine hpush (0, t) j θ ?_
      show K j θ - c ((0, t), K j θ) • v (0, t) = 0
      simp [c, v, hσ0, e]
    rw [hHe, (hQv t).apply, Link.toSphere_apply, sphereTurn_stereoInv hne]
    simp [c, v, hσ0])
  rw [hQ]
  refine forgotten_of_square hH hper ?_
  intro hf M h0 h1
  subst h0
  rw [Ψ.segTo_eq_map]
  have hoff : ∀ j θ, OffArc i a b j θ → ∀ t, H (1, t) j θ = antipode (K j θ) := fun j θ h t => by
    rw [hHe]
    simp [c, hσ1, pushWeight_of_one_le (hK.outside j θ h), blowUp_zero]
  have harc : ∀ θ ∈ Icc a b, ∀ t,
      H (1, t) i θ = Lasagna.axisTurn (2 * π * t) (H (1, 0) i θ) := fun θ hθ t => by
    obtain ⟨l0, l1⟩ := hK.line θ hθ
    have hy : Lasagna.axisTurn (2 * π * t) (K i θ - pushWeight (K i θ) • circlePoint ρ 0) =
        K i θ - pushWeight (K i θ) • circlePoint ρ t := by
      ext m
      fin_cases m <;> simp [Lasagna.axisTurn, Lasagna.blockMap_apply, Lasagna.turnColumn,
        Lasagna.turnColumn', Lasagna.axisVec, circlePoint, l0, l1] <;> ring
    rw [hHe, hHe]
    simp only [c, v, hσ1, sub_self, zero_smul, blowUp_zero, zero_add, one_mul]
    rw [← hy]
    simp only [antipode, map_neg, map_smul, norm_axisTurn]
  refine hT (H (1, 0)) i a b (isTurnedArc_of_pushed hK hρ hin (fun j θ => ?_) fun j θ => ?_) _
    (fun t j θ h => ?_) fun t θ hθ => ?_
  · rw [hHe]
    simp [c, v, hσ1, blowUp_zero]
  · simpa [G, pushMotion, c, v, hσ1] using hpush (1, 0) j θ
  · rw [Link.Isotopy.alongTo_apply, hoff j θ h, hoff j θ h]
  · rw [Link.Isotopy.alongTo_apply, harc θ hθ]
    simp

/-- **Loops of points of the ball off the axis are forgotten.** -/
theorem forgotten_of_straight (hK : IsStraight K i a b) {y : ℝ → E₃} (hy : ContDiff ℝ ∞ y)
    (hball : ∀ u, ‖y u‖ < 1) (haxis : ∀ u, y u 0 ≠ 0 ∨ y u 1 ≠ 0) (hloop : y 1 = y 0)
    {Q : ℝ → Link (𝓡 3) E₃ n} (hv : ∀ u, SeenAt K.toSphere (stereoInv (y u)) (Q u)) :
    Forgotten Ψ Q := by
  obtain ⟨ρ, hρ, hρ1, hturn⟩ := exists_forgotten_circle hT hK
  have hy' : ∀ m, ContDiff ℝ ∞ fun u => y u m := fun m => contDiff_euclidean.1 hy m
  obtain ⟨φ, hφ, hφeq⟩ := Skein.exists_contDiff_angle (hy' 0) (hy' 1) haxis
  choose R hR hR0 hR1 using hφeq
  have hRe : ∀ u, R u = y u 0 * Real.cos (φ u) + y u 1 * Real.sin (φ u) := fun u => by
    rw [hR0 u, hR1 u]
    linear_combination -(R u) * Real.sin_sq_add_cos_sq (φ u)
  have hRs : ContDiff ℝ ∞ R := by
    rw [funext hRe]
    exact ((hy' 0).mul (Real.contDiff_cos.comp hφ)).add ((hy' 1).mul (Real.contDiff_sin.comp hφ))
  have hRloop : R 1 = R 0 := by
    have : ∀ u, R u ^ 2 = y u 0 ^ 2 + y u 1 ^ 2 := fun u => by
      rw [hR0 u, hR1 u]
      linear_combination -(R u ^ 2) * Real.sin_sq_add_cos_sq (φ u)
    exact (sq_eq_sq₀ (hR 1).le (hR 0).le).1 (by rw [this, this, hloop])
  obtain ⟨k, hk⟩ : ∃ k : ℤ, φ 1 = φ 0 + 2 * π * k := by
    have c : Real.cos (φ 1 - φ 0) = 1 := by
      have a0 := hR0 0; have a1 := hR1 0; have b0 := hR0 1; have b1 := hR1 1
      rw [hloop, hRloop] at b0 b1
      have e0 : Real.cos (φ 1) = Real.cos (φ 0) :=
        mul_left_cancel₀ (hR 0).ne' (b0.symm.trans a0)
      have e1 : Real.sin (φ 1) = Real.sin (φ 0) :=
        mul_left_cancel₀ (hR 0).ne' (b1.symm.trans a1)
      rw [Real.cos_sub, e0, e1]
      linear_combination Real.sin_sq_add_cos_sq (φ 0)
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 c
    exact ⟨m, by linarith⟩
  -- a whole number of turns
  obtain ⟨Qc, hQc, hQcv⟩ := exists_seen_family (U := fun _ : ℝ => K.toSphere)
    (fun j => (K.toSphere.contMDiff j).comp contMDiff_snd)
    (w := fun t => stereoInv (circlePoint ρ t))
    (contMDiff_stereoInv.comp (contDiff_circlePoint ρ).contMDiff) fun t j θ e => by
      have e' : K j θ = circlePoint ρ t := stereoInv_injective e
      rcases hK.cases j θ with h | ⟨h0, h1⟩
      · rw [e', norm_circlePoint hρ.le] at h; linarith
      · rw [e'] at h0 h1
        simp [circlePoint, Lasagna.turnColumn, hρ.ne'] at h0 h1
        have t := Real.sin_sq_add_cos_sq (2 * π * t)
        rw [h0, h1] at t; norm_num at t
  have hper : ∀ (t : ℝ) (m : ℤ), Qc (t + m) = Qc t := fun t m =>
    (hQcv _).unique (by rw [circlePoint_int]; exact hQcv t)
  have turns : ∀ m : ℤ, ∀ (h : Qc (m : ℝ) = Qc 0),
      Ψ.segTo hQc 0 (m : ℝ) rfl h = 𝟙 _ := by
    have step : ∀ m : ℤ, ∀ (h : Qc (m : ℝ) = Qc 0) (h' : Qc ((m : ℝ) + 1) = Qc 0),
        Ψ.segTo hQc (m : ℝ) ((m : ℝ) + 1) h h' = 𝟙 _ := fun m h h' => by
      have e1 : Qc 1 = Qc 0 := by simpa using hper 0 1
      rw [← hturn Qc hQcv hQc rfl e1]
      refine Ψ.segTo_congr hQc hQc (fun s => ?_) _ _ _ _
      rw [← hper (0 + s • ((1 : ℝ) - 0)) m]
      simp [add_comm]
    intro m
    induction m using Int.induction_on with
    | zero =>
      intro h
      simpa using Ψ.segTo_self hQc (rfl : Qc 0 = Qc 0)
    | succ m ih =>
      intro h
      have hm : Qc ((m : ℤ) : ℝ) = Qc 0 := by simpa using hper 0 m
      rw [← Ψ.segTo_comp hQc rfl hm h, ih hm, Category.id_comp]
      simp only [Int.cast_add, Int.cast_one]
      exact step m hm (by simpa using h)
    | pred m ih =>
      intro h
      have hm : Qc ((-(m : ℤ) : ℤ) : ℝ) = Qc 0 := by simpa using hper 0 (-(m : ℤ))
      have hs := step (-(m : ℤ) - 1) h (by simpa using hper 0 (-(m : ℤ)))
      have e : Ψ.segTo hQc 0 ((-(m : ℤ) - 1 : ℤ) : ℝ) rfl h ≫
          Ψ.segTo hQc ((-(m : ℤ) - 1 : ℤ) : ℝ) ((-(m : ℤ) : ℤ) : ℝ) h hm = 𝟙 _ := by
        rw [Ψ.segTo_comp, ih hm]
      have e' : Ψ.segTo hQc ((-(m : ℤ) - 1 : ℤ) : ℝ) ((-(m : ℤ) : ℤ) : ℝ) h hm = 𝟙 _ :=
        (Ψ.segTo_congr hQc hQc (fun s => by congr 1; push_cast; ring) _ _ _ _).trans hs
      rwa [e', Category.comp_id] at e
  -- the homotopy
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ r, 0 ≤ σ r ∧ σ r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  let A : ℝ × ℝ → ℝ := fun p => (1 - σ p.1) * φ p.2 + σ p.1 * (2 * π * (k * p.2))
  let S : ℝ × ℝ → ℝ := fun p => (1 - σ p.1) * R p.2 + σ p.1 * ρ
  let w : ℝ × ℝ → E₃ := fun p =>
    !₂[S p * Real.cos (A p), S p * Real.sin (A p), (1 - σ p.1) * y p.2 2]
  have hs1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := hσs.comp contDiff_fst
  have hA : ContDiff ℝ ∞ A :=
    ((contDiff_const.sub hs1).mul (hφ.comp contDiff_snd)).add
      (hs1.mul (contDiff_const.mul (contDiff_const.mul contDiff_snd)))
  have hS : ContDiff ℝ ∞ S :=
    ((contDiff_const.sub hs1).mul (hRs.comp contDiff_snd)).add (hs1.mul contDiff_const)
  have hw : ContDiff ℝ ∞ w := by
    rw [contDiff_euclidean]
    intro m
    fin_cases m <;> simp [w]
    · exact hS.mul (Real.contDiff_cos.comp hA)
    · exact hS.mul (Real.contDiff_sin.comp hA)
    · exact (contDiff_const.sub hs1).mul ((hy' 2).comp contDiff_snd)
  have hSpos : ∀ p, 0 < S p := fun p => by
    rcases (hσI p.1).1.eq_or_lt with h | h
    · simp [S, ← h, hR]
    · nlinarith [hR p.2, hσI p.1, mul_nonneg (sub_nonneg.2 (hσI p.1).2) (hR p.2).le,
        mul_pos h hρ]
  have hwball : ∀ p, ‖w p‖ < 1 := fun p => by
    have hq : ‖y p.2‖ ^ 2 = R p.2 ^ 2 + y p.2 2 ^ 2 := by
      rw [norm_sq_eq_sum_three, hR0, hR1]
      linear_combination R p.2 ^ 2 * Real.sin_sq_add_cos_sq (φ p.2)
    have hwq : ‖w p‖ ^ 2 = S p ^ 2 + ((1 - σ p.1) * y p.2 2) ^ 2 := by
      rw [norm_sq_eq_sum_three]
      simp [w]
      linear_combination S p ^ 2 * Real.sin_sq_add_cos_sq (A p)
    have h1 : ‖y p.2‖ ^ 2 < 1 := by nlinarith [hball p.2, norm_nonneg (y p.2)]
    have h2 : ρ ^ 2 < 1 := by nlinarith
    refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
    obtain ⟨c0, c1⟩ := hσI p.1
    have hle : ‖w p‖ ^ 2 ≤ (1 - σ p.1) * ‖y p.2‖ ^ 2 + σ p.1 * ρ ^ 2 := by
      rw [hwq, hq]
      simp only [S]
      nlinarith [mul_nonneg (mul_nonneg c0 (sub_nonneg.2 c1)) (sq_nonneg (R p.2 - ρ)),
        mul_nonneg (mul_nonneg c0 (sub_nonneg.2 c1)) (sq_nonneg (y p.2 2))]
    refine hle.trans_lt ?_
    rcases c0.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 c1),
        mul_lt_mul_of_pos_left h2 h]
  obtain ⟨H, hH, hHv⟩ := exists_seen_family (U := fun _ : ℝ × ℝ => K.toSphere)
    (fun j => (K.toSphere.contMDiff j).comp contMDiff_snd)
    (w := fun p => stereoInv (w p)) (contMDiff_stereoInv.comp hw.contMDiff) fun p j θ e => by
      have e' : K j θ = w p := stereoInv_injective e
      rcases hK.cases j θ with h | ⟨h0, h1⟩
      · rw [e'] at h; linarith [hwball p]
      · rw [e'] at h0 h1
        simp [w, (hSpos p).ne'] at h0 h1
        have t := Real.sin_sq_add_cos_sq (A p)
        rw [h0, h1] at t; norm_num at t
  have hHper : ∀ s, H (s, 1) = H (s, 0) := fun s => (hHv (s, 1)).unique (by
    have e : w (s, 1) = w (s, 0) := by
      have : A (s, 1) = A (s, 0) + (k : ℤ) * (2 * π) := by simp [A, hk]; ring
      ext m
      fin_cases m <;> simp [w, S, this, hRloop, hloop]
    rw [e]; exact hHv (s, 0))
  have hQ : Q = fun u => H (0, u) := funext fun u => (hv u).unique (by
    have e : w (0, u) = y u := by
      ext m
      fin_cases m <;> simp [w, S, A, hσ, hR0, hR1]
    simpa [e] using hHv (0, u))
  rw [hQ]
  refine forgotten_of_square hH hHper ?_
  intro h1' M h0 h1
  have hre : ∀ u, H (1, u) = Qc (k * u) := fun u => (hHv (1, u)).unique (by
    have e : w (1, u) = circlePoint ρ (k * u) := by
      ext m
      fin_cases m <;> simp [w, S, A, hσ, circlePoint, Lasagna.turnColumn]
    rw [e]; exact hQcv _)
  have hlin : ContDiff ℝ ∞ fun u : ℝ => (k : ℝ) * u := contDiff_const.mul contDiff_id
  have hk0 : Qc (k : ℝ) = Qc 0 := by simpa using hper 0 k
  have hM : Qc 0 = M := by
    rw [← h0]
    simpa using (hre 0).symm
  subst hM
  rw [Ball.segTo_reparam (Ψ := Ψ) hQc h1' hlin hre (mul_zero _) (mul_one _) rfl hk0 h0 h1]
  exact turns k hk0

end FloerLinks.SphereLoops

end
