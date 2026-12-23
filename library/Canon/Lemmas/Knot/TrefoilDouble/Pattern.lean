/-
The twice twisted Whitehead pattern, moved to a pattern that is easy to draw.
-/
import Canon.Knot.WhiteheadDouble
import Canon.Knot.SatelliteLink
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Knot.TrefoilDouble.Profiles

/-!
# A pattern of the twice twisted double that is easy to draw

The pattern `Knot.whiteheadPattern 2 true` is moved inside the solid torus to a pattern that,
turned back three times, runs at two constant levels without height over an arc of the circle as
long as one likes, makes one left-handed turn in two halves outside this arc, and clasps opposite
to it.

## Main definitions and results

* `Knot.TrefoilDouble.drawn m k`: the pattern that is drawn, over the arc around `m`.
* `Knot.IsWhiteheadDouble.isSatelliteLink_drawn`: the double is the satellite by this pattern,
  turned three times.
* `Knot.exists_tube_isWhiteheadDouble`: a knot with a zero-framed positive tube has a double.
-/

open scoped ContDiff Manifold
open Real Metric

noncomputable section

namespace Knot.TrefoilDouble

/-- The position of the drawn pattern on the circle, before the change of the parameter. -/
def swing (s : ℝ) : ℝ := 101 * π / 100 * sin s

/-- The pattern that is drawn over the diagram of the companion. -/
def drawn (m k s : ℝ) : ℝ × ℂ :=
  (m + squeeze k (swing s),
    Complex.exp (turning (swing s) * Complex.I) * ⟨spreadLevel (cos s), claspHeight s⟩)

/-! ### The isotopy of patterns -/

/-- The time of the isotopy. -/
def stage (u : ℝ) : ℝ := smoothTransition u

/-- The circle coordinate before the change of the parameter. -/
def moveSwing (u s : ℝ) : ℝ :=
  ((1 - stage u) * (3 * π / 2) + stage u * (101 * π / 100)) * sin s

/-- The level on the way from the clasp to the drawn pattern. -/
def moveLevel (u x : ℝ) : ℝ := (1 - stage u) * (1 / 2 + x / 4) + stage u * spreadLevel x

/-- The point of the disc on the way. -/
def moveDisc (u s : ℝ) : ℂ :=
  ⟨moveLevel u (cos s), ((1 - stage u) + stage u * claspWeight s) * (sin (2 * s) / 4)⟩

/-- The turning angle on the way. -/
def moveTurn (m k u θ : ℝ) : ℝ :=
  (1 - stage u) * (2 * θ) + stage u * (turning θ + 3 * (m + squeeze k θ))

/-- The first coordinate of the pattern on the way. -/
def moveFst (m k u s : ℝ) : ℝ := stage u * m + squeeze (stage u * k) (moveSwing u s)

/-- The second coordinate of the pattern on the way. -/
def moveSnd (m k u s : ℝ) : ℂ :=
  Complex.exp (moveTurn m k u (moveSwing u s) * Complex.I) * moveDisc u s

/-- The time lies in `[0, 1]`. -/
theorem stage_mem (u : ℝ) : stage u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

/-- The reduced parameter is still smaller than one. -/
theorem abs_stage_mul_lt {k : ℝ} (hk : |k| < 1) (u : ℝ) : |stage u * k| < 1 := by
  rw [abs_mul, abs_of_nonneg (stage_mem u).1]
  calc stage u * |k| ≤ 1 * |k| := mul_le_mul_of_nonneg_right (stage_mem u).2 (abs_nonneg k)
    _ < 1 := by linarith

/-- Opposite cosines have different levels on the way. -/
theorem moveLevel_neg_lt (u : ℝ) {x : ℝ} (hx : 0 < x) : moveLevel u (-x) < moveLevel u x := by
  obtain ⟨h0, h1⟩ := stage_mem u
  have h := spreadLevel_neg_lt hx
  simp only [moveLevel]
  rcases h0.eq_or_lt with e | e
  · rw [← e]; linarith
  · nlinarith [mul_lt_mul_of_pos_left h e, mul_nonneg (sub_nonneg.2 h1) hx.le]

/-- Two points of the disc on the way that agree, over loops of the clasp, have equal cosines,
and the heights have a positive weight. -/
theorem cos_eq_of_moveLevel_eq {u s t : ℝ} (hre : moveLevel u (cos s) = moveLevel u (cos t))
    (hs : stage u = 1 → 98 / 100 ≤ |sin s| ∧ 98 / 100 ≤ |sin t|) :
    cos s = cos t ∧ 0 < (1 - stage u) + stage u * claspWeight s := by
  obtain ⟨h0, h1⟩ := stage_mem u
  rcases h1.eq_or_lt with hσ1 | hσ1
  · -- the drawn pattern: near the clasp the levels increase strictly
    obtain ⟨hs', ht'⟩ := hs hσ1
    have hsmallcos : ∀ v, 98 / 100 ≤ |sin v| → cos v ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
      intro v hv
      have h2 : cos v ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [cos_sq', ← sq_abs (sin v)]
        nlinarith
      exact abs_le_of_sq_le_sq' h2 (by norm_num)
    refine ⟨strictMonoOn_spreadLevel.injOn (hsmallcos s hs') (hsmallcos t ht') ?_, ?_⟩
    · simpa [moveLevel, hσ1] using hre
    · rw [hσ1, sub_self, zero_add, one_mul]
      exact claspWeight_pos (by rw [← sq_abs]; nlinarith)
  · -- before, the levels increase strictly everywhere
    refine ⟨?_, add_pos_of_pos_of_nonneg (sub_pos.2 hσ1)
      (mul_nonneg h0 (smoothTransition.nonneg _))⟩
    have hmono : StrictMono (moveLevel u) := fun x y hxy => by
      simp only [moveLevel]
      have a1 := mul_le_mul_of_nonneg_left (monotone_spreadLevel hxy.le) h0
      have a2 := mul_lt_mul_of_pos_left hxy (sub_pos.2 hσ1)
      nlinarith
    exact hmono.injective hre

/-- The two loops of the clasp stay apart on the way. -/
theorem moveDisc_ne {u s t : ℝ} (h43 : 4 / 3 ≤ |sin s - sin t|) (h2 : |sin s - sin t| < 2)
    (h1 : stage u = 1 → |sin s - sin t| = 200 / 101) : moveDisc u s ≠ moveDisc u t := by
  intro he
  have hre : moveLevel u (cos s) = moveLevel u (cos t) := congrArg Complex.re he
  have him : ((1 - stage u) + stage u * claspWeight s) * (sin (2 * s) / 4) =
      ((1 - stage u) + stage u * claspWeight t) * (sin (2 * t) / 4) := congrArg Complex.im he
  have hs1 := abs_le.1 (abs_sin_le_one s)
  have ht1 := abs_le.1 (abs_sin_le_one t)
  obtain ⟨hcos, hw⟩ := cos_eq_of_moveLevel_eq hre fun hσ => by
    have hdiff := h1 hσ
    rcases abs_choice (sin s - sin t) with h | h <;> rw [h] at hdiff
    · exact ⟨le_trans (by linarith) (le_abs_self _), le_trans (by linarith) (neg_le_abs _)⟩
    · exact ⟨le_trans (by linarith) (neg_le_abs _), le_trans (by linarith) (le_abs_self _)⟩
  have hopp : sin s = -sin t := by
    have hsq : sin s ^ 2 = sin t ^ 2 := by rw [sin_sq, sin_sq, hcos]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · rw [h, sub_self, abs_zero] at h43; norm_num at h43
    · exact h
  have hw' : claspWeight t = claspWeight s := by
    simp only [claspWeight, show sin t ^ 2 = sin s ^ 2 by rw [hopp]; ring]
  have hsin2 : sin (2 * t) = -sin (2 * s) := by
    rw [sin_two_mul, sin_two_mul, hcos, hopp]; ring
  rw [hw', hsin2] at him
  have h3 : sin (2 * s) = 0 := by
    have : ((1 - stage u) + stage u * claspWeight s) * (sin (2 * s) / 4) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hw.ne']
  rw [sin_two_mul] at h3
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [show sin s = 0 by linarith, show sin t = 0 by linarith] at h43
    norm_num at h43
  · have hs2 : sin s ^ 2 = 1 := by rw [sin_sq, h4]; ring
    rw [show sin s - sin t = 2 * sin s by linarith, abs_mul, abs_two] at h2
    nlinarith [sq_abs (sin s), abs_nonneg (sin s)]

/-- Parameters over one point of the circle with the same point of the disc coincide: the moved
pattern is embedded. -/
theorem exists_int_of_moveDisc_eq {u s t : ℝ} (he : moveDisc u s = moveDisc u t)
    {n : ℤ} (hn : moveSwing u s - moveSwing u t = n * (2 * π)) :
    ∃ m : ℤ, s - t = m * (2 * π) := by
  obtain ⟨h0, h1⟩ := stage_mem u
  have hπ := pi_pos
  set c := (1 - stage u) * (3 * π / 2) + stage u * (101 * π / 100) with hc
  have a1 := mul_nonneg h0 hπ.le
  have a2 := mul_nonneg (sub_nonneg.2 h1) hπ.le
  have hcl : 101 * π / 100 ≤ c := by linarith
  have hcu : c ≤ 3 * π / 2 := by linarith
  have hcpos : 0 < c := by linarith
  have hsw : c * (sin s - sin t) = n * (2 * π) := by
    rw [← hn]
    simp only [moveSwing, hc]
    ring
  rcases eq_or_ne n 0 with rfl | hn0
  · -- over the same point: equal sines
    have hre : moveLevel u (cos s) = moveLevel u (cos t) := congrArg Complex.re he
    have hsin : sin s = sin t := by
      have : c * (sin s - sin t) = 0 := by simpa using hsw
      linarith [(mul_eq_zero.1 this).resolve_left hcpos.ne']
    have hsq : cos s ^ 2 = cos t ^ 2 := by rw [cos_sq', cos_sq', hsin]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hcos | hcos
    · exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin
    · refine exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ hsin
      rcases lt_trichotomy (cos t) 0 with h | h | h
      · have := moveLevel_neg_lt u (neg_pos.2 h)
        rw [hcos] at hre
        rw [neg_neg] at this
        linarith
      · rw [hcos, h, neg_zero]
      · have := moveLevel_neg_lt u h
        rw [hcos] at hre
        linarith
  · -- over points a period apart: the two loops of the clasp
    exfalso
    have hone : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hle2 : |sin s - sin t| ≤ 2 := abs_le.2
      ⟨by linarith [(abs_le.1 (abs_sin_le_one s)).1, (abs_le.1 (abs_sin_le_one t)).2],
        by linarith [(abs_le.1 (abs_sin_le_one s)).2, (abs_le.1 (abs_sin_le_one t)).1]⟩
    have habs : c * |sin s - sin t| = |(n : ℝ)| * (2 * π) := by
      rw [← abs_of_pos hcpos, ← abs_mul, hsw, abs_mul, abs_of_pos two_pi_pos]
    have hn1 : |(n : ℝ)| = 1 := by
      have h3 : c * |sin s - sin t| ≤ 3 * π := by
        have := mul_le_mul hcu hle2 (abs_nonneg _) (by positivity)
        linarith
      have h4 : |(n : ℝ)| < 2 := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.1 h) two_pi_pos.le
        linarith
      have h5 : |n| < 2 := by exact_mod_cast h4
      have h6 := Int.one_le_abs hn0
      have : |n| = 1 := by omega
      exact_mod_cast this
    rw [hn1, one_mul] at habs
    have hv : |sin s - sin t| = 2 * π / c := by rw [← habs]; field_simp
    refine moveDisc_ne ?_ ?_ (fun hσ => ?_) he
    · rw [hv, le_div_iff₀ hcpos]; linarith
    · rw [hv, div_lt_iff₀ hcpos]; linarith
    · rw [hv, show c = 101 * π / 100 by rw [hc, hσ]; ring]
      field_simp
      ring

/-- The circle coordinate before the change of parameter is smooth. -/
theorem contDiff_moveSwing : ContDiff ℝ ∞ fun x : ℝ × ℝ => moveSwing x.1 x.2 := by
  have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => stage x.1 := smoothTransition.contDiff.comp contDiff_fst
  exact (((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const)).mul
    contDiff_snd.sin

/-- The moving pattern is smooth. -/
theorem contDiff_move (m : ℝ) {k : ℝ} (hk : |k| < 1) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => moveFst m k x.1 x.2) ∧
      ContDiff ℝ ∞ fun x : ℝ × ℝ => moveSnd m k x.1 x.2 := by
  have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => stage x.1 := smoothTransition.contDiff.comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => stage x.1 * k := hσ.mul contDiff_const
  have hsq : ∀ {a : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a → (∀ x, |a x| < 1) →
      ContDiff ℝ ∞ fun x : ℝ × ℝ => squeeze (a x) (moveSwing x.1 x.2) := fun {a} ha hb =>
    contDiff_moveSwing.add (contDiff_const.mul (((ha.mul contDiff_moveSwing.sin).div
      (contDiff_const.sub (ha.mul contDiff_moveSwing.cos))
      fun x => (squeeze_denom_pos (hb x) _).ne').arctan))
  refine ⟨(hσ.mul contDiff_const).add (hsq hc fun x => abs_stage_mul_lt hk x.1), ?_⟩
  have hturn : ContDiff ℝ ∞ fun x : ℝ × ℝ => moveTurn m k x.1 (moveSwing x.1 x.2) :=
    ((contDiff_const.sub hσ).mul (contDiff_const.mul contDiff_moveSwing)).add
      (hσ.mul ((contDiff_turning.comp contDiff_moveSwing).add
        (contDiff_const.mul (contDiff_const.add (hsq contDiff_const fun _ => hk)))))
  refine ((Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
    ((Complex.ofRealCLM.contDiff.comp hturn).mul contDiff_const)).mul ?_
  exact Clasp.contDiff_mk
    (((contDiff_const.sub hσ).mul (contDiff_const.add (contDiff_snd.cos.div_const _))).add
      (hσ.mul (contDiff_spreadLevel.comp contDiff_snd.cos)))
    (((contDiff_const.sub hσ).add (hσ.mul (contDiff_claspWeight.comp contDiff_snd))).mul
      ((contDiff_const.mul contDiff_snd).sin.div_const _))

/-- The point of the disc on the way has norm less than one. -/
theorem norm_moveDisc_lt (u s : ℝ) : ‖moveDisc u s‖ < 1 := by
  obtain ⟨h0, h1⟩ := stage_mem u
  have hl : moveLevel u (cos s) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    obtain ⟨a, b⟩ := spreadLevel_mem (cos s)
    have := abs_le.1 (abs_cos_le_one s)
    simp only [moveLevel]
    constructor <;> nlinarith
  have hw : |((1 - stage u) + stage u * claspWeight s) * (sin (2 * s) / 4)| ≤ 1 / 4 := by
    have hw0 : 0 ≤ claspWeight s := smoothTransition.nonneg _
    have hw1 : claspWeight s ≤ 1 := smoothTransition.le_one _
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (1 - stage u) + stage u * claspWeight s by nlinarith)]
    have : |sin (2 * s) / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith [abs_sin_le_one (2 * s)]
    calc _ ≤ (1 : ℝ) * (1 / 4) := mul_le_mul (by nlinarith) this (abs_nonneg _) zero_le_one
      _ = 1 / 4 := one_mul _
  rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply, one_pow]
  have := abs_le.1 hw
  simp only [moveDisc]
  nlinarith [hl.1, hl.2]

/-- The moving pattern closes up after a period. -/
theorem periodic_move (m k u s : ℝ) :
    moveFst m k u (s + 2 * π) = moveFst m k u s ∧ moveSnd m k u (s + 2 * π) = moveSnd m k u s := by
  have h : sin (2 * (s + 2 * π)) = sin (2 * s) := by
    rw [show 2 * (s + 2 * π) = 2 * s + (2 : ℕ) * (2 * π) by push_cast; ring, sin_add_nat_mul_two_pi]
  simp [moveFst, moveSnd, moveDisc, moveSwing, claspWeight, h]

/-- The velocity of the moving pattern vanishes nowhere. -/
theorem deriv_move_ne_zero (m : ℝ) {k : ℝ} (hk : |k| < 1) (u s : ℝ) :
    deriv (moveFst m k u) s ≠ 0 ∨ deriv (moveSnd m k u) s ≠ 0 := by
  obtain ⟨g0, g1⟩ := stage_mem u
  have a1 := mul_nonneg g0 pi_pos.le
  have a2 := mul_nonneg (sub_nonneg.2 g1) pi_pos.le
  set c := (1 - stage u) * (3 * π / 2) + stage u * (101 * π / 100) with hc
  have hc0 : 0 < c := by rw [hc]; linarith [pi_pos]
  have hsw : HasDerivAt (moveSwing u) (c * cos s) s := (hasDerivAt_sin s).const_mul c
  rcases eq_or_ne (cos s) 0 with h0 | h0
  · refine Or.inr ?_
    rw [h0, mul_zero] at hsw
    have hψ : DifferentiableAt ℝ (moveTurn m k u) (moveSwing u s) := by
      have e1 : DifferentiableAt ℝ turning (moveSwing u s) :=
        (contDiff_turning.differentiable (by simp)) _
      have e2 := (hasDerivAt_squeeze hk (moveSwing u s)).differentiableAt
      exact ((differentiableAt_id.const_mul (2 : ℝ)).const_mul _).add
        ((e1.add ((e2.const_add _).const_mul _)).const_mul _)
    have hexp : HasDerivAt (fun x => Complex.exp (moveTurn m k u (moveSwing u x) * Complex.I)) 0
        s := by
      have e1 : HasDerivAt (fun x => moveTurn m k u (moveSwing u x))
          (deriv (moveTurn m k u) (moveSwing u s) * 0) s := hψ.hasDerivAt.comp s hsw
      rw [mul_zero] at e1
      simpa using ((e1.ofReal_comp).mul_const Complex.I).cexp
    have hre : HasDerivAt (fun x => moveLevel u (cos x))
        (((1 - stage u) * (1 / 4) + stage u * 1) * -sin s) s := by
      have hl : HasDerivAt (moveLevel u) ((1 - stage u) * (1 / 4) + stage u * 1) (cos s) := by
        rw [h0]
        exact ((((hasDerivAt_id _).div_const 4).const_add _).const_mul _).add
          (hasDerivAt_spreadLevel_zero.const_mul _)
      exact hl.comp s (hasDerivAt_cos s)
    have him : ContDiff ℝ ∞ fun x =>
        ((1 - stage u) + stage u * claspWeight x) * (sin (2 * x) / 4) :=
      (contDiff_const.add (contDiff_const.mul contDiff_claspWeight)).mul
        ((contDiff_const.mul contDiff_id).sin.div_const _)
    have hz : HasDerivAt (moveDisc u) _ s :=
      Clasp.hasDerivAt_mk hre (him.differentiable (by simp) s).hasDerivAt
    have hd : HasDerivAt (moveSnd m k u) _ s := hexp.mul hz
    rw [hd.deriv, zero_mul, zero_add]
    refine mul_ne_zero (Complex.exp_ne_zero _) fun hz0 => ?_
    have hz1 := congrArg Complex.re hz0
    simp only [Complex.zero_re, mul_eq_zero] at hz1
    rcases hz1 with h | h
    · linarith
    · have := sin_sq_add_cos_sq s
      rw [h0, neg_eq_zero.1 h] at this
      norm_num at this
  · refine Or.inl ?_
    have hk' := abs_stage_mul_lt hk u
    have hd : HasDerivAt (moveFst m k u) _ s := ((hasDerivAt_squeeze hk' _).comp s hsw).const_add _
    rw [hd.deriv, ← (hasDerivAt_squeeze hk' _).deriv]
    exact mul_ne_zero (deriv_squeeze_pos hk' _).ne' (mul_ne_zero hc0.ne' h0)

/-- The moving pattern is embedded in the solid torus. -/
theorem exists_int_of_move_eq {m k : ℝ} (hk : |k| < 1) {u s t : ℝ}
    (e : moveSnd m k u s = moveSnd m k u t)
    (he : ∃ n : ℤ, moveFst m k u s - moveFst m k u t = n * (2 * π)) :
    ∃ m : ℤ, s - t = m * (2 * π) := by
  obtain ⟨n, hn⟩ := he
  have hsw : moveSwing u s = moveSwing u t + n * (2 * π) :=
    (strictMono_squeeze (abs_stage_mul_lt hk u)).injective
      (by rw [squeeze_add_int_mul]; simp only [moveFst] at hn; linarith)
  refine exists_int_of_moveDisc_eq (u := u) ?_ (n := n) (by linarith)
  have hper : Function.Periodic (fun θ => turning θ + θ) (2 * π) := fun θ => by
    simp only [turning_add_two_pi]; ring
  have hp := hper.int_mul n (moveSwing u t)
  have hturn : moveTurn m k u (moveSwing u s) =
      moveTurn m k u (moveSwing u t) + ((2 * n : ℤ) : ℝ) * (2 * π) := by
    rw [hsw]
    simp only [moveTurn, squeeze_add_int_mul]
    rw [show turning (moveSwing u t + n * (2 * π)) =
      turning (moveSwing u t) - n * (2 * π) by linarith]
    push_cast
    ring
  have hexp : Complex.exp (moveTurn m k u (moveSwing u s) * Complex.I) =
      Complex.exp (moveTurn m k u (moveSwing u t) * Complex.I) := by
    rw [hturn]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨2 * n, ?_⟩
    push_cast
    ring
  simp only [moveSnd] at e
  rw [hexp] at e
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) e

end Knot.TrefoilDouble

namespace Knot

open TrefoilDouble

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The moving pattern is carried to a knot by every tube. -/
theorem Tube.exists_eq_move {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Link (𝓡 3) M 1} (T : Tube L) (m : ℝ) {k : ℝ}
    (hk : |k| < 1) (u : ℝ) :
    ∃ F : Link (𝓡 3) M 1, ∀ s, F 0 s = T 0 (moveFst m k u s, moveSnd m k u s) := by
  obtain ⟨h1, h2⟩ := contDiff_move m hk
  have hpair : ContDiff ℝ ∞ fun s : ℝ => (u, s) := contDiff_const.prodMk contDiff_id
  have e1 := h1.comp hpair
  have e2 := h2.comp hpair
  simp only [Function.comp_def] at e1 e2
  have hc1 : ContDiff ℝ ∞ (moveFst m k u) := e1
  have hc2 : ContDiff ℝ ∞ (moveSnd m k u) := e2
  exact ⟨T.curve 0 (moveFst m k u) (moveSnd m k u) 0 (deriv (moveFst m k u)) (deriv (moveSnd m k u))
    hc1 hc2 (fun s => (periodic_move m k u s).1.trans (by simp))
    (fun s => (periodic_move m k u s).2)
    (fun s => (hc1.differentiable (by simp) s).hasDerivAt)
    (fun s => (hc2.differentiable (by simp) s).hasDerivAt) (deriv_move_ne_zero m hk u)
    (fun s t e he => exists_int_of_move_eq hk e he), fun s => rfl⟩

/-- **The twice twisted positive double is the satellite by the drawn pattern**, turned three
times, for every change `squeeze k` of the parameter. -/
theorem IsWhiteheadDouble.isSatelliteLink_drawn (h : IsWhiteheadDouble o K 2 true D)
    (m : ℝ) {k : ℝ}
    (hk : |k| < 1) :
    IsSatelliteLink o K 0 (fun _ => 0) (fun _ s => Tube.twistMap 3 (drawn m k s)) D := by
  obtain ⟨T, hT, ho, D', hD', hiso⟩ := h
  choose F hF using T.exists_eq_move m hk
  obtain ⟨h1, h2⟩ := contDiff_move m hk
  have hfam : Link.IsSmoothFamily F :=
    T.isSmoothFamily_of_curves 0 F (moveFst m k) (moveSnd m k) h1 h2 hF
  have hone : ∀ s, (moveFst m k 1 s, moveSnd m k 1 s) = Tube.twistMap 3 (drawn m k s) := fun s => by
    have hs : moveSwing 1 s = swing s := by simp [moveSwing, swing, stage]
    refine Prod.ext (by simp [moveFst, hs, stage, Tube.twistMap, drawn]) ?_
    simp only [moveSnd, moveTurn, moveDisc, moveLevel, claspHeight, hs, stage, smoothTransition.one,
      Tube.twistMap, drawn, sub_self, zero_mul, zero_add, one_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have hzero : ∀ s, (moveFst m k 0 s, moveSnd m k 0 s) = whiteheadPattern 2 true s := fun s => by
    have hs : moveSwing 0 s = 3 * π / 2 * sin s := by simp [moveSwing, stage]
    refine Prod.ext (by simp [moveFst, hs, stage, whiteheadPattern, whiteheadClasp]) ?_
    simp only [moveSnd, moveTurn, moveDisc, moveLevel, hs, stage, smoothTransition.zero, sub_zero,
      zero_mul, add_zero, one_mul, whiteheadPattern, whiteheadClasp, if_true]
    push_cast
    ring_nf
  refine isSatelliteLink_knot_iff.2 ⟨fun _ => ?_, fun _ s => ?_, T, hT, ho, F 1, fun i s => ?_, ?_⟩
  · have := (h1.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).prodMk
      (h2.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id))
    simpa only [Function.comp_def, id, hone] using this
  · show ‖(Tube.twistMap 3 (drawn m k s)).2‖ < 1
    rw [← hone]
    simp [moveSnd, norm_moveDisc_lt, Complex.norm_exp_ofReal_mul_I]
  · rw [Subsingleton.elim i 0, hF, hone]
  · refine hiso.trans ((Link.IsotopicB.of_eq ?_).trans (Link.isotopic_of_isSmoothFamily hfam 0 1))
    refine Link.ext fun i s => ?_
    rw [Subsingleton.elim i 0, hD', hF, hzero]

/-- A zero-framed tube that preserves orientation carries the twice twisted positive pattern to a
double. -/
theorem exists_tube_isWhiteheadDouble (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation o) : ∃ D, IsWhiteheadDouble o K 2 true D := by
  obtain ⟨F, hF⟩ := T.exists_eq_move 0 (k := 0) (by simp) 0
  refine ⟨F, T, hT, ho, F, fun s => ?_, Link.IsotopicB.refl F⟩
  rw [hF]
  refine congrArg (T 0) (Prod.ext (by
    simp [moveFst, moveSwing, stage, whiteheadPattern, whiteheadClasp]) ?_)
  simp [moveSnd, moveTurn, moveSwing, moveDisc, moveLevel, stage, whiteheadPattern, whiteheadClasp]

end Knot
