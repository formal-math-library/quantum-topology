/-
The round circle drawn by the diamond under a radial chart, and the stretches of the plane that
open it up from a point.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DrawnExamples
import Canon.Lemmas.Knot.Cobordism.Cap

/-!
# A radial chart of the round circle

The map that multiplies a point by the quotient of its two norms, the sum of the absolute values
and the Euclidean one, carries the diamond onto the round circle and is homogeneous.  Composed
with radial stretches it carries the scaled diamond of radius `coneLevel t` onto the level of the
cap at time `t`, continuously in time: at the apex the stretch is a square root.

## Main definitions

* `FoamCat.RoundCircle.target`, `FoamCat.RoundCircle.source`: the circle and the empty link drawn
  under the radial chart.
* `FoamCat.RoundCircle.cap`: the cap between them.
* `FoamCat.RoundCircle.level`: the homeomorphisms of the plane.

## Main results

* `FoamCat.RoundCircle.mem_cap_iff`: the cap lies at height zero over the moved scaled diamonds.
-/

open Real GlFoam Knot
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat.RoundCircle

open DrawnCurves

/-- The sum of the absolute values of the coordinates. -/
def taxi (q : ℝ × ℝ) : ℝ := |q.1| + |q.2|

/-- The Euclidean norm of the plane. -/
def eucl (q : ℝ × ℝ) : ℝ := √(q.1 ^ 2 + q.2 ^ 2)

theorem continuous_taxi : Continuous taxi := by unfold taxi; fun_prop

theorem continuous_eucl : Continuous eucl := by unfold eucl; fun_prop

theorem taxi_nonneg (q : ℝ × ℝ) : 0 ≤ taxi q := by unfold taxi; positivity

theorem taxi_smul {a : ℝ} (ha : 0 ≤ a) (q : ℝ × ℝ) : taxi (a • q) = a * taxi q := by
  simp [taxi, abs_mul, abs_of_nonneg ha, mul_add]

theorem eucl_smul {a : ℝ} (ha : 0 ≤ a) (q : ℝ × ℝ) : eucl (a • q) = a * eucl q := by
  rw [eucl, eucl, show (a • q).1 ^ 2 + (a • q).2 ^ 2 = a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring, sqrt_mul (sq_nonneg a),
    sqrt_sq ha]

theorem taxi_eq_zero {q : ℝ × ℝ} (h : taxi q = 0) : q = 0 := by
  have h1 := abs_nonneg q.1
  have h2 := abs_nonneg q.2
  unfold taxi at h
  exact Prod.ext (abs_eq_zero.1 (by linarith)) (abs_eq_zero.1 (by linarith))

theorem eucl_pos {q : ℝ × ℝ} (h : q ≠ 0) : 0 < eucl q := by
  refine sqrt_pos.2 ?_
  rcases not_and_or.1 (fun e => h (Prod.ext e.1 e.2)) with e | e
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero e)

theorem eucl_sq (q : ℝ × ℝ) : eucl q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := sq_sqrt (by positivity)

theorem eucl_le_taxi (q : ℝ × ℝ) : eucl q ≤ taxi q := by
  refine (sqrt_le_left (taxi_nonneg q)).2 ?_
  rw [taxi, ← sq_abs q.1, ← sq_abs q.2]
  nlinarith [mul_nonneg (abs_nonneg q.1) (abs_nonneg q.2)]

theorem norm_le_taxi (q : ℝ × ℝ) : ‖q‖ ≤ taxi q := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- A map that multiplies each point by a factor, with bounded values near the origin, is
continuous if the factor is continuous away from the origin. -/
theorem continuous_scale {ι : Type*} [TopologicalSpace ι] (a : ι → ℝ × ℝ → ℝ) (g : ι → ℝ × ℝ → ℝ)
    (ha : ∀ p : ι × (ℝ × ℝ), p.2 ≠ 0 → ContinuousAt (fun p : ι × (ℝ × ℝ) => a p.1 p.2) p)
    (hg : Continuous fun p : ι × (ℝ × ℝ) => g p.1 p.2) (hg0 : ∀ i, g i 0 = 0)
    (hle : ∀ i q, ‖a i q • q‖ ≤ g i q) :
    Continuous fun p : ι × (ℝ × ℝ) => a p.1 p.2 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 = 0
  · have h0 : a p.1 p.2 • p.2 = 0 := by rw [hp, smul_zero]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun y => hle y.1 y.2) ?_
    have := hg.tendsto p
    rwa [hp, hg0] at this
  · exact (ha p hp).smul continuous_snd.continuousAt

/-- The factor of the radial chart at time `t`. -/
def roundFactor (t : ℝ) (q : ℝ × ℝ) : ℝ := 1 - clampUnit t + clampUnit t * (taxi q / eucl q)

theorem roundFactor_pos (t : ℝ) {q : ℝ × ℝ} (h : q ≠ 0) : 0 < roundFactor t q := by
  obtain ⟨h0, h1⟩ := clampUnit_mem t
  have : 1 ≤ taxi q / eucl q := (one_le_div (eucl_pos h)).2 (eucl_le_taxi q)
  unfold roundFactor
  nlinarith

theorem roundFactor_smul (t : ℝ) {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    roundFactor t (a • q) = roundFactor t q := by
  rw [roundFactor, roundFactor, taxi_smul ha.le, eucl_smul ha.le, mul_div_mul_left _ _ ha.ne']

theorem roundFactor_le (t : ℝ) (q : ℝ × ℝ) : |roundFactor t q| ≤ 2 := by
  obtain ⟨h0, h1⟩ := clampUnit_mem t
  have hd0 : 0 ≤ taxi q / eucl q := div_nonneg (taxi_nonneg q) (sqrt_nonneg _)
  have hd : taxi q / eucl q ≤ 2 := by
    refine div_le_of_le_mul₀ (sqrt_nonneg _) zero_le_two ?_
    have h1 : |q.1| ≤ eucl q := abs_le_sqrt (by nlinarith [sq_nonneg q.2])
    have h2 : |q.2| ≤ eucl q := abs_le_sqrt (by nlinarith [sq_nonneg q.1])
    unfold taxi
    linarith
  unfold roundFactor
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

theorem roundFactor_continuousAt {p : ℝ × (ℝ × ℝ)} (h : p.2 ≠ 0) :
    ContinuousAt (fun p : ℝ × (ℝ × ℝ) => roundFactor p.1 p.2) p := by
  have hu : Continuous fun p : ℝ × (ℝ × ℝ) => clampUnit p.1 :=
    continuous_clampUnit.comp continuous_fst
  refine (continuous_const.sub hu).continuousAt.add (hu.continuousAt.mul ?_)
  exact ((continuous_taxi.comp continuous_snd).continuousAt).div
    ((continuous_eucl.comp continuous_snd).continuousAt) (eucl_pos h).ne'

/-- The radial chart at time `t`. -/
def roundMap (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := roundFactor t q • q
  invFun q := (roundFactor t q)⁻¹ • q
  left_inv q := by
    rcases eq_or_ne q 0 with rfl | h
    · simp
    show (roundFactor t (roundFactor t q • q))⁻¹ • roundFactor t q • q = q
    rw [roundFactor_smul t (roundFactor_pos t h), smul_smul,
      inv_mul_cancel₀ (roundFactor_pos t h).ne', one_smul]
  right_inv q := by
    rcases eq_or_ne q 0 with rfl | h
    · simp
    show roundFactor t ((roundFactor t q)⁻¹ • q) • (roundFactor t q)⁻¹ • q = q
    rw [roundFactor_smul t (inv_pos.2 (roundFactor_pos t h)), smul_smul,
      mul_inv_cancel₀ (roundFactor_pos t h).ne', one_smul]
  continuous_toFun := by
    refine (continuous_scale (ι := ℝ) roundFactor (fun _ q => 2 * ‖q‖)
      (fun p h => roundFactor_continuousAt h) (by fun_prop) (by simp) fun s q => ?_).comp
      (continuous_const.prodMk continuous_id)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (roundFactor_le s q) (norm_nonneg q)
  continuous_invFun := by
    refine (continuous_scale (ι := ℝ) (fun s q => (roundFactor s q)⁻¹) (fun _ q => taxi q)
      (fun p h => (roundFactor_continuousAt h).inv₀ (roundFactor_pos _ h).ne')
      (continuous_taxi.comp continuous_snd) (by simp [taxi]) fun s q => ?_).comp
      (continuous_const.prodMk continuous_id)
    rcases eq_or_ne q 0 with rfl | h
    · simp [taxi]
    have h1 : 1 ≤ roundFactor s q := by
      obtain ⟨h0, h1⟩ := clampUnit_mem s
      have : 1 ≤ taxi q / eucl q := (one_le_div (eucl_pos h)).2 (eucl_le_taxi q)
      unfold roundFactor
      nlinarith
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le h1)]
    exact (mul_le_of_le_one_left (norm_nonneg q) (inv_le_one_of_one_le₀ h1)).trans (norm_le_taxi q)

theorem continuous_roundMap : Continuous fun p : ℝ × (ℝ × ℝ) => roundMap p.1 p.2 :=
  continuous_scale roundFactor (fun _ q => 2 * ‖q‖) (fun _ h => roundFactor_continuousAt h)
    (by fun_prop) (by simp) fun s q => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (roundFactor_le s q) (norm_nonneg q)

/-- The radial chart. -/
def roundChart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := roundMap 1

theorem roundChart_apply (q : ℝ × ℝ) : roundChart q = (taxi q / eucl q) • q := by
  show roundFactor 1 q • q = _
  rw [roundFactor, clampUnit_one, sub_self, zero_add, one_mul]

/-- The radial chart carries the taxicab circles onto the round ones. -/
theorem eucl_roundChart (q : ℝ × ℝ) : eucl (roundChart q) = taxi q := by
  rcases eq_or_ne q 0 with rfl | h
  · simp [roundChart_apply, eucl, taxi]
  rw [roundChart_apply, eucl_smul (div_nonneg (taxi_nonneg q) (eucl_pos h).le),
    div_mul_cancel₀ _ (eucl_pos h).ne']

/-- The radial chart is the end of an isotopy of the plane. -/
theorem exists_isotopy : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = roundChart x :=
  ⟨⟨roundMap, continuous_roundMap, fun x => by
    show roundFactor 0 x • x = x
    simp [roundFactor, clampUnit_zero]⟩, fun _ => rfl⟩

/-- The angle of a point of the `e`-th side. -/
def roundParam (e : Fin 4) (s : ℝ) : ℝ := π / 2 * (e : ℕ) + (π / 4 + arctan (2 * s - 1))

theorem strictMono_roundParam (e : Fin 4) : StrictMono (roundParam e) := fun a b h =>
  by
    have := arctan_strictMono (show 2 * a - 1 < 2 * b - 1 by linarith)
    unfold roundParam
    linarith

theorem continuous_roundParam (e : Fin 4) : Continuous (roundParam e) :=
  continuous_const.add (continuous_const.add (continuous_arctan.comp (by fun_prop)))

theorem cos_sin_eighth (s : ℝ) :
    cos (π / 4 + arctan (2 * s - 1)) = (1 - s) / √((1 - s) ^ 2 + s ^ 2) ∧
      sin (π / 4 + arctan (2 * s - 1)) = s / √((1 - s) ^ 2 + s ^ 2) := by
  have hq : (1 : ℝ) + (2 * s - 1) ^ 2 = 2 * ((1 - s) ^ 2 + s ^ 2) := by ring
  have hp : 0 < (1 - s) ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (2 * s - 1)]
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have hne := (sqrt_pos.2 hp).ne'
  have hne2 := (sqrt_pos.2 (two_pos : (0 : ℝ) < 2)).ne'
  constructor
  · rw [cos_add, cos_pi_div_four, sin_pi_div_four, cos_arctan, sin_arctan, hq, sqrt_mul zero_le_two]
    field_simp
    ring
  · rw [sin_add, cos_pi_div_four, sin_pi_div_four, cos_arctan, sin_arctan, hq, sqrt_mul zero_le_two]
    field_simp
    ring

/-- The radial chart on the sides of the diamond. -/
theorem roundChart_lineMap (e : Fin 4) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    roundChart (AffineMap.lineMap (corner e) (corner (e + 1)) s) =
      (cos (roundParam e s), sin (roundParam e s)) := by
  obtain ⟨h0, h1⟩ := hs
  obtain ⟨hc, hd⟩ := cos_sin_eighth s
  rw [AffineMap.lineMap_apply_module', roundChart_apply, roundParam]
  generalize hu : π / 4 + arctan (2 * s - 1) = u at hc hd
  fin_cases e <;> simp [corner, taxi, eucl]
  · rw [hc, hd, abs_of_nonneg (show 0 ≤ -s + 1 by linarith), abs_of_nonneg h0,
      show (-s + 1) + s = (1 : ℝ) by ring, show (-s + 1) ^ 2 = (1 - s) ^ 2 by ring]
    constructor <;> ring
  · rw [show π / 2 + u = u + π / 2 by ring, cos_add_pi_div_two, sin_add_pi_div_two, hc, hd,
      abs_of_nonneg h0, abs_of_nonneg (show 0 ≤ -s + 1 by linarith),
      show s + (-s + 1) = (1 : ℝ) by ring, show (-s + 1) ^ 2 = (1 - s) ^ 2 by ring,
      add_comm (s ^ 2)]
    constructor <;> ring
  · rw [show π + u = u + π by ring, cos_add_pi, sin_add_pi, hc, hd, abs_of_nonneg h0,
      abs_of_nonpos (show s + -1 ≤ 0 by linarith),
      show -(s + -1) + s = (1 : ℝ) by ring, show (s + -1) ^ 2 = (1 - s) ^ 2 by ring]
    constructor <;> ring
  · rw [show π / 2 * 3 + u = u + π / 2 + π by ring, cos_add_pi, sin_add_pi, cos_add_pi_div_two,
      sin_add_pi_div_two, hc, hd, abs_of_nonneg h0, abs_of_nonpos (show s + -1 ≤ 0 by linarith),
      show s + -(s + -1) = (1 : ℝ) by ring, show (s + -1) ^ 2 = (1 - s) ^ 2 by ring,
      add_comm (s ^ 2)]
    constructor <;> ring

theorem roundParam_zero (e : Fin 4) : roundParam e 0 = circleParam e 0 := by
  rw [roundParam, circleParam, show (2 : ℝ) * 0 - 1 = -1 by norm_num, arctan_neg, arctan_one]
  ring

theorem roundParam_one (e : Fin 4) : roundParam e 1 = circleParam e 1 := by
  rw [roundParam, circleParam, show (2 : ℝ) * 1 - 1 = 1 by norm_num, arctan_one]
  ring

/-- The round circle drawn under the radial chart. -/
def target : DrawnLink where
  diagram := diamond true 1 one_pos
  uncoloured _ := rfl
  apart _ _ _ := .inl fun c => c.elim0
  numComponents := 1
  link := unknot
  chart := roundChart
  draws := by
    refine ⟨exists_isotopy, ⟨_, Diagram.Example.roundPlane_isProjectionOf_unknot⟩, fun _ => 0,
      roundParam, fun e => ⟨(continuous_roundParam e).continuousOn,
        (strictMono_roundParam e).strictMonoOn _, fun s hs => ?_⟩, fun e e' h => ?_, fun i θ => ?_,
      fun c => c.elim0⟩
    · exact (roundChart_lineMap e hs).symm
    · rw [roundParam_zero, roundParam_one]
      exact unknot_circleParam_next 1 one_pos 0 0 e e' h
    · obtain ⟨e, s, ⟨h0, h1⟩, h⟩ := exists_unknot_circleParam i 0 θ
      obtain ⟨s', hs', e'⟩ : circleParam e s ∈ roundParam e '' Set.Icc 0 1 := by
        refine intermediate_value_Icc zero_le_one (continuous_roundParam e).continuousOn ?_
        rw [roundParam_zero, roundParam_one]
        exact ⟨(strictMono_circleParam e).monotone h0, (strictMono_circleParam e).monotone h1⟩
      exact ⟨e, s', hs', h.trans (congrArg _ e'.symm)⟩

/-- The empty link drawn under the radial chart. -/
def source : DrawnLink where
  diagram := Witness.emptyDiagram
  uncoloured e := e.elim0
  apart e := e.elim0
  numComponents := 0
  link := DrawnExamples.noKnot
  chart := roundChart
  draws := ⟨exists_isotopy, ⟨DrawnExamples.noPlane, fun i => i.elim0, fun i => i.elim0⟩,
    fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun e => e.elim0,
    fun i => i.elim0, fun c => c.elim0⟩

/-- The cap from the empty link to the round circle. -/
def cap : LinkCobordism source.link target.link where
  carrier := capCobordism.carrier
  coframe := capCobordism.coframe
  exists_chart' := capCobordism.exists_chart'
  isCompact' := capCobordism.isCompact'
  bottom' := by
    obtain ⟨ε, hε, hb⟩ := capCobordism.bottom'
    exact ⟨ε, hε, fun t ht => ⟨fun x => ((hb t ht).1 x).trans
      ⟨fun hx => absurd hx (notMem_carrier_of_fin_zero _ x),
        fun hx => absurd hx (notMem_carrier_of_fin_zero _ x)⟩, fun i => i.elim0⟩⟩
  top' := capCobordism.top'

/-- The radius in the taxicab norm of the level of the birth foam at time `t`. -/
def coneLevel (t : ℝ) : ℝ := min 1 (4 * (t - 1 / 2))

/-- The ratio of the squared radius of the cap to `coneLevel`. -/
def capRatio (t : ℝ) : ℝ :=
  1 - smoothTransition (20 * t - 11) + smoothTransition (20 * t - 11) / max (1 / 5) (coneLevel t)

theorem continuous_coneLevel : Continuous coneLevel := by unfold coneLevel; fun_prop

theorem continuous_capRatio : Continuous capRatio := by
  have hσ : Continuous fun t : ℝ => smoothTransition (20 * t - 11) :=
    smoothTransition.continuous.comp (by fun_prop)
  refine (continuous_const.sub hσ).add (hσ.div (continuous_const.max continuous_coneLevel)
    fun t => ?_)
  exact (lt_max_of_lt_left (by norm_num)).ne'

theorem one_le_capRatio (t : ℝ) : 1 ≤ capRatio t := by
  have h0 := smoothTransition.nonneg (20 * t - 11)
  have hm : max (1 / 5) (coneLevel t) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have : smoothTransition (20 * t - 11) ≤
      smoothTransition (20 * t - 11) / max (1 / 5) (coneLevel t) :=
    le_div_self h0 (lt_max_of_lt_left (by norm_num)) hm
  unfold capRatio
  linarith

theorem capRatio_le (t : ℝ) : capRatio t ≤ 6 := by
  have h0 := smoothTransition.nonneg (20 * t - 11)
  have h1 := smoothTransition.le_one (20 * t - 11)
  have : smoothTransition (20 * t - 11) / max (1 / 5) (coneLevel t) ≤ 5 := by
    rw [div_le_iff₀ (lt_max_of_lt_left (by norm_num))]
    nlinarith [le_max_left (1 / 5 : ℝ) (coneLevel t)]
  unfold capRatio
  linarith

/-- The cap's squared radius is the ratio times the cone's radius. -/
theorem capProfile_eq (t : ℝ) : capProfile t = capRatio t * coneLevel t := by
  rcases le_total (4 * (t - 1 / 2)) (1 / 5) with ha | ha
  · rw [capRatio, coneLevel, min_eq_right (by linarith), capProfile,
      smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rcases le_total (4 * (t - 1 / 2)) 1 with hb | hb
    · have hne : 4 * (t - 1 / 2) ≠ 0 := by linarith
      rw [capRatio, coneLevel, min_eq_right hb, max_eq_right ha, capProfile, add_mul,
        div_mul_cancel₀ _ hne]
      ring
    · rw [capRatio, coneLevel, min_eq_left hb, max_eq_right (by norm_num),
        capProfile_of_ge (by linarith), smoothTransition.one_of_one_le (by linarith)]
      ring

theorem coneLevel_nonneg {t : ℝ} (h : 1 / 2 ≤ t) : 0 ≤ coneLevel t :=
  le_min zero_le_one (by linarith)

/-- The radial profile at time `t`: a square root near zero, the identity far out. -/
def profile (t r : ℝ) : ℝ := max r (√(capRatio t * r))

/-- The inverse profile. -/
def profileInv (t r : ℝ) : ℝ := min r (r ^ 2 / capRatio t)

theorem profileInv_profile (t : ℝ) {r : ℝ} (hr : 0 ≤ r) : profileInv t (profile t r) = r := by
  have hk : 0 < capRatio t := zero_lt_one.trans_le (one_le_capRatio t)
  have hs : √(capRatio t * r) ^ 2 = capRatio t * r := sq_sqrt (by positivity)
  have hn := sqrt_nonneg (capRatio t * r)
  unfold profile profileInv
  rcases le_total r (√(capRatio t * r)) with h | h
  · rw [max_eq_right h, hs, mul_div_cancel_left₀ r hk.ne', min_eq_right h]
  · rw [max_eq_left h, min_eq_left ((le_div_iff₀ hk).2 ?_)]
    nlinarith [mul_self_le_mul_self hn h]

theorem profile_profileInv (t : ℝ) {r : ℝ} (hr : 0 ≤ r) : profile t (profileInv t r) = r := by
  have hk : 0 < capRatio t := zero_lt_one.trans_le (one_le_capRatio t)
  unfold profile profileInv
  rcases le_total r (r ^ 2 / capRatio t) with h | h
  · rw [min_eq_left h, max_eq_left]
    rw [le_div_iff₀ hk] at h
    exact (sqrt_le_left hr).2 (by linarith)
  · rw [min_eq_right h, mul_div_cancel₀ _ hk.ne', sqrt_sq hr, max_eq_right h]

theorem profile_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < profile t r :=
  lt_max_of_lt_left hr

theorem profileInv_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < profileInv t r :=
  lt_min hr (div_pos (by positivity) (zero_lt_one.trans_le (one_le_capRatio t)))

theorem profile_of_le (t : ℝ) {r : ℝ} (hr : 6 ≤ r) : profile t r = r :=
  max_eq_left ((sqrt_le_left (by linarith)).2 (by nlinarith [capRatio_le t]))

/-- The profile carries the cone's radius to the cap's. -/
theorem profile_coneLevel {t : ℝ} (h : 1 / 2 ≤ t) :
    profile t (coneLevel t) = √(capProfile t) := by
  rw [profile, capProfile_eq t, max_eq_right]
  refine le_sqrt_of_sq_le ?_
  have h0 := coneLevel_nonneg h
  have h1 : coneLevel t ≤ 1 := min_le_left _ _
  nlinarith [one_le_capRatio t]

/-- The plane stretched by a profile that is positive on the positive numbers. -/
def scaled (f : ℝ → ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (f t (taxi q) / taxi q) • q

theorem taxi_scaled {f : ℝ → ℝ → ℝ} (t : ℝ) (hf : ∀ r, 0 < r → 0 < f t r) {q : ℝ × ℝ}
    (h : q ≠ 0) : taxi (scaled f t q) = f t (taxi q) := by
  have hq : 0 < taxi q := (taxi_nonneg q).lt_of_ne' fun e => h (taxi_eq_zero e)
  rw [scaled, taxi_smul (div_nonneg (hf _ hq).le hq.le), div_mul_cancel₀ _ hq.ne']

theorem scaled_scaled {f g : ℝ → ℝ → ℝ} (t : ℝ) (hf : ∀ r, 0 < r → 0 < f t r)
    (hgf : ∀ r, 0 ≤ r → g t (f t r) = r) (q : ℝ × ℝ) : scaled g t (scaled f t q) = q := by
  rcases eq_or_ne q 0 with rfl | h
  · simp [scaled]
  have hq : 0 < taxi q := (taxi_nonneg q).lt_of_ne' fun e => h (taxi_eq_zero e)
  rw [show scaled g t (scaled f t q) =
      (g t (taxi (scaled f t q)) / taxi (scaled f t q)) • scaled f t q from rfl,
    taxi_scaled t hf h, hgf _ hq.le, scaled, smul_smul,
    div_mul_div_cancel₀ (hf _ hq).ne', div_self hq.ne', one_smul]

theorem continuous_scaled {f : ℝ → ℝ → ℝ} (hc : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (h0 : ∀ t, f t 0 = 0) (hf : ∀ t r, 0 < r → 0 < f t r) :
    Continuous fun p : ℝ × (ℝ × ℝ) => scaled f p.1 p.2 := by
  have hcf : Continuous fun p : ℝ × (ℝ × ℝ) => f p.1 (taxi p.2) :=
    hc.comp (continuous_fst.prodMk (continuous_taxi.comp continuous_snd))
  refine continuous_scale (fun t q => f t (taxi q) / taxi q) (fun t q => f t (taxi q))
    (fun p h => hcf.continuousAt.div ((continuous_taxi.comp continuous_snd).continuousAt)
      fun e => h (taxi_eq_zero e)) hcf (fun t => by simp [taxi, h0]) fun t q => ?_
  rcases eq_or_ne q 0 with rfl | h
  · simp [taxi, h0]
  have hq : 0 < taxi q := (taxi_nonneg q).lt_of_ne' fun e => h (taxi_eq_zero e)
  exact (norm_le_taxi _).trans (taxi_scaled t (fun r hr => hf t r hr) h).le

theorem continuous_profile : Continuous fun p : ℝ × ℝ => profile p.1 p.2 :=
  continuous_snd.max (continuous_sqrt.comp
    ((continuous_capRatio.comp continuous_fst).mul continuous_snd))

theorem continuous_profileInv : Continuous fun p : ℝ × ℝ => profileInv p.1 p.2 :=
  continuous_snd.min ((continuous_snd.pow 2).div (continuous_capRatio.comp continuous_fst)
    fun p => (zero_lt_one.trans_le (one_le_capRatio p.1)).ne')

/-- The stretch of the plane at time `t`. -/
def stretch (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := scaled profile t
  invFun := scaled profileInv t
  left_inv := scaled_scaled t (fun _ => profile_pos t) fun _ => profileInv_profile t
  right_inv := scaled_scaled t (fun _ => profileInv_pos t) fun _ => profile_profileInv t
  continuous_toFun := (continuous_scaled continuous_profile (fun t => by simp [profile])
    fun t r => profile_pos t).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_scaled continuous_profileInv (fun t => by simp [profileInv])
    fun t r => profileInv_pos t).comp (continuous_const.prodMk continuous_id)

/-- The homeomorphism that places the level at time `t`. -/
def level (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (stretch t).trans roundChart

theorem continuous_level : Continuous fun p : ℝ × (ℝ × ℝ) => level p.1 p.2 :=
  roundChart.continuous.comp (continuous_scaled continuous_profile (fun t => by simp [profile])
    fun t r => profile_pos t)

/-- The radius of a moved point. -/
theorem eucl_level (t : ℝ) (q : ℝ × ℝ) : eucl (level t q) = profile t (taxi q) := by
  show eucl (roundChart (scaled profile t q)) = _
  rw [eucl_roundChart]
  rcases eq_or_ne q 0 with rfl | h
  · simp [scaled, profile, taxi]
  · exact taxi_scaled t (fun _ => profile_pos t) h

/-- Far out the placement does not move. -/
theorem level_eq_of_le (t : ℝ) {q : ℝ × ℝ} (h : 6 ≤ taxi q) : level t q = roundChart q := by
  show roundChart (scaled profile t q) = _
  rw [scaled, profile_of_le t h, div_self (by linarith), one_smul]

/-- At time one the diamond is placed by the radial chart. -/
theorem level_one {q : ℝ × ℝ} (h : taxi q = 1) : level 1 q = roundChart q := by
  have h1 : profile 1 1 = 1 := by
    have h2 := profile_coneLevel (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    rw [capProfile_of_ge (by norm_num), sqrt_one, coneLevel, min_eq_left (by norm_num)] at h2
    exact h2
  show roundChart (scaled profile 1 q) = _
  rw [scaled, h, h1, div_one, one_smul]

/-- The points of the cap at time `t` lie at height zero over the moved scaled diamond, for times
from one half on, and there are none before. -/
theorem mem_cap_iff (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ cap.carrier ↔
      x 2 = 0 ∧ 1 / 2 ≤ t ∧ ∃ q, taxi q = coneLevel t ∧ level t q = planeProj x := by
  show x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t ↔ _
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨ht, q, hq, hp⟩ => ?_⟩
  · have ht : 1 / 2 ≤ t := not_lt.1 fun ht => by
      nlinarith [capProfile_neg ht, sq_nonneg (x 0), sq_nonneg (x 1)]
    refine ⟨ht, (level t).symm (planeProj x), ?_, (level t).apply_symm_apply _⟩
    have h1 : profile t (taxi ((level t).symm (planeProj x))) = √(capProfile t) := by
      rw [← eucl_level, (level t).apply_symm_apply, eucl, ← h]
      rfl
    rw [← profile_coneLevel ht] at h1
    rw [← profileInv_profile t (taxi_nonneg ((level t).symm (planeProj x))), h1,
      profileInv_profile t (coneLevel_nonneg ht)]
  · have h1 := eucl_level t q
    rw [hp, hq, profile_coneLevel ht] at h1
    have h2 : eucl (planeProj x) ^ 2 = √(capProfile t) ^ 2 := congrArg (· ^ 2) h1
    have h3 : 0 ≤ capProfile t := by
      rw [capProfile_eq t]
      exact mul_nonneg (zero_le_one.trans (one_le_capRatio t)) (coneLevel_nonneg ht)
    rw [eucl_sq, sq_sqrt h3] at h2
    exact h2

end FoamCat.RoundCircle

end
