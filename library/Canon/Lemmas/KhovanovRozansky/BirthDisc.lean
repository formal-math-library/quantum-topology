import Canon.Topology.Knot.KhovanovRozansky.Cobordism.Movie
import Canon.Lemmas.KhovanovRozansky.MovieModels
import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The birth of a circle as a tangle cobordism

The creation of the small circle from the empty tangle by a Morse move whose trace stands still
near both ends, so that it is the carrier of a tangle cobordism. The diffeomorphisms of the move
are radial maps of the plane followed by the homothety by `1 / 4`: with `g r = r - 4 / r`, the
radial map with parameter `l > 0` carries the radius `r` to the one with `g` multiplied by `l`, so
it fixes the circle of radius `2`, its inverse has the parameter `l⁻¹` and its scale factor
`8 / den l (r ^ 2)` is smooth at the centre.

## Main results

* `KhovanovRozansky.BirthDisc.cobordism`: the disc, from no tangle to the small circle.
* `KhovanovRozansky.BirthDisc.isMorseMove`: it is swept out by a creation.
-/

open Set Filter Topology

noncomputable section

namespace KhovanovRozansky.BirthDisc

open MovieModels

/-! ### Radial maps of the plane -/

/-- The denominator of the scale factor of the radial map with parameter `l` at squared radius
`s`. -/
def den (l s : ℝ) : ℝ := √(l ^ 2 * (s - 4) ^ 2 + 16 * s) + l * (4 - s)

theorem radicand_pos {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    0 < l ^ 2 * (s - 4) ^ 2 + 16 * s := by
  rcases hs.lt_or_eq with h | rfl
  · positivity
  · nlinarith [sq_pos_of_pos hl]

theorem den_pos {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : 0 < den l s := by
  rcases hs.lt_or_eq with h | rfl
  · have : |l * (4 - s)| < √(l ^ 2 * (s - 4) ^ 2 + 16 * s) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    have := neg_abs_le (l * (4 - s))
    unfold den
    linarith
  · have := Real.sqrt_nonneg (l ^ 2 * (0 - 4) ^ 2 + 16 * 0)
    unfold den
    nlinarith

theorem den_sq {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    den l s ^ 2 = 2 * l * (4 - s) * den l s + 16 * s := by
  have h := Real.sq_sqrt (radicand_pos hl hs).le
  unfold den
  linear_combination h

/-- The denominator of the inverse map at the image radius. -/
theorem den_inv {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    den l⁻¹ (64 * s / den l s ^ 2) = 64 / den l s := by
  have hD := den_pos hl hs
  have hsq := den_sq hl hs
  set D := den l s with hDdef
  set σ := 64 * s / D ^ 2 with hσdef
  have hσ : 0 ≤ σ := by positivity
  have key : (64 / D) ^ 2 - 2 * l⁻¹ * (4 - σ) * (64 / D) - 16 * σ = 0 := by
    rw [hσdef]
    field_simp
    linear_combination (-8 : ℝ) * 64 * hsq
  have h1 : l⁻¹ ^ 2 * (σ - 4) ^ 2 + 16 * σ = (64 / D - l⁻¹ * (4 - σ)) ^ 2 := by
    linear_combination -key
  have h2 : 0 ≤ 64 / D - l⁻¹ * (4 - σ) := by
    have : 0 < 64 / D := by positivity
    nlinarith
  rw [den, h1, Real.sqrt_sq h2]
  ring

/-- The image radius `8 √s / den l s` is less than `2` exactly for radii less than `2`. -/
theorem lt_four_iff {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : 16 * s < den l s ^ 2 ↔ s < 4 := by
  rw [den_sq hl hs]
  have := den_pos hl hs
  constructor <;> intro h <;> nlinarith [mul_pos hl this]

/-! ### The time dependence -/

/-- The cut-off in time. -/
def cut (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 6) * Real.smoothTransition (3 - 2 * t)

/-- The squared radius before the radial map that is taken to the standard circle. -/
def pre (t : ℝ) : ℝ := 1 + cut t * (2 * t - 2)

theorem pre_mem (t : ℝ) : 1 / 2 ≤ pre t ∧ pre t ≤ 2 := by
  have h0 : 0 ≤ cut t :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : cut t ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  by_cases h : t ≤ 3 / 4
  · have : cut t = 0 := by
      simp [cut, Real.smoothTransition.zero_of_nonpos (by linarith : 8 * t - 6 ≤ 0)]
    simp [pre, this]; norm_num
  by_cases h' : 3 / 2 ≤ t
  · have : cut t = 0 := by
      simp [cut, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - 2 * t ≤ 0)]
    simp [pre, this]; norm_num
  push Not at h h'
  constructor <;> unfold pre <;> nlinarith

/-- The parameter of the radial map at the time `t`. -/
def num (t : ℝ) : ℝ := 3 * √(pre t) / (4 - pre t)

theorem num_pos (t : ℝ) : 0 < num t := by
  obtain ⟨h1, h2⟩ := pre_mem t
  exact div_pos (mul_pos three_pos (Real.sqrt_pos.2 (by linarith))) (by linarith)

theorem contDiff_num : ContDiff ℝ 1 num := by
  have hc : ContDiff ℝ 1 cut :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hp : ContDiff ℝ 1 pre := by unfold pre; fun_prop
  exact (contDiff_const.mul (hp.sqrt fun t => by have := (pre_mem t).1; linarith)).div
    (contDiff_const.sub hp) fun t => by have := (pre_mem t).2; linarith

/-- Near the upper end the radial map takes the handle to the circle of radius `1`. -/
theorem den_num_of_ge {t : ℝ} (h : 7 / 8 ≤ t) (h1 : t ≤ 1) :
    den (num t) (2 * t - 1) = 8 * √(2 * t - 1) := by
  have hc : cut t = 1 := by
    simp [cut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8 * t - 6),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - 2 * t)]
  have hp : pre t = 2 * t - 1 := by rw [pre, hc]; ring
  set s := 2 * t - 1
  have hs : 0 < s := by simp only [s]; linarith
  have h4 : 4 - s ≠ 0 := by simp only [s]; intro; linarith
  have hq := Real.sq_sqrt hs.le
  have hn : num t * (4 - s) = 3 * √s := by rw [num, hp]; field_simp
  have hr : num t ^ 2 * (s - 4) ^ 2 + 16 * s = (5 * √s) ^ 2 := by
    linear_combination (num t * (4 - s) + 3 * √s) * hn + (-16 : ℝ) * hq
  rw [den, hr, Real.sqrt_sq (by positivity), hn]
  ring

/-! ### The diffeomorphisms of the move -/

/-- The square of the distance from the vertical axis. -/
def rho (v : (ℝ × ℝ) × ℝ) : ℝ := v.1.1 ^ 2 + v.1.2 ^ 2

theorem rho_nonneg (v : (ℝ × ℝ) × ℝ) : 0 ≤ rho v := by unfold rho; positivity

/-- The map of the move at the time `t`: the radial map followed by the homothety by `1 / 4`. -/
def fwd (t : ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((2 / den (num t) (rho v) * v.1.1, 2 / den (num t) (rho v) * v.1.2), v.2)

/-- The inverse of `fwd t`. -/
def bwd (t : ℝ) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((32 / den (num t)⁻¹ (16 * rho v) * v.1.1, 32 / den (num t)⁻¹ (16 * rho v) * v.1.2), v.2)

theorem contDiff_den {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l s : X → ℝ}
    (hl : ContDiff ℝ 1 l) (hl0 : ∀ x, 0 < l x) (hs : ContDiff ℝ 1 s) (hs0 : ∀ x, 0 ≤ s x) :
    ContDiff ℝ 1 fun x => den (l x) (s x) := by
  unfold den
  exact (((hl.pow 2).mul ((hs.sub contDiff_const).pow 2)).add (contDiff_const.mul hs) |>.sqrt
    fun x => (radicand_pos (hl0 x) (hs0 x)).ne').add (hl.mul (contDiff_const.sub hs))

theorem contDiff_rho : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => rho q.2 := by
  unfold rho; fun_prop

theorem contDiff_fwd : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => fwd q.1 q.2 := by
  have hk : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => 2 / den (num q.1) (rho q.2) :=
    contDiff_const.div (contDiff_den (contDiff_num.comp contDiff_fst) (fun q => num_pos q.1)
      contDiff_rho fun q => rho_nonneg q.2) fun q => (den_pos (num_pos q.1) (rho_nonneg q.2)).ne'
  exact ((hk.mul (by fun_prop)).prodMk (hk.mul (by fun_prop))).prodMk (by fun_prop)

theorem contDiff_bwd : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => bwd q.1 q.2 := by
  have hn : ∀ q : ℝ × ((ℝ × ℝ) × ℝ), 0 < (num q.1)⁻¹ := fun q => inv_pos.2 (num_pos q.1)
  have hs : ∀ q : ℝ × ((ℝ × ℝ) × ℝ), 0 ≤ 16 * rho q.2 :=
    fun q => mul_nonneg (by norm_num) (rho_nonneg q.2)
  have hk : ContDiff ℝ 1 fun q : ℝ × ((ℝ × ℝ) × ℝ) => 32 / den (num q.1)⁻¹ (16 * rho q.2) :=
    contDiff_const.div (contDiff_den ((contDiff_num.comp contDiff_fst).inv
      fun q => (num_pos q.1).ne') hn (contDiff_const.mul contDiff_rho) hs)
      fun q => (den_pos (hn q) (hs q)).ne'
  exact ((hk.mul (by fun_prop)).prodMk (hk.mul (by fun_prop))).prodMk (by fun_prop)

theorem bwd_fwd (t : ℝ) (v : (ℝ × ℝ) × ℝ) : bwd t (fwd t v) = v := by
  have hl := num_pos t
  have hD := den_pos hl (rho_nonneg v)
  have e : 16 * rho (fwd t v) = 64 * rho v / den (num t) (rho v) ^ 2 := by
    simp only [rho, fwd]
    field_simp
    ring
  unfold bwd
  rw [e, den_inv hl (rho_nonneg v)]
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [fwd] <;> field_simp <;> ring

theorem fwd_bwd (t : ℝ) (v : (ℝ × ℝ) × ℝ) : fwd t (bwd t v) = v := by
  have hl := inv_pos.2 (num_pos t)
  have hs : 0 ≤ 16 * rho v := mul_nonneg (by norm_num) (rho_nonneg v)
  have hE := den_pos hl hs
  have e : rho (bwd t v) = 64 * (16 * rho v) / den (num t)⁻¹ (16 * rho v) ^ 2 := by
    simp only [rho, bwd]
    field_simp
    ring
  have h := den_inv hl hs
  rw [inv_inv, ← e] at h
  unfold fwd
  rw [h]
  unfold bwd
  generalize den (num t)⁻¹ (16 * rho v) = D at hE ⊢
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> field_simp <;> ring

/-- The diffeomorphisms of the creation. -/
def shrink (t : ℝ) : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun := fwd t
  invFun := bwd t
  left_inv := bwd_fwd t
  right_inv := fwd_bwd t
  continuous_toFun := Continuous.comp (g := fun q : ℝ × ((ℝ × ℝ) × ℝ) => fwd q.1 q.2)
    (f := fun v => (t, v)) contDiff_fwd.continuous (Continuous.prodMk_right t)
  continuous_invFun := Continuous.comp (g := fun q : ℝ × ((ℝ × ℝ) × ℝ) => bwd q.1 q.2)
    (f := fun v => (t, v)) contDiff_bwd.continuous (Continuous.prodMk_right t)

theorem shrink_mem_iff (t : ℝ) (v : (ℝ × ℝ) × ℝ) :
    (shrink t v).1 ∈ interior halfDisc ↔ v.1.1 ^ 2 + v.1.2 ^ 2 < 4 := by
  have hD := den_pos (num_pos t) (rho_nonneg v)
  rw [interior_halfDisc, ← show rho v = v.1.1 ^ 2 + v.1.2 ^ 2 from rfl,
    ← lt_four_iff (num_pos t) (rho_nonneg v)]
  show rho (fwd t v) < 1 / 4 ↔ _
  rw [show rho (fwd t v) = 4 * rho v / den (num t) (rho v) ^ 2 by
    simp only [rho, fwd]; field_simp; ring, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-! ### The disc -/

/-- The coefficient of the equation of the disc. -/
def coeff (t : ℝ) : ℝ := den (num t) (2 * t - 1) ^ 2 / 4

/-- The disc `coeff t * (x ^ 2 + y ^ 2) = 2 t - 1` in the plane `z = 0`. -/
def disc : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {q | q.1.2 = 0 ∧ q.2 ∈ Icc 0 1 ∧ coeff q.2 * (q.1.1.1 ^ 2 + q.1.1.2 ^ 2) = 2 * q.2 - 1}

theorem half_le_of_mem {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) : 1 / 2 ≤ q.2 := by
  have : 0 ≤ coeff q.2 * (q.1.1.1 ^ 2 + q.1.1.2 ^ 2) := by unfold coeff; positivity
  rw [hq.2.2] at this
  linarith

theorem coeff_pos {t : ℝ} (ht : 1 / 2 ≤ t) : 0 < coeff t := by
  have := den_pos (num_pos t) (s := 2 * t - 1) (by linarith)
  unfold coeff
  positivity

theorem coeff_of_ge {t : ℝ} (h : 7 / 8 ≤ t) (h1 : t ≤ 1) : coeff t = 16 * (2 * t - 1) := by
  rw [coeff, den_num_of_ge h h1, mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-- The parametrisation of the disc by the handle. -/
def param (a : ℝ × ℝ) : ((ℝ × ℝ) × ℝ) × ℝ :=
  (fwd ((1 + a.1 ^ 2 + a.2 ^ 2) / 2) (a, 0), (1 + a.1 ^ 2 + a.2 ^ 2) / 2)

/-- The point of the handle over a point of the disc. -/
def flat (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ × ℝ :=
  (den (num q.2) (2 * q.2 - 1) / 2 * q.1.1.1, den (num q.2) (2 * q.2 - 1) / 2 * q.1.1.2)

theorem param_time_sub (a : ℝ × ℝ) :
    2 * ((1 + a.1 ^ 2 + a.2 ^ 2) / 2) - 1 = rho (a, (0 : ℝ)) := by simp only [rho]; ring

theorem contDiff_param : ContDiff ℝ 1 param := by
  have ht : ContDiff ℝ 1 fun a : ℝ × ℝ => (1 + a.1 ^ 2 + a.2 ^ 2) / 2 := by fun_prop
  exact (contDiff_fwd.comp (ht.prodMk (contDiff_id.prodMk contDiff_const))).prodMk ht

theorem flat_param (a : ℝ × ℝ) : flat (param a) = a := by
  have hD := den_pos (num_pos ((1 + a.1 ^ 2 + a.2 ^ 2) / 2)) (rho_nonneg (a, (0 : ℝ)))
  simp only [flat, param, fwd, param_time_sub]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp

theorem param_eq (a : ℝ × ℝ) : (param a).1.2 = 0 ∧
    coeff (param a).2 * ((param a).1.1.1 ^ 2 + (param a).1.1.2 ^ 2) = 2 * (param a).2 - 1 := by
  have hD := den_pos (num_pos ((1 + a.1 ^ 2 + a.2 ^ 2) / 2)) (rho_nonneg (a, (0 : ℝ)))
  refine ⟨rfl, ?_⟩
  simp only [coeff, param, fwd, param_time_sub]
  field_simp
  simp only [rho]
  ring

/-- The closed unit disc of the handle. -/
def base : Set (ℝ × ℝ) := {a | a.1 ^ 2 + a.2 ^ 2 ≤ 1}

theorem param_mem {a : ℝ × ℝ} (ha : a ∈ base) : param a ∈ disc := by
  refine ⟨(param_eq a).1, ⟨?_, ?_⟩, (param_eq a).2⟩
  · show 0 ≤ (1 + a.1 ^ 2 + a.2 ^ 2) / 2
    positivity
  · show (1 + a.1 ^ 2 + a.2 ^ 2) / 2 ≤ 1
    linarith [show a.1 ^ 2 + a.2 ^ 2 ≤ 1 from ha]

theorem param_flat {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) :
    (flat q).1 ^ 2 + (flat q).2 ^ 2 = 2 * q.2 - 1 ∧ param (flat q) = q := by
  have ht := half_le_of_mem hq
  have hD := den_pos (num_pos q.2) (s := 2 * q.2 - 1) (by linarith)
  have h1 : (flat q).1 ^ 2 + (flat q).2 ^ 2 = 2 * q.2 - 1 := by
    rw [← hq.2.2]
    simp only [flat, coeff]
    ring
  refine ⟨h1, ?_⟩
  have et : (1 + (flat q).1 ^ 2 + (flat q).2 ^ 2) / 2 = q.2 := by linarith
  have er : rho (flat q, (0 : ℝ)) = 2 * q.2 - 1 := h1
  simp only [param, fwd, et, er]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) hq.1.symm) rfl <;> simp only [flat] <;> field_simp

theorem flat_mem {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) : flat q ∈ base := by
  show (flat q).1 ^ 2 + (flat q).2 ^ 2 ≤ 1
  rw [(param_flat hq).1]
  linarith [hq.2.1.2]

theorem image_param : param '' base = disc :=
  Subset.antisymm (image_subset_iff.2 fun _ => param_mem)
    fun q hq => ⟨flat q, flat_mem hq, (param_flat hq).2⟩

theorem isCompact_base : IsCompact base := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1)))
    (isClosed_le (by fun_prop) continuous_const) fun a ha => ?_
  have h : a.1 ^ 2 + a.2 ^ 2 ≤ 1 := ha
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

theorem isCompact_disc : IsCompact disc :=
  image_param ▸ isCompact_base.image contDiff_param.continuous

theorem rho_lt_of_mem {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) :
    q.1.1.1 ^ 2 + q.1.1.2 ^ 2 < 1 / 4 := by
  obtain ⟨a, ha, rfl⟩ := image_param.ge hq
  have h := (shrink_mem_iff ((1 + a.1 ^ 2 + a.2 ^ 2) / 2) (a, 0)).2
    (by linarith [show a.1 ^ 2 + a.2 ^ 2 ≤ 1 from ha])
  rwa [interior_halfDisc] at h

theorem mem_interior_of_mem {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) :
    q.1 ∈ interior unitBall := by
  rw [show interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} from
    FlatStrip.interior_ball]
  show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 < 1
  rw [hq.1]
  linarith [rho_lt_of_mem hq, show (0 : ℝ) ^ 2 = 0 by norm_num]

theorem param_mem_below {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    param (Complex.equivRealProdCLM z) ∈ disc ∩ {q | q.2 < 1} := by
  have hz : ‖z‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).2 (mem_ball_zero_iff.1 hz)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hz
  refine ⟨param_mem (show z.re ^ 2 + z.im ^ 2 ≤ 1 by nlinarith), ?_⟩
  show (1 + z.re ^ 2 + z.im ^ 2) / 2 < 1
  nlinarith

/-- The point of the disc over a point of the open unit disc of `ℂ`. -/
def chartHomeomorph : (disc ∩ {q | q.2 < 1} : Set _) ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun q := ⟨Complex.equivRealProdCLM.symm (flat q.1), by
    have h := (param_flat q.2.1).1
    have h1 : q.1.2 < 1 := q.2.2
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
    nlinarith⟩
  invFun z := ⟨param (Complex.equivRealProdCLM z.1), param_mem_below z.2⟩
  left_inv q := Subtype.ext (by
    simp only [ContinuousLinearEquiv.apply_symm_apply, (param_flat q.2.1).2])
  right_inv z := Subtype.ext (by simp only [flat_param, ContinuousLinearEquiv.symm_apply_apply])
  continuous_toFun := by
    refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp ?_) _
    have hn : Continuous fun q : (disc ∩ {q | q.2 < 1} : Set _) => num q.1.2 :=
      contDiff_num.continuous.comp (by fun_prop)
    unfold flat den
    fun_prop
  continuous_invFun := (contDiff_param.continuous.comp
    (Complex.equivRealProdCLM.continuous.comp continuous_subtype_val)).subtype_mk
      fun z => param_mem_below z.2

/-- Below the upper end the disc is a plane. -/
theorem exists_chart {q : ((ℝ × ℝ) × ℝ) × ℝ} (ht : q.2 < 1) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ Nonempty ((disc ∩ V : Set _) ≃ₜ ℝ × ℝ) :=
  ⟨_, isOpen_lt continuous_snd continuous_const, ht,
    ⟨chartHomeomorph.trans (Homeomorph.unitBall.symm.trans
      Complex.equivRealProdCLM.toHomeomorph)⟩⟩

/-! ### The orientation -/

theorem contDiffAt_coeff {t : ℝ} (ht : 1 / 2 ≤ t) : ContDiffAt ℝ 1 coeff t := by
  unfold coeff den
  have hn := contDiff_num.contDiffAt (x := t)
  have h := radicand_pos (num_pos t) (s := 2 * t - 1) (by linarith)
  exact ((((((hn.pow 2).mul (by fun_prop)).add (by fun_prop)).sqrt h.ne').add
    (hn.mul (by fun_prop))).pow 2).div_const 4

theorem continuous_deriv_coeff : Continuous fun q : disc => deriv coeff q.1.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  refine ContinuousAt.comp (g := deriv coeff) ?_ (by fun_prop)
  obtain ⟨u, hu, huo, htu⟩ := eventually_nhds_iff.1
    ((contDiffAt_coeff (half_le_of_mem q.2)).eventually (by simp))
  exact ((show ContDiffOn ℝ 1 coeff u from fun s hs => (hu s hs).contDiffWithinAt)
    |>.continuousOn_deriv_of_isOpen huo le_rfl).continuousAt (huo.mem_nhds htu)

/-- The last coordinate of the normal `(x, y, normalLast)` of the disc in `(x, y, t)`. -/
def normalLast (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ :=
  (deriv coeff q.2 * (q.1.1.1 ^ 2 + q.1.1.2 ^ 2) - 2) / (2 * coeff q.2)

/-- The length of that normal. -/
def normalLength (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ :=
  √(q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + normalLast q ^ 2)

theorem normalLength_pos {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) : 0 < normalLength q := by
  refine Real.sqrt_pos.2 ?_
  by_cases h : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0
  · have hm := coeff_pos (half_le_of_mem hq)
    have : normalLast q ≠ 0 := by
      rw [normalLast, h, mul_zero, zero_sub]
      exact div_ne_zero (by norm_num) (by positivity)
    positivity
  · positivity

theorem continuous_normalLast : Continuous fun q : disc => normalLast q.1 := by
  have hc : Continuous fun q : disc => coeff q.1.2 := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := coeff) (contDiffAt_coeff (half_le_of_mem q.2)).continuousAt
      (by fun_prop)
  have := continuous_deriv_coeff
  exact (by fun_prop : Continuous fun q : disc => deriv coeff q.1.2 *
    (q.1.1.1.1 ^ 2 + q.1.1.1.2 ^ 2) - 2).div (continuous_const.mul hc)
      fun q => by have := coeff_pos (half_le_of_mem q.2); positivity

/-- The plane of a point of the disc. -/
def plane (q : ((ℝ × ℝ) × ℝ) × ℝ) : Submodule ℝ (((ℝ × ℝ) × ℝ) × ℝ) where
  carrier := {w | w.1.2 = 0 ∧ q.1.1.1 * w.1.1.1 + q.1.1.2 * w.1.1.2 + normalLast q * w.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    refine ⟨by simp [a1, b1], ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    linear_combination a2 + b2
  smul_mem' := by
    rintro k a ⟨a1, a2⟩
    refine ⟨by simp [a1], ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination k * a2

/-- The function of `(x, y, t)` that vanishes on the disc. -/
def equation (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ :=
  coeff q.2 * (q.1.1.1 ^ 2 + q.1.1.2 ^ 2) - (2 * q.2 - 1)

/-- Over times in `[0, 1]` the disc is where the coordinate `z` and `equation` vanish. -/
theorem mem_disc_iff {q : ((ℝ × ℝ) × ℝ) × ℝ} :
    q ∈ disc ↔ q.1.2 = 0 ∧ q.2 ∈ Icc 0 1 ∧ equation q = 0 :=
  and_congr_right' (and_congr_right' sub_eq_zero.symm)

/-- The tangent vectors of a set on which the equations of the disc hold lie in the plane. -/
theorem mem_plane {S : Set (((ℝ × ℝ) × ℝ) × ℝ)} {q w : ((ℝ × ℝ) × ℝ) × ℝ}
    (hS : ∀ x ∈ S, x.1.2 = 0 ∧ equation x = 0) (hq : q ∈ S) (ht : 1 / 2 ≤ q.2)
    (hw : w ∈ tangentConeAt ℝ S q) : w ∈ plane q := by
  let X : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ))
  let Y : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ))
  let Z : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
    (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ)
  let T : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) ℝ
  have hm := ((contDiffAt_coeff ht).differentiableAt (by norm_num)).hasDerivAt
  have h1 : HasFDerivWithinAt equation _ S q :=
    (((hm.comp_hasFDerivAt q T.hasFDerivAt).mul
      ((X.hasFDerivAt.pow 2).add (Y.hasFDerivAt.pow 2))).sub
        ((T.hasFDerivAt.const_mul 2).sub_const 1)).hasFDerivWithinAt
  have e1 := h1.unique_on ((hasFDerivWithinAt_const (0 : ℝ) q S).congr
    (fun x hx => (hS x hx).2) (hS q hq).2) hw
  have e2 := Z.hasFDerivAt.hasFDerivWithinAt.unique_on
    ((hasFDerivWithinAt_const (0 : ℝ) q S).congr (fun x hx => (hS x hx).1) (hS q hq).1) hw
  refine ⟨by simpa [Z] using e2, ?_⟩
  have hc := (coeff_pos ht).ne'
  simp [X, Y, T] at e1
  unfold normalLast
  field_simp
  linear_combination e1

/-- The first vector of the frame. -/
def frameU (q : ((ℝ × ℝ) × ℝ) × ℝ) : ((ℝ × ℝ) × ℝ) × ℝ :=
  if q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0 then (((0, 1), 0), 0)
  else (((-q.1.1.2, q.1.1.1), 0), 0)

/-- The second vector of the frame. -/
def frameV (q : ((ℝ × ℝ) × ℝ) × ℝ) : ((ℝ × ℝ) × ℝ) × ℝ :=
  if q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0 then (((1, 0), 0), 0)
  else (normalLength q * (q.1.1.1 ^ 2 + q.1.1.2 ^ 2))⁻¹ •
    (((-normalLast q * q.1.1.1, -normalLast q * q.1.1.2), 0), q.1.1.1 ^ 2 + q.1.1.2 ^ 2)

/-- The frame spans the plane. -/
theorem span_frame {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) :
    Submodule.span ℝ {frameU q, frameV q} = plane q := by
  have hN := normalLength_pos hq
  have hm := coeff_pos (half_le_of_mem hq)
  by_cases h : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0
  · obtain ⟨hx, hy⟩ : q.1.1.1 = 0 ∧ q.1.1.2 = 0 := by constructor <;> nlinarith
    have hc : normalLast q ≠ 0 := by
      rw [normalLast, h, mul_zero, zero_sub]
      exact div_ne_zero (by norm_num) (by positivity)
    simp only [frameU, frameV, if_pos h]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w (rfl | rfl) <;> exact ⟨rfl, by simp [hx, hy]⟩
    · rintro w ⟨w1, w2⟩
      rw [hx, hy] at w2
      have w3 : w.2 = 0 := by simpa [hc] using w2
      rw [Submodule.mem_span_pair]
      exact ⟨w.1.1.2, w.1.1.1, by ext <;> simp [w1, w3]⟩
  · simp only [frameU, frameV, if_neg h]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w (rfl | rfl)
      · exact ⟨rfl, by simp; ring⟩
      · refine Submodule.smul_mem _ _ ⟨rfl, ?_⟩
        ring
    · rintro w ⟨w1, w2⟩
      rw [Submodule.mem_span_pair]
      refine ⟨(q.1.1.1 * w.1.1.2 - q.1.1.2 * w.1.1.1) / (q.1.1.1 ^ 2 + q.1.1.2 ^ 2),
        normalLength q * w.2, ?_⟩
      ext <;> simp [w1] <;> field_simp
      · linear_combination -q.1.1.1 * w2
      · linear_combination -q.1.1.2 * w2

/-- Every vector of the plane is tangent to the disc, up to span. -/
theorem span_tangentConeAt_disc {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) :
    Submodule.span ℝ (tangentConeAt ℝ disc q) = plane q := by
  have ht := half_le_of_mem hq
  apply le_antisymm
  · rw [Submodule.span_le]
    exact fun w => mem_plane (fun x hx => ⟨hx.1, (mem_disc_iff.1 hx).2.2⟩) hq ht
  have hb : UniqueDiffWithinAt ℝ base (flat q) := by
    refine uniqueDiffWithinAt_convex (fun a ha b hb u v hu hv huv => ?_) ?_
      (subset_closure (flat_mem hq))
    · have ha' : a.1 ^ 2 + a.2 ^ 2 ≤ 1 := ha
      have hb' : b.1 ^ 2 + b.2 ^ 2 ≤ 1 := hb
      show (u • a + v • b).1 ^ 2 + (u • a + v • b).2 ^ 2 ≤ 1
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      obtain rfl : v = 1 - u := by linarith
      nlinarith [mul_nonneg (mul_nonneg hu hv)
        (add_nonneg (sq_nonneg (a.1 - b.1)) (sq_nonneg (a.2 - b.2)))]
    · exact ⟨0, interior_maximal (t := {a : ℝ × ℝ | a.1 ^ 2 + a.2 ^ 2 < 1})
        (fun a (ha : a.1 ^ 2 + a.2 ^ 2 < 1) => le_of_lt (α := ℝ) ha)
        (isOpen_lt (by fun_prop) continuous_const) (by norm_num)⟩
  have htop : Submodule.span ℝ (tangentConeAt ℝ base (flat q)) = ⊤ := by
    refine SetLike.coe_injective ?_
    rw [← (Submodule.closed_of_finiteDimensional _).closure_eq,
      hb.dense_tangentConeAt.closure_eq, Submodule.top_coe]
  have hd : HasFDerivAt param (fderiv ℝ param (flat q)) (flat q) :=
    ((contDiff_param.differentiable (by norm_num)) _).hasFDerivAt
  set P := fderiv ℝ param (flat q)
  have hrange : P.toLinearMap.range ≤ Submodule.span ℝ (tangentConeAt ℝ disc q) := by
    rw [LinearMap.range_eq_map, ← htop, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    have := hd.hasFDerivWithinAt.mapsTo_tangent_cone hv
    rw [(param_flat hq).2, image_param] at this
    exact Submodule.subset_span this
  have hle : P.toLinearMap.range ≤ plane q := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ tangentConeAt ℝ univ (flat q) := by rw [tangentConeAt_univ]; trivial
    have := hd.hasFDerivWithinAt.mapsTo_tangent_cone hv
    rw [(param_flat hq).2, image_univ] at this
    refine mem_plane (S := range param) ?_ ⟨_, (param_flat hq).2⟩ ht this
    rintro _ ⟨a, rfl⟩
    exact ⟨rfl, sub_eq_zero.2 (param_eq a).2⟩
  have hinj : Function.Injective P := by
    have hf : DifferentiableAt ℝ flat q := by
      have hn : DifferentiableAt ℝ num q.2 := contDiff_num.differentiable (by norm_num) _
      have h := (radicand_pos (num_pos q.2) (s := 2 * q.2 - 1) (by linarith)).ne'
      have hN : DifferentiableAt ℝ (fun x : ((ℝ × ℝ) × ℝ) × ℝ => num x.2) q :=
        hn.comp q differentiableAt_snd
      unfold flat den
      fun_prop (disch := exact h)
    have hcomp : HasFDerivAt (flat ∘ param)
        ((fderiv ℝ flat q).comp P) (flat q) := by
      refine HasFDerivAt.comp (flat q) ?_ hd
      rw [(param_flat hq).2]
      exact hf.hasFDerivAt
    rw [show flat ∘ param = id from funext flat_param] at hcomp
    have he := (hasFDerivAt_id (flat q)).unique hcomp
    exact Function.LeftInverse.injective (g := fderiv ℝ flat q)
      fun v => (ContinuousLinearMap.ext_iff.1 he v).symm
  have hfin : Module.finrank ℝ (plane q) ≤ Module.finrank ℝ P.toLinearMap.range := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self,
      ← span_frame hq]
    classical
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  exact (Submodule.eq_of_le_of_finrank_le hle hfin).ge.trans hrange

/-- The bivector of a point. -/
def bivector (q : ((ℝ × ℝ) × ℝ) × ℝ) (i j : Fin 4) : ℝ :=
  (normalLength q)⁻¹ * (![![0, normalLast q, 0, -q.1.1.2], ![-normalLast q, 0, 0, q.1.1.1],
    ![0, 0, 0, 0], ![q.1.1.2, -q.1.1.1, 0, 0]] i j)

theorem continuous_bivector : Continuous fun q : disc => bivector q.1 := by
  have hc := continuous_normalLast
  have hN : Continuous fun q : disc => (normalLength q.1)⁻¹ :=
    Continuous.inv₀ (by unfold normalLength; fun_prop) fun q => (normalLength_pos q.2).ne'
  refine continuous_pi fun i => continuous_pi fun j => hN.mul ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The bivector is the wedge of the frame. -/
theorem bivector_eq {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) :
    bivector q = fun i j =>
      ![(frameU q).1.1.1, (frameU q).1.1.2, (frameU q).1.2, (frameU q).2] i *
        ![(frameV q).1.1.1, (frameV q).1.1.2, (frameV q).1.2, (frameV q).2] j -
      ![(frameU q).1.1.1, (frameU q).1.1.2, (frameU q).1.2, (frameU q).2] j *
        ![(frameV q).1.1.1, (frameV q).1.1.2, (frameV q).1.2, (frameV q).2] i := by
  have hN := normalLength_pos hq
  by_cases h : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0
  · obtain ⟨hx, hy⟩ : q.1.1.1 = 0 ∧ q.1.1.2 = 0 := by constructor <;> nlinarith
    have hneg : normalLast q < 0 := by
      have hm := coeff_pos (half_le_of_mem hq)
      rw [normalLast, h, mul_zero, zero_sub]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hl : normalLength q = -normalLast q := by
      rw [normalLength, h, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [bivector, frameU, frameV, hx, hy, hl, inv_mul_cancel₀ hneg.ne]
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [bivector, frameU, frameV, h] <;> field_simp <;> ring

theorem sum_bivector_sq {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ disc) :
    ∑ i, ∑ j, bivector q i j ^ 2 = 2 := by
  have hN := normalLength_pos hq
  have hsq : normalLength q ^ 2 = q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + normalLast q ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp [Fin.sum_univ_four, bivector]
  field_simp
  linear_combination (-2 : ℝ) * hsq

/-- A vector killed by the bivector is a multiple of the normal. -/
theorem exists_eq_smul {x y c a b d : ℝ} (hs : 0 < x ^ 2 + y ^ 2 + c ^ 2)
    (g0 : y * d - c * b = 0) (g1 : c * a - x * d = 0) (g3 : x * b - y * a = 0) :
    ∃ μ : ℝ, a = μ * x ∧ b = μ * y ∧ d = μ * c := by
  refine ⟨(a * x + b * y + d * c) / (x ^ 2 + y ^ 2 + c ^ 2), ?_, ?_, ?_⟩ <;> field_simp
  · linear_combination c * g1 - y * g3
  · linear_combination x * g3 - c * g0
  · linear_combination y * g0 - x * g1

/-- A multiple `μ` that balances an error of size `ε * |μ * c|` against a larger main term is
zero. -/
theorem eq_zero_of_error {μ c A R E ε : ℝ} (hε : 0 ≤ ε) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (h : μ * A + R * E = 0) (hE : |E| ≤ ε * |μ * c|) (hA : ε * |c| < A) : μ = 0 := by
  by_contra hne
  have hμ : 0 < |μ| := abs_pos.2 hne
  have hA0 : 0 < A := lt_of_le_of_lt (by positivity) hA
  have h1 : |μ| * A ≤ ε * |c| * |μ| := by
    rw [← abs_of_pos hA0, ← abs_mul, show μ * A = -(R * E) by linarith, abs_neg, abs_mul,
      abs_of_nonneg hR0]
    calc R * |E| ≤ 1 * (ε * |μ * c|) := mul_le_mul hR1 hE (abs_nonneg _) zero_le_one
      _ = ε * |c| * |μ| := by rw [one_mul, abs_mul]; ring
  nlinarith [mul_lt_mul_of_pos_left hA hμ]

/-- Near a point the disc is a graph over its tangent plane. -/
theorem eventually_eq_of_bivector (p : disc) : ∀ᶠ r : disc × disc in 𝓝 (p, p),
    (∀ j, ∑ i, (![r.1.1.1.1.1, r.1.1.1.1.2, r.1.1.1.2, r.1.1.2] i -
      ![r.2.1.1.1.1, r.2.1.1.1.2, r.2.1.1.2, r.2.1.2] i) * bivector p.1 i j = 0) → r.1 = r.2 := by
  obtain ⟨x, hx⟩ : ∃ x, p.1.1.1.1 = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, p.1.1.1.2 = y := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, normalLast p.1 = c := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, coeff p.1.2 = m := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', deriv coeff p.1.2 = m' := ⟨_, rfl⟩
  have ht := half_le_of_mem p.2
  have hm0 : 0 < m := hm ▸ coeff_pos ht
  have hN := normalLength_pos p.2
  have hsq : 0 < x ^ 2 + y ^ 2 + c ^ 2 := by
    rw [← hx, ← hy, ← hc]; exact Real.sqrt_pos.1 hN
  have e : (x ^ 2 + y ^ 2) * m' - 2 = 2 * m * c := by
    rw [← hx, ← hy, ← hc, ← hm, ← hm', normalLast]
    field_simp [(coeff_pos ht).ne']
  have hd : HasStrictDerivAt coeff m' p.1.2 :=
    hm' ▸ (contDiffAt_coeff ht).hasStrictDerivAt one_ne_zero
  obtain ⟨ε, hε⟩ : ∃ ε, m * (x ^ 2 + y ^ 2 + c ^ 2) / (|c| + 1) = ε := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [← hε]; positivity
  have happrox : ∀ᶠ s : ℝ × ℝ in 𝓝 (p.1.2, p.1.2),
      |coeff s.1 - coeff s.2 - (s.1 - s.2) * m'| ≤ ε * |s.1 - s.2| := by
    filter_upwards [hd.isLittleO.def hε0] with s hs
    simpa [mul_comm] using hs
  have htend : Tendsto (fun r : disc × disc => (r.1.1.2, r.2.1.2)) (𝓝 (p, p))
      (𝓝 (p.1.2, p.1.2)) :=
    (show Continuous fun r : disc × disc => (r.1.1.2, r.2.1.2) by fun_prop).continuousAt
  have hcont : ContinuousAt (fun r : disc × disc =>
      coeff r.1.1.2 * ((r.1.1.1.1.1 + r.2.1.1.1.1) * x + (r.1.1.1.1.2 + r.2.1.1.1.2) * y) +
        ((r.2.1.1.1.1 ^ 2 + r.2.1.1.1.2 ^ 2) * m' - 2) * c) (p, p) := by
    refine ((ContinuousAt.comp (g := coeff) (contDiffAt_coeff ht).continuousAt
      (f := fun r : disc × disc => r.1.1.2) (x := (p, p)) ?_).mul ?_).add ?_
    all_goals exact Continuous.continuousAt (by fun_prop)
  have hval : ε * |c| < coeff p.1.2 *
      ((p.1.1.1.1 + p.1.1.1.1) * x + (p.1.1.1.2 + p.1.1.1.2) * y) +
        ((p.1.1.1.1 ^ 2 + p.1.1.1.2 ^ 2) * m' - 2) * c := by
    rw [hx, hy, hm, e, ← hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hm0 hsq, abs_nonneg c, mul_nonneg (mul_pos hm0 hsq).le (abs_nonneg c)]
  filter_upwards [htend.eventually happrox, hcont.eventually (lt_mem_nhds hval)] with r hr hA h
  obtain ⟨q, q'⟩ := r
  have hz : q.1.1.2 = q'.1.1.2 := q.2.1.trans q'.2.1.symm
  have h0 := h 0
  have h1 := h 1
  have h3 := h 3
  simp [Fin.sum_univ_four, bivector, hz, hx, hy, hc] at h0 h1 h3
  have hNi : (normalLength p.1)⁻¹ ≠ 0 := inv_ne_zero hN.ne'
  have g0 : y * (q.1.2 - q'.1.2) - c * (q.1.1.1.2 - q'.1.1.1.2) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hNi
    linear_combination h0
  have g1 : c * (q.1.1.1.1 - q'.1.1.1.1) - x * (q.1.2 - q'.1.2) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hNi
    linear_combination h1
  have g3 : x * (q.1.1.1.2 - q'.1.1.1.2) - y * (q.1.1.1.1 - q'.1.1.1.1) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hNi
    linear_combination h3
  obtain ⟨μ, ea, eb, ed⟩ := exists_eq_smul hsq g0 g1 g3
  have hμ : μ = 0 := by
    refine eq_zero_of_error (R := q'.1.1.1.1 ^ 2 + q'.1.1.1.2 ^ 2)
      (E := coeff q.1.2 - coeff q'.1.2 - (q.1.2 - q'.1.2) * m') hε0.le (by positivity)
      (by linarith [rho_lt_of_mem q'.2]) ?_ (ed ▸ hr) hA
    linear_combination q.2.2.2 - q'.2.2.2 -
      coeff q.1.2 * (q.1.1.1.1 + q'.1.1.1.1) * ea -
      coeff q.1.2 * (q.1.1.1.2 + q'.1.1.1.2) * eb -
      ((q'.1.1.1.1 ^ 2 + q'.1.1.1.2 ^ 2) * m' - 2) * ed
  rw [hμ, zero_mul] at ea eb ed
  exact Subtype.ext (Prod.ext (Prod.ext (Prod.ext (sub_eq_zero.1 ea) (sub_eq_zero.1 eb)) hz)
    (sub_eq_zero.1 ed))

/-- The orientation of the disc that induces the direction of the small circle above. -/
def orientation : Khovanov.SurfaceOrientation disc where
  toFun q := bivector q.1
  continuous_toFun := continuous_bivector
  exists_frame q := ⟨frameU q.1, frameV q.1,
    (span_frame q.2).trans (span_tangentConeAt_disc q.2).symm, bivector_eq q.2, sum_bivector_sq q.2⟩
  locally_graph p := eventually_eq_of_bivector p

/-! ### The cobordism and the move -/

theorem mem_disc_iff_of_ge {q : ((ℝ × ℝ) × ℝ) × ℝ} (h : 7 / 8 ≤ q.2) (h1 : q.2 ≤ 1) :
    q ∈ disc ↔ q.1 ∈ range smallCircle.emb := by
  rw [range_smallCircle]
  show _ ∧ _ ∧ _ ↔ _ ∧ _
  rw [coeff_of_ge h h1]
  constructor
  · rintro ⟨hz, -, he⟩
    exact ⟨mul_left_cancel₀ (show 16 * (2 * q.2 - 1) ≠ 0 by linarith)
      (he.trans (by ring)), hz⟩
  · rintro ⟨he, hz⟩
    exact ⟨hz, ⟨by linarith, h1⟩, by rw [he]; ring⟩

/-- The half of the small circle in front of a point lies on one side of the line through it. -/
theorem forwardArc_subset (x : smallCircle.N.space) :
    smallCircle.emb '' smallCircle.N.forwardArc x ⊆ {v | v.2 = 0 ∧
      v.1.1 ^ 2 + v.1.2 ^ 2 = 1 / 16 ∧
      0 ≤ (smallCircle.emb x).1.1 * v.1.2 - (smallCircle.emb x).1.2 * v.1.1} := by
  rintro _ ⟨_, hy, rfl⟩
  rcases x with ⟨t, -⟩ | ⟨j, θ⟩
  · exact isEmptyElim t
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hy
  refine ⟨(range_smallCircle.le (mem_range_self _)).2,
    (range_smallCircle.le (mem_range_self _)).1, ?_⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective θ
  show 0 ≤ (halfMap (CircleCorner.circlePoint _)).1.1 *
      (halfMap (CircleCorner.circlePoint _)).1.2 -
    (halfMap (CircleCorner.circlePoint _)).1.2 * (halfMap (CircleCorner.circlePoint _)).1.1
  rw [← AddCircle.coe_add, CircleCorner.circlePoint_coe, CircleCorner.circlePoint_coe]
  have h : 0 ≤ Real.sin (2 * Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have e : Real.sin (2 * Real.pi * r) =
      Real.sin (2 * Real.pi * (u + r) - 2 * Real.pi * u) := by ring_nf
  rw [e, Real.sin_sub] at h
  simp [halfMap, CircleCorner.circlePath]
  linarith

/-- At the upper end the orientation is the direction of the small circle followed by the time. -/
theorem bivector_boundary {q : ((ℝ × ℝ) × ℝ) × ℝ} (h1 : q.2 = 1) (x : smallCircle.N.space)
    (hqx : q.1 = smallCircle.emb x) {w : (ℝ × ℝ) × ℝ}
    (hw : w ∈ posTangentConeAt (smallCircle.emb '' smallCircle.N.forwardArc x) (smallCircle.emb x))
    (hw0 : w ≠ 0) :
    ∃ k > 0, bivector q = fun a b =>
      k * ((![w.1.1, w.1.2, w.2, 0] : Fin 4 → ℝ) a * (if b = 3 then 1 else 0) -
        (![w.1.1, w.1.2, w.2, 0] : Fin 4 → ℝ) b * (if a = 3 then 1 else 0)) := by
  have hsub := forwardArc_subset x
  set v := smallCircle.emb x with hv
  have hvmem : v ∈ smallCircle.emb '' smallCircle.N.forwardArc x := by
    refine ⟨x, ?_, rfl⟩
    rcases x with ⟨t, -⟩ | ⟨j, θ⟩
    · exact isEmptyElim t
    · exact ⟨0, by norm_num, by simp⟩
  obtain ⟨hz, hr, -⟩ := hsub hvmem
  let X : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Y : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Z : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hw' : w ∈ tangentConeAt ℝ (smallCircle.emb '' smallCircle.N.forwardArc x) v :=
    tangentConeAt_mono_field hw
  have e1 := (Z.hasFDerivAt.hasFDerivWithinAt).unique_on
    ((hasFDerivWithinAt_const (0 : ℝ) v _).congr (fun u hu => (hsub hu).1) hz) hw'
  have e2 := (((X.hasFDerivAt.pow 2).add (Y.hasFDerivAt.pow 2)).hasFDerivWithinAt).unique_on
    ((hasFDerivWithinAt_const (1 / 16 : ℝ) v _).congr (fun u hu => (hsub hu).2.1) hr) hw'
  simp [X, Y, Z] at e1 e2
  have hmin : IsLocalMinOn (fun u : (ℝ × ℝ) × ℝ => (v.1.1 • Y - v.1.2 • X) u)
      (smallCircle.emb '' smallCircle.N.forwardArc x) v :=
    eventually_of_mem self_mem_nhdsWithin fun u hu => by
      have := (hsub hu).2.2
      simpa [X, Y, mul_comm] using this
  have e3 := hmin.hasFDerivWithinAt_nonneg
    (v.1.1 • Y - v.1.2 • X).hasFDerivAt.hasFDerivWithinAt hw
  simp [X, Y] at e3
  set k := v.1.1 * w.1.2 - v.1.2 * w.1.1 with hk
  have ew1 : w.1.1 = -(16 * k) * v.1.2 := by
    linear_combination (16 * v.1.1 / 2) * e2 - (16 * w.1.1) * hr
  have ew2 : w.1.2 = 16 * k * v.1.1 := by
    linear_combination (16 * v.1.2 / 2) * e2 - (16 * w.1.2) * hr
  have hk0 : 0 < k := by
    refine lt_of_le_of_ne (by linarith) fun h => hw0 ?_
    rw [← h] at ew1 ew2
    exact Prod.ext (Prod.ext (by simpa using ew1) (by simpa using ew2)) e1
  have hc : normalLast q = 0 := by
    have hm : HasDerivWithinAt coeff 32 (Icc (7 / 8) 1) 1 := by
      refine (((hasDerivAt_id' (1 : ℝ)).const_mul 2).sub_const 1 |>.const_mul 16).hasDerivWithinAt
        |>.congr (fun t ht => coeff_of_ge ht.1 ht.2) (coeff_of_ge (by norm_num) le_rfl)
        |>.congr_deriv (by norm_num)
    have hd : deriv coeff 1 = 32 := (uniqueDiffOn_Icc (by norm_num) _ (by norm_num)).eq_deriv _
      ((contDiffAt_coeff (by norm_num)).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
      hm
    rw [normalLast, hqx, h1, hd, hr]
    norm_num
  have hl : normalLength q = 1 / 4 := by
    rw [normalLength, hc, hqx, hr, show (1 / 16 : ℝ) + 0 ^ 2 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨1 / (4 * k), by positivity, ?_⟩
  funext a b
  show bivector q a b = _
  fin_cases a <;> fin_cases b <;>
    simp [bivector, hc, hl, hqx, ew1, ew2, e1] <;> field_simp <;> ring

/-- The birth of the small circle, as a tangle cobordism. -/
def cobordism : TangleCobordism noTangle smallCircle where
  carrier := disc
  isCompact := isCompact_disc
  subset q hq := ⟨interior_subset (mem_interior_of_mem hq), hq.2.1⟩
  collar := by
    refine ⟨1 / 8, by norm_num, fun q => ⟨fun h => ?_,
      fun h => mem_disc_iff_of_ge (by linarith [h.1]) h.2⟩⟩
    exact ⟨fun hq => absurd (half_le_of_mem hq) (by linarith [h.2]),
      fun hq => isEmptyElim (α := noObj.space) hq.choose⟩
  side q hq := ⟨fun h => absurd (mem_interior_of_mem hq) h, fun h => h.choose.elim⟩
  locallyEuclidean _ _ _ ht := exists_chart ht.2
  sideChart q hq hi _ := absurd (mem_interior_of_mem hq) hi
  orientation := orientation
  orientation_boundary q L x hL hqx w hw hw0 := by
    rcases hL with ⟨-, h0⟩ | ⟨rfl, h1⟩
    · linarith [half_le_of_mem q.2]
    · exact bivector_boundary h1 x hqx hw hw0

/-- What the creation sweeps out is the disc. -/
theorem morseTrace_eq :
    BallTangle.morseTrace 0 halfDisc shrink noTangle 0 1 = disc := by
  ext q
  constructor
  · rintro (⟨-, ⟨y, -⟩, -⟩ | ⟨v, ⟨hz, -, hI, he⟩, rfl⟩)
    · exact isEmptyElim (α := noObj.space) y
    · simp only [Fin.val_zero, zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat, one_mul] at he
      rw [Set.mem_Icc] at hI
      norm_num at hI
      have hs : v.1.1.1 ^ 2 + v.1.1.2 ^ 2 = 2 * v.2 - 1 := by linarith
      have et : (1 + v.1.1.1 ^ 2 + v.1.1.2 ^ 2) / 2 = v.2 := by linarith
      have : param v.1.1 = (fwd v.2 v.1, v.2) := by
        simp only [param, et]
        rw [← hz]
      convert param_mem (a := v.1.1) (show v.1.1.1 ^ 2 + v.1.1.2 ^ 2 ≤ 1 by linarith) using 1
      rw [this]
      exact Prod.ext rfl (by show 0 + (1 - 0) * v.2 = v.2; ring)
  · intro hq
    obtain ⟨h1, h2⟩ := param_flat hq
    refine Or.inr ⟨((flat q, 0), q.2), ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · show (flat q).1 ^ 2 + (flat q).2 ^ 2 < 4
      linarith [hq.2.1.2]
    · show q.2 ∈ Icc (1 / 2 - 1 / 2 : ℝ) (1 / 2 + 1 / 2)
      norm_num
      exact hq.2.1
    · simp only [Fin.val_zero, zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat, one_mul]
      rw [h1]
      ring
    · refine Prod.ext ?_ (by show 0 + (1 - 0) * q.2 = q.2; ring)
      have et : (1 + (flat q).1 ^ 2 + (flat q).2 ^ 2) / 2 = q.2 := by linarith
      show fwd q.2 (flat q, 0) = q.1
      exact et ▸ congrArg Prod.fst h2

/-- The disc is the trace of a creation in the disc of radius `1 / 2`. -/
theorem isMorseMove : BallTangle.IsMorseMove 0 halfDisc shrink noTangle smallCircle := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨contDiff_fwd, contDiff_bwd, shrink_mem_iff⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun z => planeHomeomorph.symm z,
      planeHomeomorph.symm.isEmbedding.comp IsEmbedding.subtypeVal, by
        rw [halfDisc_eq_preimage, ← planeHomeomorph.image_symm]
        ext x
        simp⟩
  · exact eq_empty_iff_forall_notMem.2 fun x ⟨⟨y, _⟩, _⟩ =>
      isEmptyElim (α := noObj.space) y
  · refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨y, y', hne, hy, hy'⟩, _⟩ => hne
      (smallCircle.isEmbedding.injective (Prod.ext (hy.trans hy'.symm) ?_))
    rw [(range_smallCircle.le (mem_range_self y)).2, (range_smallCircle.le (mem_range_self y')).2]
  · rw [morseTrace_eq]
    exact isCompact_disc.isClosed
  · rw [morseTrace_eq]
    exact cobordism.subset
  · rw [morseTrace_eq]
    obtain ⟨ε, hε, hc⟩ := cobordism.collar
    ext v
    exact (hc (v, 0)).1 ⟨le_refl 0, hε.le⟩
  · rw [morseTrace_eq]
    ext v
    exact mem_disc_iff_of_ge (q := (v, 1)) (by norm_num) le_rfl
  · intro y
    exact isEmptyElim (α := noObj.space) y

end KhovanovRozansky.BirthDisc
