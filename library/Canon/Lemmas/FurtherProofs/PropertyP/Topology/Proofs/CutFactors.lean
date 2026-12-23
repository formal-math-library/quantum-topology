/-
The two factors of the map to the circle that cuts a side along a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate

/-!
# The factors of the cut

Let `E` be a map to the circle that turns outside the side `0 ≤ h`, and `Φ` one whose fibre over `1`
cuts the side in a sheet.  The side that is left is `ε ≤ |Φ - 1|² h`.  The map that turns outside it
is the product of two: `sheetTurn` is `Φ` far from the side, and on it turns only near the sheet;
`edgePower` is a power of `-E` far from the side, and `1` on it.

## Main definitions

* `FurtherProofs.PropertyP.cutSide`
* `FurtherProofs.PropertyP.sheetTurn`, `FurtherProofs.PropertyP.edgePower`

## Main results

* `FurtherProofs.PropertyP.turnRate_sheetTurn`, `FurtherProofs.PropertyP.turnRate_edgePower`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- A smooth increasing function that is `δ / 2` up to there and the identity from `δ` on. -/
def raise (δ t : ℝ) : ℝ := δ / 2 + Real.smoothTransition (2 * t / δ - 1) * (t - δ / 2)

variable {δ d m t : ℝ}

/-- From `δ` on it is the identity. -/
theorem raise_of_le (hδ : 0 < δ) (ht : δ ≤ t) : raise δ t = t := by
  have h1 : 1 ≤ 2 * t / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith
  rw [raise, Real.smoothTransition.one_of_one_le h1]
  ring

/-- It is positive. -/
theorem raise_pos (hδ : 0 < δ) : 0 < raise δ t := by
  have h1 := Real.smoothTransition.nonneg (2 * t / δ - 1)
  rw [raise]
  rcases le_or_gt (δ / 2) t with h | h
  · have := mul_nonneg h1 (sub_nonneg.2 h)
    linarith
  · have h2 : 2 * t / δ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hδ]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h2]
    linarith

/-- It is smooth. -/
theorem contDiff_raise : ContDiff ℝ ∞ (raise δ) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)).mul
    (contDiff_id.sub contDiff_const))

/-- It is increasing. -/
theorem monotone_raise (hδ : 0 < δ) : Monotone (raise δ) := fun a b hab => by
  have h1 := Real.smoothTransition.nonneg (2 * a / δ - 1)
  have h2 : Real.smoothTransition (2 * a / δ - 1) ≤ Real.smoothTransition (2 * b / δ - 1) :=
    Real.smoothTransition.monotone (by gcongr)
  rw [raise, raise]
  rcases le_or_gt (δ / 2) b with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h)]
  · have h3 : ∀ t < δ / 2, Real.smoothTransition (2 * t / δ - 1) = 0 := fun t ht =>
      Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_le_one hδ]
        linarith)
    rw [h3 b h, h3 a (hab.trans_lt h), zero_mul, zero_mul]

/-- Up to `δ / 2` it is flat. -/
theorem deriv_raise_of_nonpos (hδ : 0 < δ) (ht : t ≤ 0) : deriv (raise δ) t = 0 := by
  have h1 : raise δ =ᶠ[𝓝 t] fun _ => δ / 2 :=
    (eventually_lt_nhds (by linarith : t < δ / 2)).mono fun s hs => by
      rw [raise, Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_le_one hδ]
        linarith), zero_mul, add_zero]
  rw [h1.deriv_eq, deriv_const]

/-- Beyond `δ` its slope is one. -/
theorem deriv_raise_of_lt (hδ : 0 < δ) (ht : δ < t) : deriv (raise δ) t = 1 := by
  have h1 : raise δ =ᶠ[𝓝 t] id := (eventually_gt_nhds ht).mono fun s hs => raise_of_le hδ hs.le
  rw [h1.deriv_eq, deriv_id]

/-- A smooth function that falls from `1` to `0` between `-d / 8` and `0`. -/
def unwind (d t : ℝ) : ℝ := Real.smoothTransition (-(8 * t / d))

/-- It is smooth. -/
theorem contDiff_unwind : ContDiff ℝ ∞ (unwind d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const d).neg

/-- It is zero from zero on. -/
theorem unwind_of_nonneg (hd : 0 < d) (ht : 0 ≤ t) : unwind d t = 0 :=
  Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 (by positivity))

/-- It is one up to `-d / 8`. -/
theorem unwind_of_le (hd : 0 < d) (ht : t ≤ -(d / 8)) : unwind d t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [← neg_div, le_div_iff₀ hd]; linarith)

/-- It is positive before zero. -/
theorem unwind_pos (hd : 0 < d) (ht : t < 0) : 0 < unwind d t :=
  Real.smoothTransition.pos_of_pos (by rw [← neg_div]; exact div_pos (by linarith) hd)

/-- It falls. -/
theorem deriv_unwind_nonpos (hd : 0 < d) : deriv (unwind d) t ≤ 0 :=
  Antitone.deriv_nonpos fun a b h => Real.smoothTransition.monotone
    (neg_le_neg (div_le_div_of_nonneg_right (by linarith) hd.le))

/-- It is flat from zero on. -/
theorem deriv_unwind_of_nonneg (hd : 0 < d) (ht : 0 ≤ t) : deriv (unwind d) t = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [unwind_of_nonneg hd ht]
    exact Real.smoothTransition.nonneg _)

variable {N : Type} {h : N → ℝ} {E Φ : N → ℂ} {k : ℕ} {x : N}

/-- A number of norm one is minus the exponential of the angle from `-1`. -/
theorem neg_eq_exp_arg {z : ℂ} (hz : ‖z‖ = 1) : -z = exp (arg (-z) * I) := by
  have h1 := norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, hz, ofReal_one, one_mul] at h1
  exact h1.symm

/-- The distance from `1` on the circle. -/
theorem normSq_sub_one {z : ℂ} (hz : ‖z‖ = 1) : normSq (z - 1) = 2 - 2 * z.re := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  simp only [normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
  linear_combination h1

/-- The power of `-E` of exponent `k` up to the distance `d / 8` from the edge, unwound to `1`
between there and the edge. -/
def edgePower (h : N → ℝ) (E : N → ℂ) (d : ℝ) (k : ℕ) (x : N) : ℂ :=
  if h x ≤ -(d / 8) then (-E x) ^ k else
    exp ((k * unwind d (h x) * arg (-E x) : ℝ) * I)

/-- Far from the edge it is the power. -/
theorem edgePower_of_le (hx : h x ≤ -(d / 8)) : edgePower h E d k x = (-E x) ^ k := if_pos hx

/-- The power in terms of the angle from `-1`. -/
theorem edgePower_eq (hd : 0 < d) (hE : ‖E x‖ = 1) : edgePower h E d k x =
    exp ((k * unwind d (h x) * arg (-E x) : ℝ) * I) := by
  rw [edgePower]
  split_ifs with hx
  · rw [unwind_of_le hd hx]
    nth_rw 1 [neg_eq_exp_arg hE]
    rw [← exp_nat_mul]
    push_cast
    ring_nf
  · rfl

/-- The power has norm one. -/
theorem norm_edgePower (hd : 0 < d) (hE : ‖E x‖ = 1) : ‖edgePower h E d k x‖ = 1 := by
  rw [edgePower_eq hd hE, norm_exp_ofReal_mul_I]

/-- On the side the power is `1`. -/
theorem edgePower_of_nonneg (hd : 0 < d) (hE : ‖E x‖ = 1) (hx : 0 ≤ h x) :
    edgePower h E d k x = 1 := by
  rw [edgePower_eq hd hE, unwind_of_nonneg hd hx]
  simp

/-- The first factor of the new map: `Φ` up to the distance `d / 2` from the edge, and next to the
edge and on the side its image under the map of the circle that turns near `1`. -/
def sheetTurn (h : N → ℝ) (E Φ : N → ℂ) (d m δ : ℝ) (x : N) : ℂ :=
  cutMap (Real.smoothTransition (4 * h x / d + 2) * (m * -(E x).im))
    (1 - Real.smoothTransition (4 * h x / d + 2) * (1 - m / 2 * raise δ (h x))) (Φ x)

/-- Far from the edge the first factor is `Φ`. -/
theorem sheetTurn_of_le (hd : 0 < d) (hΦ : ‖Φ x‖ = 1) (hx : h x ≤ -(d / 2)) :
    sheetTurn h E Φ d m δ x = Φ x := by
  have h1 : 4 * h x / d + 2 ≤ 0 := by
    rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ hd]
    linarith
  rw [sheetTurn, Real.smoothTransition.zero_of_nonpos h1, zero_mul, zero_mul, sub_zero,
    cutMap_zero_one hΦ]

/-- The first factor next to the edge and on the side. -/
theorem sheetTurn_eq (hd : 0 < d) (hx : -(d / 4) ≤ h x) :
    sheetTurn h E Φ d m δ x = cutMap (m * -(E x).im) (m / 2 * raise δ (h x)) (Φ x) := by
  have h1 : 1 ≤ 4 * h x / d + 2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hd]
    linarith
  rw [sheetTurn, Real.smoothTransition.one_of_one_le h1, one_mul, one_mul, sub_sub_cancel]

/-- The parameter of the first factor is positive. -/
theorem sheetTurn_pos (hm : 0 < m) (hδ : 0 < δ) (t : ℝ) :
    0 < 1 - Real.smoothTransition (4 * t / d + 2) * (1 - m / 2 * raise δ t) := by
  have h1 := Real.smoothTransition.le_one (4 * t / d + 2)
  have h2 := Real.smoothTransition.nonneg (4 * t / d + 2)
  have h3 : 0 < m / 2 * raise δ t := mul_pos (by linarith) (raise_pos hδ)
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h4]
    norm_num
  · nlinarith [mul_pos h4 h3]

/-- The height of the side cut along the sheet `Φ = 1`. -/
def cutSide (h : N → ℝ) (Φ : N → ℂ) (ε : ℝ) (x : N) : ℝ := normSq (Φ x - 1) * h x - ε

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {X : N → EuclideanSpace ℝ (Fin 3)}

/-- The turn rate of a power. -/
theorem turnRate_pow (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x) (hE1 : ‖E x‖ = 1) :
    turnRate X (fun y => E y ^ k) x = k * turnRate X E x := by
  induction k with
  | zero =>
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    rw [turnRate_eq_im mdifferentiableAt_const, complexRate, mfderiv_const]
    exact congrArg Complex.im (mul_zero _)
  | succ k ih =>
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => E y ^ k) x :=
      MDifferentiableAt.comp (g := fun z : ℂ => z ^ k) x
        (differentiable_id.pow k).differentiableAt.mdifferentiableAt hE
    simp_rw [pow_succ]
    rw [turnRate_mul h1 hE (by simp [hE1]) hE1, ih]
    push_cast
    ring

/-- The power is smooth. -/
theorem contMDiff_edgePower (hd : 0 < d) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1) (hre : ∀ x, -d ≤ h x → (E x).re < 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (edgePower h E d k) := fun x => by
  rcases lt_or_ge (h x) (-(d / 8)) with hx | hx
  · have h1 : ContDiff ℝ ∞ fun z : ℂ => (-z) ^ k := contDiff_id.neg.pow k
    refine (h1.contMDiff.comp hE x).congr_of_eventuallyEq ?_
    filter_upwards [hh.continuous.continuousAt.eventually_lt_const hx] with y hy
    exact edgePower_of_le hy.le
  · have h1 : -E x ∈ slitPlane := Or.inl (by
      rw [neg_re]
      linarith [hre x (by linarith)])
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => arg (-E y)) x :=
      (Manifold.contDiffAt_arg h1).contMDiffAt.comp x (hE.neg x)
    have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun y => k * unwind d (h y)) x :=
      (contDiff_const.mul contDiff_unwind).contMDiff.comp hh x
    have h5 : ContDiff ℝ ∞ fun t : ℝ => exp (t * I) :=
      contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)
    exact (h5.contMDiff.contMDiffAt.comp x (h3.mul h2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => edgePower_eq hd (hE1 y))

/-- The turn rate of the power. -/
theorem turnRate_edgePower (hd : 0 < d) (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x)
    (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x) (hE1 : ∀ x, ‖E x‖ = 1) (hx : (E x).re < 0) :
    turnRate X (edgePower h E d k) x = k * (unwind d (h x) * turnRate X E x +
      arg (-E x) * (deriv (unwind d) (h x) * rateAlong X h x)) := by
  have h1 : -E x ∈ slitPlane := Or.inl (by rw [neg_re]; linarith)
  have hE' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => -E y) x :=
    MDifferentiableAt.comp (g := fun z : ℂ => -z) x
      (differentiableAt_id.neg : DifferentiableAt ℝ (fun z : ℂ => -z) (E x)).mdifferentiableAt hE
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arg (-E y)) x :=
    MDifferentiableAt.comp (g := arg) x
      ((Manifold.contDiffAt_arg (n := 1) h1).differentiableAt (by simp)).mdifferentiableAt hE'
  have h3 : Differentiable ℝ fun t => k * unwind d t :=
    (contDiff_unwind.differentiable (by simp)).const_mul _
  have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k * unwind d (h y)) x :=
    MDifferentiableAt.comp (g := fun t => k * unwind d t) x (h3 (h x)).mdifferentiableAt hh
  have h5 : turnRate X E x = rateAlong X (fun y => arg (-E y)) x := by
    rw [← turnRate_exp h2, ← turnRate_neg X E]
    exact turnRate_congr (Eventually.of_forall fun y => neg_eq_exp_arg (hE1 y))
  rw [turnRate_congr (Eventually.of_forall fun y => edgePower_eq hd (hE1 y)),
    turnRate_exp (u := fun y => k * unwind d (h y) * arg (-E y)) (h4.mul h2), h5,
    rateAlong_mul X h4 h2,
    rateAlong_real_comp X (f := fun t => k * unwind d t) (h3 (h x)) hh,
    deriv_const_mul _ (contDiff_unwind.differentiable (by simp) _)]
  ring

/-- Before the edge the power turns along a field that crosses the edge with the sign `-Im E`. -/
theorem turnRate_edgePower_pos (hd : 0 < d) (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x)
    (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x) (hE1 : ∀ x, ‖E x‖ = 1) (hre : (E x).re < 0)
    (hk : 0 < k) (hx : h x < 0) (ht : 0 < turnRate X E x) (hr : rateAlong X h x = (E x).im) :
    0 < turnRate X (edgePower h E d k) x := by
  rw [turnRate_edgePower hd hh hE hE1 hre, hr]
  have h1 : arg (-E x) * (E x).im ≤ 0 := by
    rcases lt_or_ge 0 (E x).im with h0 | h0
    · exact mul_nonpos_of_nonpos_of_nonneg (arg_neg_iff.2 (by simpa using h0)).le h0.le
    · exact mul_nonpos_of_nonneg_of_nonpos (arg_nonneg_iff.2 (by simpa using h0)) h0
  have h2 := mul_nonneg_of_nonpos_of_nonpos (deriv_unwind_nonpos (t := h x) hd) h1
  have h3 := mul_pos (unwind_pos hd hx) ht
  exact mul_pos (Nat.cast_pos.2 hk) (by linarith)

/-- On the side the power does not turn. -/
theorem turnRate_edgePower_of_nonneg (hd : 0 < d) (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x)
    (hE : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x) (hE1 : ∀ x, ‖E x‖ = 1) (hre : (E x).re < 0)
    (hx : 0 ≤ h x) : turnRate X (edgePower h E d k) x = 0 := by
  rw [turnRate_edgePower hd hh hE hE1 hre, unwind_of_nonneg hd hx, deriv_unwind_of_nonneg hd hx]
  ring

/-- The first factor is smooth. -/
theorem contMDiff_sheetTurn (hm : 0 < m) (hδ : 0 < δ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E)
    (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ) (hΦ1 : ∀ x, ‖Φ x‖ = 1) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (sheetTurn h E Φ d m δ) := fun x => by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (4 * t / d + 2) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const d).add contDiff_const)
  have h2 : ContDiff ℝ ∞ fun t : ℝ =>
      1 - Real.smoothTransition (4 * t / d + 2) * (1 - m / 2 * raise δ t) :=
    contDiff_const.sub (h1.mul (contDiff_const.sub (contDiff_const.mul contDiff_raise)))
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y =>
      Real.smoothTransition (4 * h y / d + 2) * (m * -(E y).im) :=
    (h1.contMDiff.comp hh).mul ((contDiff_const.mul contDiff_id.neg).contMDiff.comp
      (imCLM.contDiff.contMDiff.comp hE))
  exact (contDiffAt_cutMap (sheetTurn_pos hm hδ (h x)) (hΦ1 x)).contMDiffAt.comp x
    (h3.prodMk_space ((h2.contMDiff.comp hh).prodMk_space hΦ) x)

/-- The rate at which the first factor turns next to the edge and on the side. -/
theorem turnRate_sheetTurn (hm : 0 < m) (hδ : 0 < δ) (hd : 0 < d)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (hE1 : ∀ x, ‖E x‖ = 1)
    (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ) (hΦ1 : ∀ x, ‖Φ x‖ = 1) (hx : -(d / 4) < h x) :
    turnRate X (sheetTurn h E Φ d m δ) x =
      2 * m / normSq (cutRoot (m * -(E x).im) (m / 2 * raise δ (h x)) (Φ x)) *
        (raise δ (h x) * turnRate X Φ x - (Φ x).im * (deriv (raise δ) (h x) * rateAlong X h x) -
          normSq (Φ x - 1) * ((E x).re * turnRate X E x)) := by
  have hh' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x := hh.mdifferentiableAt (by simp)
  have hE' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x := hE.mdifferentiableAt (by simp)
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (E y).im) x :=
    MDifferentiableAt.comp x imCLM.differentiableAt.mdifferentiableAt hE'
  have h1 : Differentiable ℝ fun t : ℝ => m * -t := differentiable_id.neg.const_mul m
  have h2 : Differentiable ℝ (raise δ) := contDiff_raise.differentiable (by simp)
  have h3 := turnRate_cutMap (X := X) (x := x) (p := fun y => m * -(E y).im)
    (c := fun y => m / 2 * raise δ (h y)) (E := Φ)
    (MDifferentiableAt.comp (g := fun t : ℝ => m * -t) x (h1 _).mdifferentiableAt him)
    (MDifferentiableAt.comp (g := fun t : ℝ => m / 2 * raise δ t) x
      ((h2.const_mul (m / 2)) _).mdifferentiableAt hh')
    (hΦ.mdifferentiableAt (by simp)) (mul_pos (by linarith) (raise_pos hδ))
    (Eventually.of_forall hΦ1)
  rw [turnRate_congr ((hh.continuous.continuousAt.eventually_const_lt hx).mono fun y hy =>
    sheetTurn_eq hd hy.le), h3, rateAlong_real_comp X (f := fun t : ℝ => m * -t) (h1 _) him,
    rateAlong_real_comp X (f := fun t : ℝ => m / 2 * raise δ t) ((h2.const_mul (m / 2)) _) hh',
    (rateAlong_re_im hE').2, complexRate_eq hE' (Eventually.of_forall hE1),
    deriv_const_mul _ (h2 _)]
  have h4 : deriv (fun t : ℝ => m * -t) (E x).im = -m := by
    simp
  have h5 : (turnRate X E x * I * E x).im = turnRate X E x * (E x).re := by
    simp [mul_im, mul_re]
  rw [h4, h5]
  ring

/-- The rate of the height of the cut side. -/
theorem rateAlong_cutSide {ε : ℝ} (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x)
    (hΦ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) Φ x) (hΦ1 : ∀ x, ‖Φ x‖ = 1) :
    rateAlong X (cutSide h Φ ε) x =
      normSq (Φ x - 1) * rateAlong X h x + 2 * h x * (Φ x).im * turnRate X Φ x := by
  have hre : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Φ y).re) x :=
    MDifferentiableAt.comp x reCLM.differentiableAt.mdifferentiableAt hΦ
  have hd : DifferentiableAt ℝ (fun t : ℝ => 2 - 2 * t) (Φ x).re := by fun_prop
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => 2 - 2 * (Φ y).re) x :=
    MDifferentiableAt.comp (g := fun t : ℝ => 2 - 2 * t) x hd.mdifferentiableAt hre
  have h1 : cutSide h Φ ε = fun y => (fun t : ℝ => t - ε) ((2 - 2 * (Φ y).re) * h y) :=
    funext fun y => by rw [cutSide, normSq_sub_one (hΦ1 y)]
  have h2 : deriv (fun t : ℝ => 2 - 2 * t) (Φ x).re = -2 := by
    simp
  have h3 : deriv (fun t : ℝ => t - ε) ((2 - 2 * (Φ x).re) * h x) = 1 :=
    ((hasDerivAt_id' _).sub_const ε).deriv
  have h4 : (turnRate X Φ x * I * Φ x).re = -(turnRate X Φ x * (Φ x).im) := by
    simp [mul_im, mul_re]
  rw [h1, rateAlong_real_comp X (f := fun t : ℝ => t - ε)
    (u := fun y => (2 - 2 * (Φ y).re) * h y) (by fun_prop) (hg.mul hh), h3, one_mul,
    rateAlong_mul X hg hh, rateAlong_real_comp X (f := fun t : ℝ => 2 - 2 * t) hd hre, h2,
    (rateAlong_re_im hΦ).1, complexRate_eq hΦ (Eventually.of_forall hΦ1), h4,
    normSq_sub_one (hΦ1 x)]
  ring

/-- A vector along which a function changes with the sign of a number can be rescaled. -/
theorem exists_rescaled {G : N → ℂ} {u : N → ℝ} {a c : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 < turnRate (fun _ => v) G x) (hc : 0 < c) (h : rateAlong (fun _ => v) u x = c * a) :
    ∃ w : EuclideanSpace ℝ (Fin 3), 0 < turnRate (fun _ => w) G x ∧
      rateAlong (fun _ => w) u x = a := by
  have h1 : ∀ f : N → ℝ, rateAlong (fun _ => c⁻¹ • v) f x = c⁻¹ * rateAlong (fun _ => v) f x :=
    fun f => by simpa using rateAlong_add_smul_const f x c⁻¹ 0 v 0
  refine ⟨c⁻¹ • v, ?_, ?_⟩
  · have h2 : turnRate (fun _ => c⁻¹ • v) G x = c⁻¹ * turnRate (fun _ => v) G x := by
      simp only [turnRate, h1]
      ring
    rw [h2]
    exact mul_pos (inv_pos.2 hc) hv
  · rw [h1, h, inv_mul_cancel_left₀ hc.ne']

end FurtherProofs.PropertyP
