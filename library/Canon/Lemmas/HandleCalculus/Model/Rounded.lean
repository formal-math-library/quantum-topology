/-
Rounded hollow balls are diffeomorphic to the model.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.HandleCalculus.Model.PlanarDiscs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rounded hollow balls

For a configuration of discs with centres `c` and radius `ε`, and a small width `ℓ`, the rounded
height is `‖z‖² - (1 - ‖w‖²) ∏ θ (‖w - cᵢ‖² - ε²)` in the coordinates `(z, w)` of `ℂ²`, the ramp
`θ` being linear up to `ℓ / 2` and one from `ℓ` on.  Its sublevel at zero lies in the hollow ball
and is the image of `Trisection.model k` by a diffeomorphism of the space.

## Main definitions

* `HandleCalculus.Rounded.ramp`, `HandleCalculus.Rounded.height`: the ramp and the height.

## Main results

* `HandleCalculus.Rounded.bounds`: where the height is not positive the point is in the hollow
  ball.
* `HandleCalculus.Rounded.exists_diffeomorph`: the sublevel is diffeomorphic to the model.
-/

open Set Metric Function PlaneDiffeo
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus.Rounded

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Linear with slope `1 / ℓ` up to `ℓ / 2`, one from `ℓ` on. -/
def ramp (ℓ s : ℝ) : ℝ :=
  s / ℓ + (1 - s / ℓ) * Real.smoothTransition (2 * (s / ℓ) - 1)

/-- The ramp is smooth. -/
theorem contDiff_ramp (ℓ : ℝ) : ContDiff ℝ ∞ (ramp ℓ) := by
  unfold ramp
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (2 * (s / ℓ) - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  fun_prop

/-- Up to half the width the ramp is linear. -/
theorem ramp_eq {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : s ≤ ℓ / 2) : ramp ℓ s = s / ℓ := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos]
  · ring
  · have : s / ℓ ≤ 1 / 2 := by rw [div_le_iff₀ hℓ]; linarith
    linarith

/-- From the width on the ramp is one. -/
theorem ramp_one {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : ℓ ≤ s) : ramp ℓ s = 1 := by
  rw [ramp, Real.smoothTransition.one_of_one_le]
  · ring
  · have : 1 ≤ s / ℓ := (one_le_div hℓ).2 hs
    linarith

/-- The ramp is at most one, and positive exactly at positive arguments. -/
theorem ramp_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) :
    ramp ℓ s ≤ 1 ∧ (0 < s → 0 < ramp ℓ s) ∧ (s ≤ 0 → ramp ℓ s ≤ 0) ∧ (ramp ℓ s = 0 → s = 0) := by
  have hpos : 0 < s → 0 < ramp ℓ s := fun hs => by
    rcases le_or_gt ℓ s with h | h
    · rw [ramp_one hℓ h]; exact one_pos
    · have h1 : 0 ≤ 1 - s / ℓ := by rw [sub_nonneg, div_le_one hℓ]; exact h.le
      have := mul_nonneg h1 (Real.smoothTransition.nonneg (2 * (s / ℓ) - 1))
      have := div_pos hs hℓ
      unfold ramp
      linarith
  have hneg : s ≤ 0 → ramp ℓ s = s / ℓ := fun hs => ramp_eq hℓ (by linarith)
  refine ⟨?_, hpos, fun hs => ?_, fun h => ?_⟩
  · rcases le_or_gt ℓ s with h | h
    · rw [ramp_one hℓ h]
    · have h1 : 0 ≤ 1 - s / ℓ := by rw [sub_nonneg, div_le_one hℓ]; exact h.le
      have := mul_le_mul_of_nonneg_left
        (Real.smoothTransition.le_one (2 * (s / ℓ) - 1)) h1
      unfold ramp
      linarith
  · rw [hneg hs]
    exact div_nonpos_of_nonpos_of_nonneg hs hℓ.le
  · rcases lt_or_ge 0 s with hs | hs
    · exact absurd h (hpos hs).ne'
    · rwa [hneg hs, div_eq_zero_iff, or_iff_left hℓ.ne'] at h

/-- The ramp does not decrease, and has slope `1 / ℓ` at zero. -/
theorem deriv_ramp {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) :
    (0 ≤ s → 0 ≤ deriv (ramp ℓ) s) ∧ (ℓ < s → deriv (ramp ℓ) s = 0) ∧
      (s < ℓ / 2 → deriv (ramp ℓ) s = 1 / ℓ) := by
  refine ⟨fun _ => ?_, fun hs => ?_, fun hs => ?_⟩
  · have h : Monotone (ramp ℓ) := fun x y hxy => by
      rcases le_or_gt ℓ y with hy | hy
      · rw [ramp_one hℓ hy]; exact (ramp_bounds hℓ x).1
      · have e : ∀ z, ramp ℓ z = Real.smoothTransition (2 * (z / ℓ) - 1) +
            (z / ℓ) * (1 - Real.smoothTransition (2 * (z / ℓ) - 1)) := fun z => by
          unfold ramp; ring
        have hy1 : y / ℓ ≤ 1 := (div_le_one hℓ).2 hy.le
        have hd : x / ℓ ≤ y / ℓ := by gcongr
        have hm := Real.smoothTransition.monotone (show 2 * (x / ℓ) - 1 ≤ 2 * (y / ℓ) - 1 by
          linarith)
        have h1 := Real.smoothTransition.le_one (2 * (y / ℓ) - 1)
        rw [e, e]
        nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2
          (Real.smoothTransition.le_one (2 * (x / ℓ) - 1))),
          mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hy1)]
    exact h.deriv_nonneg
  · have he : ramp ℓ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_gt_nhds hs] with z hz using ramp_one hℓ hz.le
    rw [he.deriv_eq, deriv_const]
  · have he : ramp ℓ =ᶠ[𝓝 s] fun z => z / ℓ := by
      filter_upwards [eventually_lt_nhds hs] with z hz using ramp_eq hℓ hz.le
    rw [he.deriv_eq, deriv_div_const, deriv_id'']

variable {k : ℕ}

/-- The right-hand side of the rounded height, a function on the plane of `w`. -/
def profile (c : Fin k → ℂ) (ε ℓ : ℝ) (w : ℂ) : ℝ :=
  (1 - ‖w‖ ^ 2) * ∏ i, ramp ℓ (‖w - c i‖ ^ 2 - ε ^ 2)

/-- The rounded height. -/
def height (c : Fin k → ℂ) (ε ℓ : ℝ) (p : E4) : ℝ :=
  p 0 ^ 2 + p 1 ^ 2 - profile c ε ℓ (Kirby.secondCoord p)

/-- The second coordinate is smooth. -/
theorem contDiff_secondCoord : ContDiff ℝ ∞ Kirby.secondCoord := by
  have e : Kirby.secondCoord = fun p : E4 =>
      ((p 2 : ℝ) : ℂ) + ((p 3 : ℝ) : ℂ) * Complex.I := funext fun p => by
    apply Complex.ext <;> simp [Kirby.secondCoord]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).mul
      contDiff_const)

/-- The profile is smooth. -/
theorem contDiff_profile (c : Fin k → ℂ) (ε ℓ : ℝ) : ContDiff ℝ ∞ (profile c ε ℓ) :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).mul (contDiff_prod fun _ _ => (contDiff_ramp ℓ).comp
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const))

/-- The rounded height is smooth. -/
theorem contDiff_height (c : Fin k → ℂ) (ε ℓ : ℝ) : ContDiff ℝ ∞ (height c ε ℓ) :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).pow 2).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).pow 2)).sub
      ((contDiff_profile c ε ℓ).comp contDiff_secondCoord)

/-- The smallness of the width against a configuration. -/
def IsWidth (c : Fin k → ℂ) (ε ℓ : ℝ) : Prop :=
  0 < ℓ ∧ (∀ i j, i ≠ j → ∀ w, ‖w - c i‖ ^ 2 - ε ^ 2 < ℓ → ℓ < ‖w - c j‖ ^ 2 - ε ^ 2) ∧
    ∀ i w, ‖w - c i‖ ^ 2 - ε ^ 2 < ℓ → ‖w‖ < 1

variable {c : Fin k → ℂ} {ε ℓ : ℝ}

/-- Every small positive width will do. -/
theorem eventually_isWidth (hε : 0 < ε) (hlt : ∀ i, ‖c i‖ + ε < 1)
    (hsep : ∀ i j, i ≠ j → 2 * ε < ‖c i - c j‖) : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), IsWidth c ε ℓ := by
  have hc : Continuous fun ℓ : ℝ => Real.sqrt (ε ^ 2 + ℓ) := by fun_prop
  have h0 : Real.sqrt (ε ^ 2 + 0) = ε := by rw [add_zero, Real.sqrt_sq hε.le]
  have e1 : ∀ᶠ ℓ in 𝓝 (0 : ℝ), (∀ i, ‖c i‖ + Real.sqrt (ε ^ 2 + ℓ) < 1) ∧
      ∀ i j, i ≠ j → 2 * Real.sqrt (ε ^ 2 + ℓ) < ‖c i - c j‖ := by
    refine (Filter.eventually_all.2 fun i => ?_).and
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_)
    · exact ((continuous_const.add hc).tendsto 0).eventually
        (eventually_lt_nhds (show ‖c i‖ + Real.sqrt (ε ^ 2 + 0) < 1 by rw [h0]; exact hlt i))
    · rcases eq_or_ne i j with rfl | hij
      · exact Filter.Eventually.of_forall fun ℓ h => absurd rfl h
      · filter_upwards [((continuous_const.mul hc).tendsto 0).eventually
          (eventually_lt_nhds (show 2 * Real.sqrt (ε ^ 2 + 0) < ‖c i - c j‖ by
            rw [h0]; exact hsep i j hij))] with ℓ hℓ _
        exact hℓ
  filter_upwards [e1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ℓ ⟨h1, h2⟩
    (hℓ : 0 < ℓ)
  have key : ∀ i w, ‖w - c i‖ ^ 2 - ε ^ 2 < ℓ → ‖w - c i‖ < Real.sqrt (ε ^ 2 + ℓ) := fun i w hw =>
    Real.lt_sqrt_of_sq_lt (by linarith)
  refine ⟨hℓ, fun i j hij w hw => ?_, fun i w hw => ?_⟩
  · have hs := Real.sqrt_nonneg (ε ^ 2 + ℓ)
    have h3 : Real.sqrt (ε ^ 2 + ℓ) < ‖w - c j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (c i) w (c j)
      rw [norm_sub_rev (c i) w] at this
      linarith [key i w hw, h2 i j hij]
    have := pow_lt_pow_left₀ h3 hs two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  · have := norm_le_norm_add_norm_sub' w (c i)
    linarith [key i w hw, h1 i]

/-- Where the rounded height is not positive, the point is in the hollow ball, the ramps lie
between zero and one, and their product is the squeeze of the sphere through the point. -/
theorem bounds (hℓ : IsWidth c ε ℓ) {p : E4} (hp : height c ε ℓ p ≤ 0) :
    ‖Kirby.secondCoord p‖ ≤ 1 ∧ (∀ i, ε ≤ ‖Kirby.secondCoord p - c i‖) ∧
      (∀ i, 0 ≤ ramp ℓ (‖Kirby.secondCoord p - c i‖ ^ 2 - ε ^ 2)) ∧
      ∏ i, ramp ℓ (‖Kirby.secondCoord p - c i‖ ^ 2 - ε ^ 2) ≤ 1 := by
  set w := Kirby.secondCoord p
  set s : Fin k → ℝ := fun i => ‖w - c i‖ ^ 2 - ε ^ 2
  have hprof : 0 ≤ profile c ε ℓ w := by
    have : height c ε ℓ p = p 0 ^ 2 + p 1 ^ 2 - profile c ε ℓ w := rfl
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hs : ∀ i, 0 ≤ s i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    have hw1 : ‖w‖ < 1 := hℓ.2.2 i w (hi.trans hℓ.1)
    have hrest : ∏ j ∈ Finset.univ.erase i, ramp ℓ (s j) = 1 := Finset.prod_eq_one fun j hj =>
      ramp_one hℓ.1 (hℓ.2.1 i j (Finset.ne_of_mem_erase hj).symm w (hi.trans hℓ.1)).le
    rw [profile, ← Finset.mul_prod_erase _ (fun j => ramp ℓ (s j)) (Finset.mem_univ i), hrest,
      mul_one, ramp_eq hℓ.1 (by linarith [hℓ.1])] at hprof
    have hneg : s i / ℓ < 0 := div_neg_of_neg_of_pos hi hℓ.1
    exact hprof.not_gt (mul_neg_of_pos_of_neg (sub_pos.2 (pow_lt_one₀ (norm_nonneg w) hw1 two_ne_zero)) hneg)
  have hθ : ∀ i, 0 ≤ ramp ℓ (s i) := fun i => by
    rcases (hs i).eq_or_lt with h | h
    · rw [← h, ramp_eq hℓ.1 (by linarith [hℓ.1]), zero_div]
    · exact ((ramp_bounds hℓ.1 _).2.1 h).le
  refine ⟨?_, fun i => le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (sub_nonneg.1 (hs i)),
    hθ, Finset.prod_le_one (fun i _ => hθ i) fun i _ => (ramp_bounds hℓ.1 _).1⟩
  by_contra hw
  push Not at hw
  have hpos : 0 < ∏ i, ramp ℓ (s i) := by
    refine Finset.prod_pos fun i _ => (ramp_bounds hℓ.1 _).2.1 ?_
    by_contra h
    exact hw.not_gt (hℓ.2.2 i w (lt_of_le_of_lt (not_lt.1 h) hℓ.1))
  exact hprof.not_gt (mul_neg_of_neg_of_pos (sub_neg.2 (one_lt_pow₀ hw two_ne_zero)) hpos)

/-- The sublevel of the rounded height is the image of the model by a diffeomorphism of the
space, which carries the hyperplane `q₃ = 0` onto the hyperplane `p₁ = 0`. -/
theorem exists_diffeomorph (hε : 0 < ε) (hc : Injective c) (hlt : ∀ i, ‖c i‖ + ε < 1)
    (hsep : ∀ i j, i ≠ j → 2 * ε < ‖c i - c j‖) (hℓ : IsWidth c ε ℓ) :
    ∃ Ψ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4, Ψ '' Trisection.model k = {p | height c ε ℓ p ≤ 0} ∧
      ∀ q, Ψ q 1 = 0 ↔ q 3 = 0 := by
  classical
  set a : Fin k → ℂ := fun i => ((-1 + (2 * (i : ℝ) + 1) / k : ℝ) : ℂ)
  set r : ℝ := 1 / (3 * max (k : ℝ) 1) with hr_def
  have hr : 0 < r := by positivity
  have hrk : ∀ _i : Fin k, r = 1 / (3 * (k : ℝ)) := fun i => by
    rw [hr_def, max_eq_left (Nat.one_le_cast.2 (Fin.pos i))]
  have hain : ∀ i, ‖a i‖ + r < 1 := fun i => by
    have h1 := Surface.StandardModel.neg_one_lt_centre_sub_radius i
    have h2 := Surface.StandardModel.centre_add_radius_lt_one i
    rw [Complex.norm_real, Real.norm_eq_abs, hrk i]
    rcases abs_cases (-1 + (2 * (i : ℝ) + 1) / k : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] <;> linarith
  have hasep : ∀ i j, i ≠ j → 2 * r < ‖a i - a j‖ := fun i j hij => by
    have h := Surface.StandardModel.three_radius_lt_abs_centre_sub hij
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hrk i]
    linarith [Surface.StandardModel.radius_pos i]
  have ha : Injective a := fun i j h => by_contra fun hij => by
    have := hasep i j hij
    rw [h, sub_self, norm_zero] at this
    linarith
  obtain ⟨G, δ₀, hG, hδ₀, hG1, hG0⟩ :=
    PlanarDiscs.exists_diffeo_discs hr hε ha hc hain hlt hasep hsep
  -- shrink the margin into the linear part of the ramps
  obtain ⟨δ, hδ, hδ₀', hδℓ⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ r + δ → (ε / r) ^ 2 * (t ^ 2 - r ^ 2) < ℓ / 2 := by
    have hcont : Continuous fun δ : ℝ => (ε / r) ^ 2 * ((r + δ) ^ 2 - r ^ 2) := by fun_prop
    obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((((hcont.tendsto 0).eventually (eventually_lt_nhds
      (show (ε / r) ^ 2 * ((r + 0) ^ 2 - r ^ 2) < ℓ / 2 by simpa using half_pos hℓ.1))).and
        (eventually_lt_nhds hδ₀)).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨δ, h3, h2.le, fun t ht hle => lt_of_le_of_lt ?_ h1⟩
    gcongr
  have hnear : ∀ i v, dist v (a i) ≤ r + δ →
      ‖G v - c i‖ ^ 2 - ε ^ 2 = (ε / r) ^ 2 * (‖v - a i‖ ^ 2 - r ^ 2) ∧
        ‖G v - c i‖ ^ 2 - ε ^ 2 < ℓ / 2 := fun i v hv => by
    have e : ‖G v - c i‖ ^ 2 - ε ^ 2 = (ε / r) ^ 2 * (‖v - a i‖ ^ 2 - r ^ 2) := by
      rw [hG1 i v (by linarith), add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      field_simp
    refine ⟨e, e ▸ hδℓ _ (norm_nonneg _) ?_⟩
    rwa [← dist_eq_norm]
  have hout : ∀ v, ‖v‖ < 1 → ‖G v‖ < 1 := fun v hv => by
    by_contra h
    have h1 : G (G v) = G v := hG0 _ (by linarith [not_lt.1 h])
    rw [G.injective h1] at h
    exact h hv
  have hdisc : ∀ i v, r < dist v (a i) → ε < ‖G v - c i‖ := fun i v hv => by
    by_contra h
    push Not at h
    set v' := a i + (r / ε) • (G v - c i)
    have hd : dist v' (a i) ≤ r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc r / ε * ‖G v - c i‖ ≤ r / ε * ε := mul_le_mul_of_nonneg_left h (by positivity)
        _ = r := div_mul_cancel₀ _ hε.ne'
    have he : G v' = G v := by
      rw [hG1 i v' (by linarith), add_sub_cancel_left, smul_smul,
        show ε / r * (r / ε) = 1 by field_simp, one_smul, add_sub_cancel]
    rw [G.injective he] at hd
    exact hd.not_gt hv
  -- the quotient of the two profiles
  set A : ℂ → ℝ := fun v =>
    if ‖v‖ ≤ 1 - δ / 2 then (1 - ‖G v‖ ^ 2) / (1 - ‖v‖ ^ 2) else 1 with hA
  set B : Fin k → ℂ → ℝ := fun i v => if dist v (a i) ≤ r + δ / 2 then ε ^ 2 / (r ^ 2 * ℓ)
    else ramp ℓ (‖G v - c i‖ ^ 2 - ε ^ 2) / (‖v - a i‖ ^ 2 - r ^ 2) with hB
  have hsqp : ∀ i v, r + δ / 2 < dist v (a i) → 0 < ‖v - a i‖ ^ 2 - r ^ 2 := fun i v h => by
    rw [← dist_eq_norm]
    nlinarith
  have hAeq : ∀ v, 1 - ‖G v‖ ^ 2 = A v * (1 - ‖v‖ ^ 2) ∧ 0 < A v := fun v => by
    simp only [hA]
    split_ifs with h
    · have h1 : ‖v‖ < 1 := by linarith
      have hden : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
      refine ⟨(div_mul_cancel₀ _ hden.ne').symm, div_pos ?_ hden⟩
      nlinarith [hout v h1, norm_nonneg (G v)]
    · rw [hG0 v (by linarith [not_le.1 h]), one_mul]
      exact ⟨rfl, one_pos⟩
  have hBeq : ∀ i v, ramp ℓ (‖G v - c i‖ ^ 2 - ε ^ 2) = B i v * (‖v - a i‖ ^ 2 - r ^ 2) ∧
      0 < B i v := fun i v => by
    simp only [hB]
    split_ifs with h
    · obtain ⟨e, hlt'⟩ := hnear i v (by linarith)
      refine ⟨?_, by have := hℓ.1; positivity⟩
      rw [ramp_eq hℓ.1 hlt'.le, e]
      field_simp
    · have hden := hsqp i v (not_le.1 h)
      refine ⟨(div_mul_cancel₀ _ hden.ne').symm, div_pos ((ramp_bounds hℓ.1 _).2.1 ?_) hden⟩
      have := hdisc i v (by linarith [not_le.1 h])
      nlinarith
  have hAsm : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun v => by
    rcases lt_or_ge ‖v‖ (1 - δ / 2) with h | h
    · have hden : (1 - ‖v‖ ^ 2) ≠ 0 := by nlinarith [norm_nonneg v]
      refine ((((contDiff_const (c := (1 : ℝ))).sub (hG.contDiff.norm_sq ℝ)).contDiffAt).div
        ((contDiff_const (c := (1 : ℝ))).sub (contDiff_norm_sq ℝ)).contDiffAt
          hden).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.tendsto v).eventually (eventually_lt_nhds h)] with z hz
      simp only [hA, if_pos hz.le]
      rfl
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.tendsto v).eventually
        (eventually_gt_nhds (show 1 - δ < ‖v‖ by linarith))] with z hz
      simp only [hA]
      split_ifs with hz'
      · rw [hG0 z (by linarith), div_self]
        nlinarith [norm_nonneg z]
      · rfl
  have hBsm : ∀ i, ContDiff ℝ ∞ (B i) := fun i => contDiff_iff_contDiffAt.2 fun v => by
    rcases lt_or_ge (r + δ / 2) (dist v (a i)) with h | h
    · have h1 : ContDiff ℝ ∞ fun v => ramp ℓ (‖G v - c i‖ ^ 2 - ε ^ 2) :=
        (contDiff_ramp ℓ).comp (((hG.contDiff.sub contDiff_const).norm_sq ℝ).sub contDiff_const)
      have h2 : ContDiff ℝ ∞ fun v : ℂ => ‖v - a i‖ ^ 2 - r ^ 2 :=
        ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
      refine (h1.contDiffAt.div h2.contDiffAt (hsqp i v h).ne').congr_of_eventuallyEq ?_
      filter_upwards [((continuous_id.dist continuous_const).tendsto v).eventually
        (eventually_gt_nhds (show r + δ / 2 < dist (id v) (a i) from h))] with z hz
      simp only [hB, if_neg (not_le.2 (show r + δ / 2 < dist z (a i) from hz))]
      rfl
    · refine (contDiffAt_const (c := ε ^ 2 / (r ^ 2 * ℓ))).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_id.dist continuous_const).tendsto v).eventually
        (eventually_lt_nhds (show dist (id v) (a i) < r + δ by show dist v (a i) < _; linarith))]
        with z (hz : dist z (a i) < r + δ)
      simp only [hB]
      split_ifs with hz'
      · rfl
      · obtain ⟨e, hlt'⟩ := hnear i z hz.le
        have := (hsqp i z (not_le.1 hz')).ne'
        rw [ramp_eq hℓ.1 hlt'.le, e]
        field_simp
  set u : ℂ → ℝ := fun v => A v * ∏ i, B i v
  have hu : ∀ v, 0 < u v := fun v => mul_pos (hAeq v).2 (Finset.prod_pos fun i _ => (hBeq i v).2)
  have husm : ContDiff ℝ ∞ u := hAsm.mul (contDiff_prod fun i _ => hBsm i)
  have hkey : ∀ v : ℂ, profile c ε ℓ (G v) =
      u v * Surface.StandardModel.profile k v.re v.im := fun v => by
    rw [Surface.StandardModel.profile_eq, profile, (hAeq v).1,
      Finset.prod_congr rfl fun i _ => (hBeq i v).1, Finset.prod_mul_distrib]
    have e1 : 1 - ‖v‖ ^ 2 = 1 - v.re ^ 2 - v.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have e2 : ∀ i, ‖v - a i‖ ^ 2 - r ^ 2 = Surface.StandardModel.hole k i v.re v.im := fun i => by
      rw [Complex.sq_norm, Complex.normSq_apply, Surface.StandardModel.hole, hrk i]
      simp [a]
      ring
    simp only [e1, e2, u]
    ring
  -- the diffeomorphism
  let planar : E4 → ℂ := fun q => (q 0 : ℂ) + (q 1 : ℂ) * Complex.I
  have hplanar : ContDiff ℝ ∞ planar :=
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).add
      ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).mul
        contDiff_const)
  let Ψ : E4 → E4 := fun q => !₂[Real.sqrt (u (planar q)) * q 2,
    Real.sqrt (u (planar q)) * q 3, (G (planar q)).re, (G (planar q)).im]
  let Ψ' : E4 → E4 := fun p => !₂[(G.symm (Kirby.secondCoord p)).re,
    (G.symm (Kirby.secondCoord p)).im, p 0 / Real.sqrt (u (G.symm (Kirby.secondCoord p))),
    p 1 / Real.sqrt (u (G.symm (Kirby.secondCoord p)))]
  have hsq : ContDiff ℝ ∞ fun v => Real.sqrt (u v) := husm.sqrt fun v => (hu v).ne'
  have hΨ : ContDiff ℝ ∞ Ψ := by
    have h0 := hsq.comp hplanar
    have h1 := hG.contDiff.comp hplanar
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact h0.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact h0.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    · exact Complex.reCLM.contDiff.comp h1
    · exact Complex.imCLM.contDiff.comp h1
  have hΨ' : ContDiff ℝ ∞ Ψ' := by
    have h1 := hG.contDiff_symm.comp contDiff_secondCoord
    have h0 := hsq.comp h1
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.comp h1
    · exact Complex.imCLM.contDiff.comp h1
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.div h0
        fun p => (Real.sqrt_pos.2 (hu _)).ne'
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.div h0
        fun p => (Real.sqrt_pos.2 (hu _)).ne'
  have hsec : ∀ q, Kirby.secondCoord (Ψ q) = G (planar q) := fun q => by
    apply Complex.ext <;> simp [Kirby.secondCoord, Ψ]
  have hpl : ∀ p, planar (Ψ' p) = G.symm (Kirby.secondCoord p) := fun p => by
    apply Complex.ext <;> simp [planar, Ψ']
  have hl : ∀ q, Ψ' (Ψ q) = q := fun q => by
    have hs : Real.sqrt (u (planar q)) ≠ 0 := (Real.sqrt_pos.2 (hu _)).ne'
    simp only [Ψ', hsec, G.symm_apply_apply]
    ext i
    fin_cases i <;> simp [planar, Ψ, mul_div_cancel_left₀ _ hs]
  have hr' : ∀ p, Ψ (Ψ' p) = p := fun p => by
    have hs : Real.sqrt (u (G.symm (Kirby.secondCoord p))) ≠ 0 := (Real.sqrt_pos.2 (hu _)).ne'
    simp only [Ψ, hpl, G.apply_symm_apply]
    ext i
    fin_cases i <;> simp only [Ψ', Kirby.secondCoord] <;>
      first | exact mul_div_cancel₀ _ hs | rfl
  refine ⟨⟨⟨Ψ, Ψ', hl, hr'⟩, hΨ.contMDiff, hΨ'.contMDiff⟩, ?_, fun q => ?_⟩
  swap
  · show Real.sqrt (u (planar q)) * q 3 = 0 ↔ q 3 = 0
    simp [(Real.sqrt_pos.2 (hu (planar q))).ne']
  have hheight : ∀ q, height c ε ℓ (Ψ q) = u (planar q) * Model.height k q := fun q => by
    rw [height, hsec, hkey, Model.height]
    simp [Ψ, planar, mul_pow, Real.sq_sqrt (hu _).le]
    ring
  have hiff : ∀ q, q ∈ Trisection.model k ↔ height c ε ℓ (Ψ q) ≤ 0 := fun q => by
    rw [Model.mem_model_iff, hheight]
    exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos (hu _).le h,
      fun h => nonpos_of_mul_nonpos_right h (hu _)⟩
  show Ψ '' Trisection.model k = _
  refine Subset.antisymm (image_subset_iff.2 fun q hq => (hiff q).1 hq) fun p hp => ?_
  exact ⟨Ψ' p, (hiff _).2 (by rwa [hr']), hr' p⟩

end HandleCalculus.Rounded
