/-
The hybrid knot at a birth of a pair of critical points: the knot with the pair on the inner
half of a window, the knot without the pair outside the window.
-/
import Canon.Lemmas.Knot.FramedKink
import Canon.Lemmas.Kontsevich.Invariance.Segment
import Canon.Lemmas.Kontsevich.Invariance.Window

/-!
# The hybrid knot of a birth

Let `F` be a family of knots with a birth or death of a pair of critical points of the height at
the time `e`, and fix a window of parameters around the point of the birth.  For a time `u` on
the side of the pair and a time `v` on the other side, both near `e`, the hybrid knot is the knot
`F u` on the inner half of the window and the knot `F v` outside the window: the curve
`F v + χ (F u - F v)` for a cut-off `χ` of the window.  It is joined to `F u` by one step, along
the curves `F w + χ (F u - F w)` for the times `w` from `u` to `v`: all of them are Morse knots,
because the pair of critical points of `F u` is kept in the inner half of the window while the
critical points outside the window move as those of `F w`.

## Main definitions and results

* `Kontsevich.Invariance.IsWindowCutoff`: a cut-off of a window of parameters.
* `Kontsevich.Invariance.hybridCurve`: the hybrid of two knots for a cut-off.
* `Kontsevich.Invariance.deriv_hybridCurve_ne_zero`, `Kontsevich.Invariance.hybridCurve_injective`:
  a hybrid that is a graph on the window, near the outer knot, is a knot.
* `Kontsevich.Invariance.deriv_deriv_hybridCurve_ne_zero`,
  `Kontsevich.Invariance.hybridCurve_distinct`: its critical points.
* `Kontsevich.Invariance.exists_hybrid_estimates`: the estimates of the hybrids of a family.
* `Kontsevich.Invariance.exists_hybrid`: the hybrid knot of a birth and its step.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### Cut-offs of a window -/

/-- A cut-off of the window of radius `r` around the parameter `s₀`: a smooth function of period
`2π` with values in `[0, 1]` that is `1` on the inner half of the window and vanishes at the
parameters that have no translate within `3 r / 4` of `s₀`. -/
structure IsWindowCutoff (χ : ℝ → ℝ) (s₀ r : ℝ) : Prop where
  /-- The cut-off is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The cut-off has period `2π`. -/
  periodic : Function.Periodic χ (2 * Real.pi)
  /-- The cut-off is nonnegative. -/
  nonneg : ∀ t, 0 ≤ χ t
  /-- The cut-off is at most one. -/
  le_one : ∀ t, χ t ≤ 1
  /-- The cut-off is one on the inner half of the window. -/
  eq_one : ∀ t, |t - s₀| ≤ r / 2 → χ t = 1
  /-- The cut-off vanishes outside the inner part of the window. -/
  eq_zero : ∀ t, (∀ k : ℤ, 3 * r / 4 ≤ |t + k * (2 * Real.pi) - s₀|) → χ t = 0

/-- Every window shorter than a period has a cut-off. -/
theorem exists_isWindowCutoff (s₀ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ χ : ℝ → ℝ, IsWindowCutoff χ s₀ r := by
  have hpi := Real.two_le_pi
  obtain ⟨l, hl, hper, h0, h1, hone, hsupp⟩ := Knot.FramedKink.exists_periodic_bump
    (a := s₀ - 3 * r / 4) (a' := s₀ - r / 2) (b' := s₀ + r / 2) (b := s₀ + 3 * r / 4)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨l, hl, hper, h0, h1, fun t ht => hone t ?_, fun t ht => ?_⟩
  · rw [abs_le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · by_contra hne
    obtain ⟨k, hk⟩ := hsupp t hne
    have h2 : |t + k * (2 * Real.pi) - s₀| < 3 * r / 4 :=
      abs_lt.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
    exact absurd (ht k) (not_le.2 h2)

/-- A translate by a nonzero multiple of `2π` of a parameter of a window shorter than a period
is outside the window. -/
theorem lt_abs_add_sub_of_abs_sub_le {s₀ r t : ℝ} (hr1 : r < 1) (ht : |t - s₀| ≤ r) {k : ℤ}
    (hk : k ≠ 0) : r < |t + k * (2 * Real.pi) - s₀| := by
  have hpi := Real.two_le_pi
  rw [abs_le] at ht
  rcases lt_or_gt_of_ne hk with h0 | h0
  · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h2 : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith
    rw [lt_abs]
    right
    linarith [ht.2]
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h2 : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith
    rw [lt_abs]
    left
    linarith [ht.1]

/-- In the window, a cut-off vanishes at the parameters at distance at least `3 r / 4` from the
centre. -/
theorem IsWindowCutoff.eq_zero_of_le {χ : ℝ → ℝ} {s₀ r : ℝ} (hχ : IsWindowCutoff χ s₀ r)
    (hr : 0 < r) (hr1 : r < 1) {t : ℝ} (h1 : 3 * r / 4 ≤ |t - s₀|) (h2 : |t - s₀| ≤ r) :
    χ t = 0 := by
  refine hχ.eq_zero t fun k => ?_
  by_cases hk : k = 0
  · subst hk
    simpa using h1
  · have := lt_abs_add_sub_of_abs_sub_le hr1 h2 hk
    linarith

/-- The derivative of a cut-off is bounded on the window. -/
theorem IsWindowCutoff.exists_deriv_bound {χ : ℝ → ℝ} {s₀ r : ℝ} (hχ : IsWindowCutoff χ s₀ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |t - s₀| ≤ r → |deriv χ t| ≤ C := by
  have hc : Continuous (deriv χ) := hχ.contDiff.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s₀ - r) (b := s₀ + r)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  rw [abs_le] at ht
  have := hC t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-! ### The hybrid of two knots -/

/-- The point of parameter `s` of the hybrid of the knots `K` and `K'` for the cut-off `χ`: the
point of `K` where the cut-off is one, the point of `K'` where it vanishes, and a point of the
straight segment between the two in general. -/
def hybridCurve (χ : ℝ → ℝ) (K K' : Knot3) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  K' 0 s + χ s • (K 0 s - K' 0 s)

/-- The coordinates of the hybrid of two knots are convex combinations, where the cut-off has
its values in `[0, 1]`. -/
theorem hybridCurve_apply (χ : ℝ → ℝ) (K K' : Knot3) (s : ℝ) (j : Fin 3) :
    hybridCurve χ K K' s j = (1 - χ s) * K' 0 s j + χ s * K 0 s j := by
  simp only [hybridCurve, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The hybrid of a knot with itself is the knot. -/
theorem hybridCurve_self (χ : ℝ → ℝ) (K : Knot3) (s : ℝ) : hybridCurve χ K K s = K 0 s := by
  simp [hybridCurve]

/-- Where the cut-off is one the hybrid is the first knot. -/
theorem hybridCurve_of_eq_one {χ : ℝ → ℝ} (K K' : Knot3) {s : ℝ} (h : χ s = 1) :
    hybridCurve χ K K' s = K 0 s := by
  simp [hybridCurve, h]

/-- Where the cut-off vanishes the hybrid is the second knot. -/
theorem hybridCurve_of_eq_zero {χ : ℝ → ℝ} (K K' : Knot3) {s : ℝ} (h : χ s = 0) :
    hybridCurve χ K K' s = K' 0 s := by
  simp [hybridCurve, h]

/-- The hybrid of two knots for a smooth cut-off is a smooth curve. -/
theorem contDiff_hybridCurve {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (K K' : Knot3) :
    ContDiff ℝ ∞ (hybridCurve χ K K') :=
  (K'.contDiff 0).add (hχ.fun_smul ((K.contDiff 0).sub (K'.contDiff 0)))

/-- The hybrid of two knots for a periodic cut-off is a closed curve. -/
theorem periodic_hybridCurve {χ : ℝ → ℝ} (hχ : Function.Periodic χ (2 * Real.pi))
    (K K' : Knot3) : Function.Periodic (hybridCurve χ K K') (2 * Real.pi) := fun s => by
  simp only [hybridCurve, K.periodic 0 s, K'.periodic 0 s, hχ s]

/-- The derivative of a coordinate of the hybrid of two knots. -/
theorem deriv_hybridCurve_apply {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (K K' : Knot3) (s : ℝ)
    (j : Fin 3) : deriv (fun x => hybridCurve χ K K' x j) s =
      (1 - χ s) * deriv (fun x => K' 0 x j) s + χ s * deriv (fun x => K 0 x j) s +
        deriv χ s * (K 0 s j - K' 0 s j) := by
  have h : (fun x => hybridCurve χ K K' x j) =
      fun x => K' 0 x j + χ x * (K 0 x j - K' 0 x j) :=
    funext fun x => by
      simp only [hybridCurve, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hK := (differentiable_knot_apply K j s).hasDerivAt
  have hK' := (differentiable_knot_apply K' j s).hasDerivAt
  have hd := hK'.add ((hχ s).hasDerivAt.mul (hK.sub hK'))
  rw [h]
  refine hd.deriv.trans ?_
  simp only [Pi.sub_apply]
  ring

/-- The hybrid of two knots is not farther from the second knot than the first knot is. -/
theorem dist_hybridCurve_le {χ : ℝ → ℝ} (K K' : Knot3) {s : ℝ} (h0 : 0 ≤ χ s)
    (h1 : χ s ≤ 1) : dist (hybridCurve χ K K' s) (K' 0 s) ≤ ‖K 0 s - K' 0 s‖ := by
  have h4 : hybridCurve χ K K' s - K' 0 s = χ s • (K 0 s - K' 0 s) := by
    simp [hybridCurve]
  rw [dist_eq_norm, h4, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

section Window

variable {χ : ℝ → ℝ} {s₀ r : ℝ} {K K' : Knot3}

/-- Near a parameter of the open inner half of the window the hybrid is the first knot. -/
theorem hybridCurve_eventuallyEq_inner (hχ : IsWindowCutoff χ s₀ r) (K K' : Knot3) {s : ℝ}
    (hs : |s - s₀| < r / 2) : hybridCurve χ K K' =ᶠ[𝓝 s] K 0 := by
  have hopen : IsOpen {x : ℝ | |x - s₀| < r / 2} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds hs] with x hx
  exact hybridCurve_of_eq_one K K' (hχ.eq_one x (le_of_lt hx))

/-- Near a parameter without a translate in the open window the hybrid is the second knot. -/
theorem hybridCurve_eventuallyEq_outer (hχ : IsWindowCutoff χ s₀ r) (hr : 0 < r) (K K' : Knot3)
    {s : ℝ} (hs : ∀ k : ℤ, r ≤ |s + k * (2 * Real.pi) - s₀|) :
    hybridCurve χ K K' =ᶠ[𝓝 s] K' 0 := by
  filter_upwards [Metric.ball_mem_nhds s (show 0 < r / 4 by linarith)] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  refine hybridCurve_of_eq_zero K K' (hχ.eq_zero x fun k => ?_)
  have h1 := hs k
  have h2 : s + k * (2 * Real.pi) - s₀ = (x + k * (2 * Real.pi) - s₀) - (x - s) := by ring
  have h3 := abs_sub (x + k * (2 * Real.pi) - s₀) (x - s)
  rw [← h2] at h3
  linarith

/-- The height of the hybrid near a parameter of the open inner half of the window. -/
theorem hybridCurve_height_eventuallyEq_inner (hχ : IsWindowCutoff χ s₀ r) (K K' : Knot3)
    {s : ℝ} (hs : |s - s₀| < r / 2) :
    (fun x => hybridCurve χ K K' x 2) =ᶠ[𝓝 s] K.height 0 :=
  (hybridCurve_eventuallyEq_inner hχ K K' hs).mono fun x hx => by
    show hybridCurve χ K K' x 2 = K 0 x 2
    rw [hx]

/-- The height of the hybrid near a parameter without a translate in the open window. -/
theorem hybridCurve_height_eventuallyEq_outer (hχ : IsWindowCutoff χ s₀ r) (hr : 0 < r)
    (K K' : Knot3) {s : ℝ} (hs : ∀ k : ℤ, r ≤ |s + k * (2 * Real.pi) - s₀|) :
    (fun x => hybridCurve χ K K' x 2) =ᶠ[𝓝 s] K'.height 0 :=
  (hybridCurve_eventuallyEq_outer hχ hr K K' hs).mono fun x hx => by
    show hybridCurve χ K K' x 2 = K' 0 x 2
    rw [hx]

/-- The velocity of a hybrid that is a graph over a direction of the plane on the window
vanishes nowhere. -/
theorem deriv_hybridCurve_ne_zero (hχ : IsWindowCutoff χ s₀ r) (hr : 0 < r) {ν₀ ν₁ : ℝ}
    (hg : ∀ s, |s - s₀| ≤ r → 0 < deriv (fun x => hybridCurve χ K K' x 0) s * ν₀ +
      deriv (fun x => hybridCurve χ K K' x 1) s * ν₁) (s : ℝ) :
    deriv (hybridCurve χ K K') s ≠ 0 := by
  have hper : Function.Periodic (deriv (hybridCurve χ K K')) (2 * Real.pi) :=
    Knot.Perturbation.periodic_deriv (periodic_hybridCurve hχ.periodic K K')
  by_cases hin : ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ r
  · obtain ⟨k, hk⟩ := hin
    intro h0
    have hd : DifferentiableAt ℝ (hybridCurve χ K K') (s + k * (2 * Real.pi)) :=
      (contDiff_hybridCurve hχ.contDiff K K').differentiable (by simp) _
    have e0 := deriv_euclidean_apply hd 0
    have e1 := deriv_euclidean_apply hd 1
    rw [(hper.int_mul k) s, h0] at e0 e1
    simp only [PiLp.zero_apply] at e0 e1
    have h3 := hg _ hk
    rw [← e0, ← e1, zero_mul, zero_mul, add_zero] at h3
    exact lt_irrefl _ h3
  · have hout : ∀ k : ℤ, r ≤ |s + k * (2 * Real.pi) - s₀| := fun k =>
      le_of_not_ge fun hk => hin ⟨k, hk⟩
    rw [(hybridCurve_eventuallyEq_outer hχ hr K K' hout).deriv_eq]
    exact K'.deriv_ne_zero 0 s

/-- A hybrid that is a graph over a direction of the plane on the window and is nearer to the
second knot than the inner part of the window of that knot is to the rest of it has no double
point. -/
theorem hybridCurve_injective (hχ : IsWindowCutoff χ s₀ r) (hr : 0 < r) (hr1 : r < 1)
    {ν₀ ν₁ : ℝ}
    (hg : ∀ s, |s - s₀| ≤ r → 0 < deriv (fun x => hybridCurve χ K K' x 0) s * ν₀ +
      deriv (fun x => hybridCurve χ K K' x 1) s * ν₁)
    {d : ℝ}
    (hsep : ∀ s, |s - s₀| ≤ 3 * r / 4 → ∀ t, (∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀|) →
      d ≤ dist (K' 0 s) (K' 0 t))
    (hclose : ∀ s, dist (hybridCurve χ K K' s) (K' 0 s) < d) (s t : ℝ)
    (h : hybridCurve χ K K' s = hybridCurve χ K K' t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hpi := Real.two_le_pi
  -- the hybrid is the second knot at the parameters without a translate in the open window
  have hoff : ∀ x, (∀ k : ℤ, r ≤ |x + k * (2 * Real.pi) - s₀|) →
      hybridCurve χ K K' x = K' 0 x := fun x hx =>
    hybridCurve_of_eq_zero K K' (hχ.eq_zero x fun k => by linarith [hx k])
  have hmem : ∀ x : ℝ, x ∈ Icc (s₀ - r) (s₀ + r) ↔ |x - s₀| ≤ r := fun x => by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmem' : ∀ x : ℝ, x ∈ Ioo (s₀ - r) (s₀ + r) ↔ |x - s₀| < r := fun x => by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine exists_int_of_window (periodic_hybridCurve hχ.periodic K K')
    (A := s₀ - r) (B := s₀ + r) (by linarith) (by linarith) (ν₀ := ν₀) (ν₁ := ν₁) ?_ ?_ ?_ s t h
  · have hd : ∀ j : Fin 3, Differentiable ℝ fun x => hybridCurve χ K K' x j := fun j x =>
      differentiableAt_euclidean.1
        ((contDiff_hybridCurve hχ.contDiff K K').differentiable (by simp) x) j
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact (((hd 0).mul_const ν₀).add ((hd 1).mul_const ν₁)).continuous.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have e : deriv (fun s => hybridCurve χ K K' s 0 * ν₀ + hybridCurve χ K K' s 1 * ν₁) x =
          deriv (fun s => hybridCurve χ K K' s 0) x * ν₀ +
            deriv (fun s => hybridCurve χ K K' s 1) x * ν₁ :=
        ((((hd 0) x).hasDerivAt.mul_const ν₀).add (((hd 1) x).hasDerivAt.mul_const ν₁)).deriv
      rw [e]
      exact hg x ((hmem x).1 (Ioo_subset_Icc_self hx))
  · intro s t hs ht hst
    have hs' : ∀ k : ℤ, r ≤ |s + k * (2 * Real.pi) - s₀| := fun k =>
      le_of_not_gt fun hk => hs k ((hmem' _).2 hk)
    have ht' : ∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀| := fun k =>
      le_of_not_gt fun hk => ht k ((hmem' _).2 hk)
    rw [hoff s hs', hoff t ht'] at hst
    exact (K'.injective hst).2
  · intro s hs t ht hst
    have hs' : |s - s₀| ≤ r := (hmem s).1 hs
    have ht' : ∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀| := fun k =>
      le_of_not_ge fun hk => ht k ((hmem _).2 hk)
    rw [hoff t ht'] at hst
    rcases le_or_gt |s - s₀| (3 * r / 4) with hin | hin
    · have h1 := hsep s hin t ht'
      have h2 := hclose s
      rw [hst, dist_comm] at h2
      linarith
    · rw [hybridCurve_of_eq_zero K K' (hχ.eq_zero_of_le hr hr1 hin.le hs')] at hst
      obtain ⟨k, hk⟩ := (K'.injective hst).2
      refine ht k ?_
      rw [show t + k * (2 * Real.pi) = s by linarith]
      exact hs

end Window

/-! ### The critical points of a hybrid -/

section Critical

variable {χ : ℝ → ℝ} {s₀ r β : ℝ} {K K' : Knot3}

/-- The height of a hybrid is a function of period `2π`. -/
theorem periodic_hybridCurve_height (hχ : IsWindowCutoff χ s₀ r) (K K' : Knot3) :
    Function.Periodic (fun x => hybridCurve χ K K' x 2) (2 * Real.pi) := fun x => by
  beta_reduce
  rw [periodic_hybridCurve hχ.periodic K K' x]

/-- A critical point of the height of a hybrid whose height has no critical point on the collar
of the window has a translate in the open inner half of the window, or no translate in the
window. -/
theorem hybridCurve_critical_cases (hχ : IsWindowCutoff χ s₀ r)
    (hB : ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
      0 < β * deriv (fun x => hybridCurve χ K K' x 2) s) {s : ℝ}
    (h : deriv (fun x => hybridCurve χ K K' x 2) s = 0) :
    (∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| < r / 2) ∨
      ∀ k : ℤ, r < |s + k * (2 * Real.pi) - s₀| := by
  have hper1 := NondegenerateCritical.periodic_deriv (periodic_hybridCurve_height hχ K K')
  by_cases hout : ∀ k : ℤ, r < |s + k * (2 * Real.pi) - s₀|
  · exact Or.inr hout
  · left
    obtain ⟨k, hk⟩ := not_forall.1 hout
    refine ⟨k, lt_of_not_ge fun hge => ?_⟩
    have h1 := hB _ hge (not_lt.1 hk)
    rw [(hper1.int_mul k) s, h, mul_zero] at h1
    exact lt_irrefl _ h1

/-- The critical points of the height of a hybrid are nondegenerate, when the height has no
critical point on the collar of the window, the first knot is a Morse knot, and the critical
points of the second knot outside the window are nondegenerate. -/
theorem deriv_deriv_hybridCurve_ne_zero (hχ : IsWindowCutoff χ s₀ r) (hr : 0 < r)
    (hB : ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
      0 < β * deriv (fun x => hybridCurve χ K K' x 2) s)
    (hK : K.IsMorse)
    (hK' : ∀ t, (∀ k : ℤ, r < |t + k * (2 * Real.pi) - s₀|) → deriv (K'.height 0) t = 0 →
      deriv (deriv (K'.height 0)) t ≠ 0) (s : ℝ)
    (h : deriv (fun x => hybridCurve χ K K' x 2) s = 0) :
    deriv (deriv fun x => hybridCurve χ K K' x 2) s ≠ 0 := by
  have hper1 := NondegenerateCritical.periodic_deriv (periodic_hybridCurve_height hχ K K')
  have hper2 := NondegenerateCritical.periodic_deriv hper1
  rcases hybridCurve_critical_cases hχ hB h with ⟨k, hk⟩ | hout
  · have hev := hybridCurve_height_eventuallyEq_inner hχ K K' hk
    rw [← (hper2.int_mul k) s, hev.deriv.deriv_eq]
    refine hK 0 _ ?_
    rw [← hev.deriv_eq, (hper1.int_mul k) s, h]
  · have hev := hybridCurve_height_eventuallyEq_outer hχ hr K K' fun k => (hout k).le
    rw [hev.deriv.deriv_eq]
    refine hK' s hout ?_
    rw [← hev.deriv_eq, h]

/-- The two critical values of a zigzag pattern are different. -/
theorem HasZigzagPattern.height_ne {x₁ x₂ : ℝ} (hpat : HasZigzagPattern K s₀ r β x₁ x₂) :
    K.height 0 x₁ ≠ K.height 0 x₂ := by
  obtain ⟨-, h12, -, -, -, -, hbetween, -⟩ := hpat
  have hd : Differentiable ℝ (K.height 0) := (K.contDiff_height 0).differentiable (by simp)
  have hanti : StrictAntiOn (fun x => β * K.height 0 x) (Icc x₁ x₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hd.const_mul β).continuous.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [deriv_const_mul _ (hd x)]
    exact hbetween x hx.1 hx.2
  have h := hanti (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le) h12
  intro heq
  beta_reduce at h
  rw [heq] at h
  exact lt_irrefl _ h

/-- The critical points of the height of a hybrid lie on pairwise different levels, when the
height has no critical point on the collar of the window, the height of the first knot has the
pattern of a zigzag on the window, with levels near `c₀`, and the critical points of the second
knot lie on pairwise different levels, those outside the window far from `c₀`. -/
theorem hybridCurve_distinct (hχ : IsWindowCutoff χ s₀ r) (hr : 0 < r)
    (hB : ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
      0 < β * deriv (fun x => hybridCurve χ K K' x 2) s)
    {x₁ x₂ : ℝ} (hpat : HasZigzagPattern K s₀ r β x₁ x₂) {c₀ η : ℝ}
    (hin : ∀ s, |s - s₀| ≤ r → |K.height 0 s - c₀| < η)
    (hout : ∀ t, (∀ k : ℤ, r < |t + k * (2 * Real.pi) - s₀|) → deriv (K'.height 0) t = 0 →
      η ≤ |K'.height 0 t - c₀|)
    (hS : HasDistinctCriticalValues K') (s s' : ℝ)
    (h1 : deriv (fun x => hybridCurve χ K K' x 2) s = 0)
    (h2 : deriv (fun x => hybridCurve χ K K' x 2) s' = 0)
    (h3 : hybridCurve χ K K' s 2 = hybridCurve χ K K' s' 2) :
    ∃ k : ℤ, s - s' = k * (2 * Real.pi) := by
  have hper0 := periodic_hybridCurve_height hχ K K'
  have hper1 := NondegenerateCritical.periodic_deriv hper0
  have hne := hpat.height_ne
  obtain ⟨-, -, -, -, -, hbefore, hbetween, hafter⟩ := hpat
  -- what a critical point with a translate in the open inner half of the window knows
  have key_in : ∀ x, deriv (fun x => hybridCurve χ K K' x 2) x = 0 → ∀ k : ℤ,
      |x + k * (2 * Real.pi) - s₀| < r / 2 →
      (x + k * (2 * Real.pi) = x₁ ∨ x + k * (2 * Real.pi) = x₂) ∧
        hybridCurve χ K K' x 2 = K.height 0 (x + k * (2 * Real.pi)) ∧
        |hybridCurve χ K K' x 2 - c₀| < η := by
    intro x hx k hk
    have hev := hybridCurve_height_eventuallyEq_inner hχ K K' hk
    have hcrit : deriv (K.height 0) (x + k * (2 * Real.pi)) = 0 := by
      rw [← hev.deriv_eq, (hper1.int_mul k) x, hx]
    have hval : hybridCurve χ K K' x 2 = K.height 0 (x + k * (2 * Real.pi)) := by
      rw [← hev.eq_of_nhds]
      exact ((hper0.int_mul k) x).symm
    have hk' := abs_lt.1 hk
    refine ⟨?_, hval, ?_⟩
    · rcases lt_trichotomy (x + k * (2 * Real.pi)) x₁ with hlt | heq | hgt
      · have := hbefore _ (by linarith [hk'.1]) hlt
        rw [hcrit, mul_zero] at this
        exact absurd this (lt_irrefl _)
      · exact Or.inl heq
      · rcases lt_trichotomy (x + k * (2 * Real.pi)) x₂ with hlt | heq | hgt'
        · have := hbetween _ hgt hlt
          rw [hcrit, mul_zero] at this
          exact absurd this (lt_irrefl _)
        · exact Or.inr heq
        · have := hafter _ hgt' (by linarith [hk'.2])
          rw [hcrit, mul_zero] at this
          exact absurd this (lt_irrefl _)
    · rw [hval]
      exact hin _ (by linarith)
  -- what a critical point without a translate in the window knows
  have key_out : ∀ x, deriv (fun x => hybridCurve χ K K' x 2) x = 0 →
      (∀ k : ℤ, r < |x + k * (2 * Real.pi) - s₀|) →
      deriv (K'.height 0) x = 0 ∧ hybridCurve χ K K' x 2 = K'.height 0 x ∧
        η ≤ |hybridCurve χ K K' x 2 - c₀| := by
    intro x hx ho
    have hev := hybridCurve_height_eventuallyEq_outer hχ hr K K' fun k => (ho k).le
    have hcrit : deriv (K'.height 0) x = 0 := by rw [← hev.deriv_eq, hx]
    have hval : hybridCurve χ K K' x 2 = K'.height 0 x := hev.eq_of_nhds
    refine ⟨hcrit, hval, ?_⟩
    rw [hval]
    exact hout x ho hcrit
  rcases hybridCurve_critical_cases hχ hB h1 with ⟨k, hk⟩ | ho <;>
    rcases hybridCurve_critical_cases hχ hB h2 with ⟨k', hk'⟩ | ho'
  · -- both in the inner half: the two critical points of the pattern, on different levels
    obtain ⟨hx, hv, -⟩ := key_in s h1 k hk
    obtain ⟨hx', hv', -⟩ := key_in s' h2 k' hk'
    by_cases heq : s + k * (2 * Real.pi) = s' + k' * (2 * Real.pi)
    · exact ⟨k' - k, by push_cast; linarith⟩
    · exfalso
      rw [hv, hv'] at h3
      rcases hx with hx | hx <;> rcases hx' with hx' | hx'
      · exact heq (hx.trans hx'.symm)
      · rw [hx, hx'] at h3
        exact hne h3
      · rw [hx, hx'] at h3
        exact hne h3.symm
      · exact heq (hx.trans hx'.symm)
  · -- the first in the inner half, the second outside the window
    obtain ⟨-, -, hlt⟩ := key_in s h1 k hk
    obtain ⟨-, -, hge⟩ := key_out s' h2 ho'
    rw [h3] at hlt
    exact absurd hlt (not_lt.2 hge)
  · -- the first outside the window, the second in the inner half
    obtain ⟨-, -, hlt⟩ := key_in s' h2 k' hk'
    obtain ⟨-, -, hge⟩ := key_out s h1 ho
    rw [← h3] at hlt
    exact absurd hlt (not_lt.2 hge)
  · -- both outside the window
    obtain ⟨ha, hv, -⟩ := key_out s h1 ho
    obtain ⟨ha', hv', -⟩ := key_out s' h2 ho'
    rw [hv, hv'] at h3
    exact hS s s' ha ha' h3

end Critical

/-! ### The estimates for the hybrids of a family -/

/-- A smooth family of knots is Lipschitz in the time, uniformly for the times and the
parameters of bounded intervals. -/
theorem IsSmoothFamily.exists_lipschitz {F : ℝ → Knot3} (hF : IsSmoothFamily F)
    (e ρ₁ s₀ r : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ u w, |u - e| ≤ ρ₁ → |w - e| ≤ ρ₁ → ∀ s,
      |s - s₀| ≤ r → ‖F u 0 s - F w 0 s‖ ≤ L * |u - w| := by
  have hc : Continuous (fderiv ℝ fun p : ℝ × ℝ => F p.1 0 p.2) :=
    hF.continuous_fderiv (by simp)
  have hQ : IsCompact (Icc (e - ρ₁) (e + ρ₁) ×ˢ Icc (s₀ - r) (s₀ + r)) :=
    isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ (Icc (e - ρ₁) (e + ρ₁) ×ˢ Icc (s₀ - r) (s₀ + r)) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨L, hL⟩ := hQ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun u w hu hw s hs => ?_⟩
  rw [abs_le] at hu hw hs
  have hx : (w, s) ∈ Icc (e - ρ₁) (e + ρ₁) ×ˢ Icc (s₀ - r) (s₀ + r) :=
    ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hy : (u, s) ∈ Icc (e - ρ₁) (e + ρ₁) ×ˢ Icc (s₀ - r) (s₀ + r) :=
    ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hF.differentiable (by simp) x) hL hx hy
  have hn : ‖((u, s) : ℝ × ℝ) - (w, s)‖ = |u - w| := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def]
    simp
  rw [hn] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- **The estimates for the hybrids.**  A window of a birth or death in a smooth family of
knots has a cut-off `χ` and a radius `ρ₂` of times such that, for a time `u` within `ρ₂` and a
time `w` within `2 ρ₂` of the time of the birth, the hybrid of `F u` and `F w` is a graph over
the direction of the window on the window, the derivative of its height has the sign of the
third derivative of the height at the birth on the collar of the window, and it stays within
`d / 4` of `F w`. -/
theorem exists_hybrid_estimates {F : ℝ → Knot3} (hF : IsSmoothFamily F)
    {e s₀ r ρ₁ ν₀ ν₁ d c η : ℝ} (hW : IsFoldWindow F e s₀ r ρ₁ ν₀ ν₁ d c η) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (χ : ℝ → ℝ) (ρ₂ : ℝ), IsWindowCutoff χ s₀ r ∧ 0 < ρ₂ ∧ 2 * ρ₂ ≤ ρ₁ ∧ ρ₂ ≤ ρ ∧
      ∀ u w, |u - e| < ρ₂ → |w - e| ≤ 2 * ρ₂ →
        (∀ s, |s - s₀| ≤ r → 0 < deriv (fun x => hybridCurve χ (F u) (F w) x 0) s * ν₀ +
          deriv (fun x => hybridCurve χ (F u) (F w) x 1) s * ν₁) ∧
        (∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r → 0 < iteratedDeriv 3 ((F e).height 0) s₀ *
          deriv (fun x => hybridCurve χ (F u) (F w) x 2) s) ∧
        ∀ s, dist (hybridCurve χ (F u) (F w) s) (F w 0 s) < d / 4 := by
  obtain ⟨χ, hχ⟩ := exists_isWindowCutoff s₀ hW.r_pos hW.r_lt
  obtain ⟨C, hC0, hC⟩ := hχ.exists_deriv_bound
  obtain ⟨L, hL0, hL⟩ := hF.exists_lipschitz e ρ₁ s₀ r
  have hχd : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  set β : ℝ := iteratedDeriv 3 ((F e).height 0) s₀
  -- the radius of the times
  have hm : 0 < min (d / 4) c := lt_min (by linarith [hW.d_pos]) hW.c_pos
  have hM : 0 < 4 * L * (1 + C * (|β| + |ν₀| + |ν₁|)) + 1 := by positivity
  have hρ₃ : 0 < min (d / 4) c / (2 * (4 * L * (1 + C * (|β| + |ν₀| + |ν₁|)) + 1)) := by
    positivity
  obtain ⟨ρ₂, hρ₂, h₂₁, h₂ρ, h₂₃⟩ : ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ 2 * ρ₂ ≤ ρ₁ ∧ ρ₂ ≤ ρ ∧
      ρ₂ ≤ min (d / 4) c / (2 * (4 * L * (1 + C * (|β| + |ν₀| + |ν₁|)) + 1)) :=
    ⟨min (ρ₁ / 2) (min ρ _), lt_min (by linarith [hW.ρ_pos]) (lt_min hρ hρ₃),
      by linarith [min_le_left (ρ₁ / 2) (min ρ (min (d / 4) c /
        (2 * (4 * L * (1 + C * (|β| + |ν₀| + |ν₁|)) + 1))))],
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsmall : 3 * ρ₂ * L * (1 + C * (|β| + |ν₀| + |ν₁|)) < min (d / 4) c := by
    rw [le_div_iff₀ (by positivity)] at h₂₃
    have h1 : 0 ≤ ρ₂ * L * (1 + C * (|β| + |ν₀| + |ν₁|)) := by positivity
    nlinarith
  have hΔ0 : 0 ≤ 3 * ρ₂ * L := by positivity
  have hp1 : 0 ≤ 3 * ρ₂ * L * C * |β| := by positivity
  have hp2 : 0 ≤ 3 * ρ₂ * L * C * (|ν₀| + |ν₁|) := by positivity
  have hexp : 3 * ρ₂ * L * (1 + C * (|β| + |ν₀| + |ν₁|)) =
      3 * ρ₂ * L + 3 * ρ₂ * L * C * |β| + 3 * ρ₂ * L * C * (|ν₀| + |ν₁|) := by ring
  rw [hexp] at hsmall
  have hmd := min_le_left (d / 4) c
  have hmc := min_le_right (d / 4) c
  refine ⟨χ, ρ₂, hχ, hρ₂, h₂₁, h₂ρ, fun u w hu hw => ?_⟩
  have hu' : |u - e| ≤ ρ₁ := by linarith
  have hw' : |w - e| ≤ ρ₁ := by linarith
  have huw : |u - w| ≤ 3 * ρ₂ := by
    have h1 := abs_sub (u - e) (w - e)
    rw [show u - e - (w - e) = u - w by ring] at h1
    linarith
  -- the two knots are near each other on the window
  have hnear : ∀ s, |s - s₀| ≤ r → ‖F u 0 s - F w 0 s‖ ≤ 3 * ρ₂ * L := fun s hs =>
    (hL u w hu' hw' s hs).trans (by nlinarith)
  have hcoord : ∀ s, |s - s₀| ≤ r → ∀ j : Fin 3, |F u 0 s j - F w 0 s j| ≤ 3 * ρ₂ * L :=
    fun s hs j => by
      have h1 := PiLp.norm_apply_le (F u 0 s - F w 0 s) j
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans (hnear s hs)
  refine ⟨fun s hs => ?_, fun s hs1 hs2 => ?_, fun s => ?_⟩
  · -- the graph
    have gw := hW.graph w hw' s hs
    have gu := hW.graph u hu' s hs
    have h0 := hχ.nonneg s
    have h1 := hχ.le_one s
    rw [deriv_hybridCurve_apply hχd, deriv_hybridCurve_apply hχd]
    have hT : |deriv χ s * ((F u 0 s 0 - F w 0 s 0) * ν₀ + (F u 0 s 1 - F w 0 s 1) * ν₁)| ≤
        3 * ρ₂ * L * C * (|ν₀| + |ν₁|) := by
      rw [abs_mul]
      have h2 : |(F u 0 s 0 - F w 0 s 0) * ν₀ + (F u 0 s 1 - F w 0 s 1) * ν₁| ≤
          3 * ρ₂ * L * (|ν₀| + |ν₁|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (hcoord s hs 0) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hcoord s hs 1) (abs_nonneg _))
      calc |deriv χ s| * |(F u 0 s 0 - F w 0 s 0) * ν₀ + (F u 0 s 1 - F w 0 s 1) * ν₁|
          ≤ C * (3 * ρ₂ * L * (|ν₀| + |ν₁|)) :=
            mul_le_mul (hC s hs) h2 (abs_nonneg _) hC0
        _ = 3 * ρ₂ * L * C * (|ν₀| + |ν₁|) := by ring
    have h3 := neg_abs_le
      (deriv χ s * ((F u 0 s 0 - F w 0 s 0) * ν₀ + (F u 0 s 1 - F w 0 s 1) * ν₁))
    have h4 := mul_le_mul_of_nonneg_left gw (sub_nonneg.2 h1)
    have h5 := mul_le_mul_of_nonneg_left gu h0
    nlinarith
  · -- the collar
    have gw : c ≤ β * deriv (fun x => F w 0 x 2) s := hW.collar w hw' s hs1 hs2
    have gu : c ≤ β * deriv (fun x => F u 0 x 2) s := hW.collar u hu' s hs1 hs2
    have h0 := hχ.nonneg s
    have h1 := hχ.le_one s
    rw [deriv_hybridCurve_apply hχd]
    have hT : |β * (deriv χ s * (F u 0 s 2 - F w 0 s 2))| ≤ 3 * ρ₂ * L * C * |β| := by
      rw [abs_mul, abs_mul]
      calc |β| * (|deriv χ s| * |F u 0 s 2 - F w 0 s 2|)
          ≤ |β| * (C * (3 * ρ₂ * L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hC s hs2) (hcoord s hs2 2) (abs_nonneg _) hC0) (abs_nonneg _)
        _ = 3 * ρ₂ * L * C * |β| := by ring
    have h3 := neg_abs_le (β * (deriv χ s * (F u 0 s 2 - F w 0 s 2)))
    have h4 := mul_le_mul_of_nonneg_left gw (sub_nonneg.2 h1)
    have h5 := mul_le_mul_of_nonneg_left gu h0
    nlinarith
  · -- the distance to the second knot
    by_cases hz : ∀ k : ℤ, 3 * r / 4 ≤ |s + k * (2 * Real.pi) - s₀|
    · rw [hybridCurve_of_eq_zero _ _ (hχ.eq_zero s hz), dist_self]
      linarith [hW.d_pos]
    · obtain ⟨k, hk⟩ := not_forall.1 hz
      have h1 := dist_hybridCurve_le (F u) (F w) (hχ.nonneg s) (hχ.le_one s)
      have h2 := hnear (s + k * (2 * Real.pi)) (by linarith [hW.r_pos])
      rw [((F u).periodic 0).int_mul k s, ((F w).periodic 0).int_mul k s] at h2
      linarith

/-! ### The hybrid knot and its step -/

/-- A combination `(1 - τ) a + τ b` of two numbers of absolute value less than `ρ`, for `τ`
between `-1/2` and `3/2`, has absolute value at most `2 ρ`. -/
theorem abs_affineComb_le {a b ρ τ : ℝ} (ha : |a| < ρ) (hb : |b| < ρ) (h0 : -(1 / 2) ≤ τ)
    (h1 : τ ≤ 3 / 2) : |(1 - τ) * a + τ * b| ≤ 2 * ρ := by
  have h12 : |1 - τ| + |τ| ≤ 2 := by
    rcases le_total 0 τ with h | h <;> rcases le_total τ 1 with h' | h'
    · rw [abs_of_nonneg (sub_nonneg.2 h'), abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 h'), abs_of_nonneg h]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.2 h'), abs_of_nonpos h]
      linarith
    · linarith
  calc |(1 - τ) * a + τ * b| ≤ |1 - τ| * |a| + |τ| * |b| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ |1 - τ| * ρ + |τ| * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left ha.le (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hb.le (abs_nonneg _))
    _ = (|1 - τ| + |τ|) * ρ := by ring
    _ ≤ 2 * ρ := mul_le_mul_of_nonneg_right h12 ((abs_nonneg a).trans ha.le)

/-- **The hybrid knot of a birth.**  Let `F` be a smooth family of knots with a birth or death
at the time `e`, with a window, whose knots at the times near `e` other than `e` are Morse
knots, with pairwise different critical values off finitely many times.  Then for a time `u` on
the side of the pair of critical points and a time `v` on the other side, both near `e`, there
is a knot `K₁` that is `F u` on the inner half of the window and `F v` outside the inner part of
the window, whose height has no critical point on the collar of the window, and that is one
step apart from `F u`: the step along the hybrids of `F u` and `F w`, for `w` from `u` to `v`. -/
theorem exists_hybrid {F : ℝ → Knot3} (hF : IsSmoothFamily F) {e s₀ r ρ₁ ν₀ ν₁ d c η : ℝ}
    (hbd : IsBirthDeathAt F e s₀) (hW : IsFoldWindow F e s₀ r ρ₁ ν₀ ν₁ d c η) {ρ : ℝ}
    (hρ : 0 < ρ) (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) (S : Finset ℝ)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) :
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ρ₂ ≤ ρ ∧ ∀ u v, |u - e| < ρ₂ → |v - e| < ρ₂ →
      (u - e) * birthSign F e s₀ < 0 → 0 < (v - e) * birthSign F e s₀ →
      ∃ K₁ : Knot3, MorseStep (F u) K₁ ∧ K₁.IsMorse ∧
        (HasDistinctCriticalValues (F v) → HasDistinctCriticalValues K₁) ∧
        IsWindowModif (F v) K₁ s₀ r ν₀ ν₁ (d / 4) ((F e).height 0 s₀) η ∧
        (∀ s, |s - s₀| ≤ r / 2 → K₁ 0 s = F u 0 s) ∧
        ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
          0 < iteratedDeriv 3 ((F e).height 0) s₀ * deriv (K₁.height 0) s := by
  obtain ⟨χ, ρ₂, hχ, hρ₂, h₂₁, h₂ρ, hest⟩ := exists_hybrid_estimates hF hW hρ
  have hr := hW.r_pos
  have hr1 := hW.r_lt
  refine ⟨ρ₂, hρ₂, by linarith, h₂ρ, fun u v hu hv hsu hsv => ?_⟩
  have hue : u ≠ e := fun h => by
    rw [h, sub_self, zero_mul] at hsu
    exact lt_irrefl _ hsu
  have huv : u ≠ v := fun h => by
    rw [h] at hsu
    exact lt_asymm hsu hsv
  have hu1 : |u - e| ≤ ρ₁ := by linarith
  have hIcc : ∀ w, |w - e| < ρ₂ → w ∈ Icc (e - ρ) (e + ρ) := fun w hw => by
    rw [abs_lt] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨x₁, x₂, hpat⟩ := hW.pair u hu1 hsu
  -- the hybrids of `F u` and `F w` are knots for the times `w` within `2 ρ₂` of `e`
  have hknot : ∀ w, |w - e| ≤ 2 * ρ₂ → (∀ s, deriv (hybridCurve χ (F u) (F w)) s ≠ 0) ∧
      ∀ s t, hybridCurve χ (F u) (F w) s = hybridCurve χ (F u) (F w) t →
        ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro w hw
    obtain ⟨hA, -, hE⟩ := hest u w hu hw
    exact ⟨deriv_hybridCurve_ne_zero hχ hr hA, hybridCurve_injective hχ hr hr1 hA
      (hW.sep w (by linarith)) fun s => (hE s).trans (by linarith [hW.d_pos])⟩
  -- their critical points for the times `w` within `ρ₂` of `e`
  have hcrit : ∀ w, |w - e| < ρ₂ →
      (∀ s, deriv (fun x => hybridCurve χ (F u) (F w) x 2) s = 0 →
        deriv (deriv fun x => hybridCurve χ (F u) (F w) x 2) s ≠ 0) ∧
      (HasDistinctCriticalValues (F w) → ∀ s s',
        deriv (fun x => hybridCurve χ (F u) (F w) x 2) s = 0 →
        deriv (fun x => hybridCurve χ (F u) (F w) x 2) s' = 0 →
        hybridCurve χ (F u) (F w) s 2 = hybridCurve χ (F u) (F w) s' 2 →
        ∃ k : ℤ, s - s' = k * (2 * Real.pi)) := by
    intro w hw
    obtain ⟨-, hB, -⟩ := hest u w hu (by linarith)
    have hw1 : |w - e| ≤ ρ₁ := by linarith
    refine ⟨deriv_deriv_hybridCurve_ne_zero hχ hr hB (hM u (hIcc u hu) hue) fun t ht h0 => ?_,
      fun hSw => hybridCurve_distinct hχ hr hB hpat
        (fun s hs => (hW.level_in u hu1 s hs).trans (by linarith [hW.η_pos]))
        (hW.level_out w hw1) hSw⟩
    by_cases hwe : w = e
    · -- at the time of the birth the only degenerate critical point is in the window
      rw [hwe] at h0 ⊢
      intro h2
      obtain ⟨k, hk⟩ := hbd.unique t h0 (by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2)
      have h3 := ht (-k)
      rw [show t + ((-k : ℤ) : ℝ) * (2 * Real.pi) - s₀ = 0 by push_cast; linarith,
        abs_zero] at h3
      linarith
    · exact hM w (hIcc w hw) hwe 0 t h0
  -- the times of the step
  have hτ1 : ∀ τ ∈ Icc (0 : ℝ) 1, |u + τ * (v - u) - e| < ρ₂ := fun τ hτ => by
    rw [show u + τ * (v - u) - e = (1 - τ) * (u - e) + τ * (v - e) by ring]
    exact abs_convexComb_lt hτ.1 hτ.2 hu hv
  have hτ2 : ∀ τ ∈ Icc ((0 : ℝ) - 1 / 2) (1 + 1 / 2), |u + τ * (v - u) - e| ≤ 2 * ρ₂ :=
    fun τ hτ => by
      rw [show u + τ * (v - u) - e = (1 - τ) * (u - e) + τ * (v - e) by ring]
      exact abs_affineComb_le hu hv (by linarith [hτ.1]) (by linarith [hτ.2])
  -- the hybrid knot
  obtain ⟨hd₁, hi₁⟩ := hknot v (by linarith)
  obtain ⟨hA₁, hB₁, hE₁⟩ := hest u v hu (by linarith)
  refine ⟨Knot.Link.ofContDiff (fun _ => hybridCurve χ (F u) (F v))
    (fun _ => contDiff_hybridCurve hχ.contDiff _ _) (fun _ => periodic_hybridCurve hχ.periodic _ _)
    (fun _ s => hd₁ s) (fun i j s t h => ⟨Subsingleton.elim i j, hi₁ s t h⟩),
    ?_, fun i t ht => ?_, fun hSv s s' h1 h2 h3 => (hcrit v hv).2 hSv s s' h1 h2 h3,
    ⟨fun s hs => hybridCurve_of_eq_zero _ _ (hχ.eq_zero s hs), hA₁, hE₁, fun s hs => ?_⟩,
    fun s hs => hybridCurve_of_eq_one _ _ (hχ.eq_one s hs), hB₁⟩
  · -- the step along the hybrids
    refine MorseStep.of_curves
      (γ := fun τ s => hybridCurve χ (F u) (F (u + τ * (v - u))) s) (a := 0) (b := 1)
      (δ := 1 / 2) zero_le_one (by norm_num) ?_
      (fun τ => periodic_hybridCurve hχ.periodic _ _) (fun τ hτ s => (hknot _ (hτ2 τ hτ)).1 s)
      (fun τ hτ s t h => (hknot _ (hτ2 τ hτ)).2 s t h)
      (fun τ hτ s h => (hcrit _ (hτ1 τ hτ)).1 s h)
      ((insert e S).image fun w => (w - u) / (v - u))
      (fun τ hτ hτS s s' h1 h2 h3 => (hcrit _ (hτ1 τ hτ)).2 ?_ s s' h1 h2 h3)
      (fun s => ?_) (fun s => ?_)
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => F (u + p.1 * (v - u)) 0 p.2 :=
        hF.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => F u 0 p.2 := ((F u).contDiff 0).comp contDiff_snd
      exact h1.add ((hχ.contDiff.comp contDiff_snd).fun_smul (h2.sub h1))
    · have hmem : u + τ * (v - u) ∉ insert e S := fun hmem =>
        hτS (Finset.mem_image.2 ⟨_, hmem, by
          rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.2 huv.symm)]⟩)
      rw [Finset.mem_insert, not_or] at hmem
      exact hS _ (hIcc _ (hτ1 τ hτ)) hmem.1 hmem.2
    · rw [zero_mul, add_zero, hybridCurve_self]
    · rw [show u + (1 : ℝ) * (v - u) = v by ring]
      rfl
  · -- the hybrid knot is a Morse knot
    rw [Subsingleton.elim i 0] at ht ⊢
    exact (hcrit v hv).1 t ht
  · -- the heights of the window
    have h := abs_convexComb_lt (hχ.nonneg s) (hχ.le_one s)
      (hW.level_in v (by linarith) s hs) (hW.level_in u hu1 s hs)
    have e1 : hybridCurve χ (F u) (F v) s 2 - (F e).height 0 s₀ =
        (1 - χ s) * ((F v).height 0 s - (F e).height 0 s₀) +
          χ s * ((F u).height 0 s - (F e).height 0 s₀) := by
      rw [hybridCurve_apply]
      simp only [Knot.Link.height]
      ring
    show |hybridCurve χ (F u) (F v) s 2 - (F e).height 0 s₀| < η
    rw [e1]
    linarith [hW.η_pos]

end Invariance

end Kontsevich

end
