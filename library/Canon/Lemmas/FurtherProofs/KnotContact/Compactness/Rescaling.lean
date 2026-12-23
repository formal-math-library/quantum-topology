/-
Limits of curves with large gradients in coordinates of small scale.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Limits
import Mathlib.Analysis.Hofer

/-!
# Rescaling

If the gradients of bounded curves are not bounded, then near points where they are nearly maximal,
and in coordinates of the scale of the gradient, a subsequence converges to a curve on the plane or
the half plane that is not constant.  The energy of this curve is at most that of the given ones.

## Main results

* `KnotContact.Compactness.exists_gradientSize_le_two_mul`: points where the gradient is nearly
  maximal.
* `KnotContact.Compactness.IsFamily.exists_rescaled`: the limit of the curves in new coordinates.
* `KnotContact.Compactness.IsFamily.exists_rescaled_energy`: its energy.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {S : Set ℂ}

/-- The gradient of a map is continuous. -/
theorem continuousOn_gradientSize {D : Set ℂ} {u : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (D ∩ S))
    (hD : IsOpen D) (hS : UniqueDiffOn ℝ S) (h0 : MapsTo u (D ∩ S) punctured) :
    ContinuousOn (gradientSize S u) (D ∩ S) := fun z hz => by
  have h := (tendstoSmoothlyOn_const S D u).tendsto_gradientSize hu hD hS hz (h0 hz)
  exact (tendsto_map'_iff.2 h).mono_left (map_snd_prod atTop (𝓝[D ∩ S] z)).ge

theorem gradientSize_nonneg (S : Set ℂ) (u : ℂ → Phase) (z : ℂ) : 0 ≤ gradientSize S u z := by
  unfold gradientSize
  positivity

/-- **A point where the gradient is nearly maximal**, on a ball that is large compared with it. -/
theorem exists_gradientSize_le_two_mul {u : ℂ → Phase} {z : ℂ} {r : ℝ} (hS : IsClosed S)
    (hS' : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ ∞ u (ball z r ∩ S))
    (h0 : MapsTo u (ball z r ∩ S) punctured) (hz : z ∈ S) (hr : 0 < r) :
    ∃ x ∈ S, ∃ ε > 0, ball x ε ⊆ ball z r ∧
      r * gradientSize S u z ≤ 4 * (ε * gradientSize S u x) ∧
        ∀ y ∈ ball x ε ∩ S, gradientSize S u y ≤ 2 * gradientSize S u x := by
  set X := closedBall z (3 / 4 * r) ∩ S with hX
  have hXc : IsClosed X := isClosed_closedBall.inter hS
  have : CompleteSpace X := hXc.completeSpace_coe
  have hXr : X ⊆ ball z r ∩ S := inter_subset_inter_left S (closedBall_subset_ball (by linarith))
  obtain ⟨ε, hε, x, hε', hx, hxz, hy⟩ := hofer (X := X)
    ⟨z, mem_closedBall_self (by linarith), hz⟩ (r / 4) (by linarith)
    (ϕ := fun y => gradientSize S u y)
    (continuousOn_iff_continuous_domRestrict.1
      ((continuousOn_gradientSize hu isOpen_ball hS' h0).mono hXr))
    fun y => gradientSize_nonneg S u y
  have hx' : dist (x : ℂ) z ≤ 2 * (r / 4) := hx
  refine ⟨x, x.2.2, ε, hε, ball_subset_ball' (by linarith), by linarith, fun y hy' => ?_⟩
  refine hy ⟨y, mem_closedBall.2 ?_, hy'.2⟩ ?_
  · linarith [dist_triangle y x z, mem_ball.1 hy'.1]
  · exact (dist_comm _ _).trans_le (mem_ball.1 hy'.1).le

/-- Limits at the scale of the gradient, for given coordinates. -/
theorem IsFamily.exists_limit_of_gradientSize (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : S = univ ∨ S = upperHalf) {S' : Set ℂ} (hS' : S' = univ ∨ S' = upperHalf) {T : ℕ → Target}
    (hT : ∀ n, T n ∈ 𝒯) {R : ℝ} {u : ℕ → ℂ → Phase} {x : ℕ → ℂ} {ε M : ℕ → ℝ} (hx : ∀ n, x n ∈ S)
    (hu : ∀ n, IsBoundedCurve (T n) L R S (ball (x n) (ε n)) (u n)) (hε : ∀ n, 0 < ε n)
    (hM : ∀ n, gradientSize S (u n) (x n) = M n) (hM0 : ∀ n, 0 < M n)
    (hG : ∀ n, ∀ y ∈ ball (x n) (ε n) ∩ S, gradientSize S (u n) y ≤ 2 * M n)
    (hεM : Tendsto (fun n => ε n * M n) atTop atTop) {b : ℕ → ℂ} (hb : ∀ m : ℝ, ∀ᶠ n in atTop,
      ∀ ζ ∈ ball (0 : ℂ) m, (b n + (M n)⁻¹ * ζ ∈ S ↔ ζ ∈ S')) {ζ₀ : ℂ}
    (hζ : Tendsto (fun n => M n * (x n - b n)) atTop (𝓝 ζ₀)) :
    ∃ T' ∈ 𝒯, ∃ (w : ℂ → Phase) (φ : ℕ → ℕ) (s : ℕ → ℝ), StrictMono φ ∧ (∀ n, 0 < s n) ∧
      IsBoundedCurve T' L R S' univ w ∧ (∀ ζ ∈ S', gradientSize S' w ζ ≤ 2) ∧
      (∃ ζ ∈ S', gradientSize S' w ζ = 1) ∧ (∀ m : ℝ, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) m,
        b (φ n) + (M (φ n))⁻¹ * ζ ∈ ball (x (φ n)) (ε (φ n)) ∧
          (b (φ n) + (M (φ n))⁻¹ * ζ ∈ S ↔ ζ ∈ S')) ∧
      TendstoTarget (fun n => (T (φ n)).scale (s n)⁻¹) T' ∧ TendstoSmoothlyOn S' univ
        (fun n ζ => scaleFibre (s n) (u (φ n) (b (φ n) + (M (φ n))⁻¹ * ζ))) w := by
  obtain ⟨hcl, hconv, hSu⟩ := isClosed_convex_uniqueDiffOn hS
  obtain ⟨hcl', hconv', hSu'⟩ := isClosed_convex_uniqueDiffOn hS'
  set s : ℕ → ℝ := fun n => ‖(u n (x n)).2‖⁻¹ with hs
  have hxε : ∀ n, x n ∈ ball (x n) (ε n) ∩ S := fun n => ⟨mem_ball_self (hε n), hx n⟩
  have hs0 : ∀ n, 0 < s n := fun n => inv_pos.2 (norm_pos_iff.2 ((hu n).mapsTo (hxε n)))
  have hxb : ∀ n, b n + (M n)⁻¹ * (M n * (x n - b n)) = x n := fun n => by
    rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (hM0 n).ne'),
      add_sub_cancel]
  have hdist : ∀ n ζ, ‖b n + (M n)⁻¹ * ζ - x n‖ = (M n)⁻¹ * ‖ζ - M n * (x n - b n)‖ := fun n ζ => by
    nth_rw 1 [← hxb n]
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg (hM0 n).le]
  -- the coordinates of bounded sets lie in the balls
  have hball : ∀ m : ℝ, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) m,
      b n + (M n)⁻¹ * ζ ∈ ball (x n) (ε n) ∧ (b n + (M n)⁻¹ * ζ ∈ S ↔ ζ ∈ S') := fun m => by
    filter_upwards [hb m, hεM.eventually_gt_atTop (m + (‖ζ₀‖ + 1)),
      hζ.norm.eventually_le_const (lt_add_one ‖ζ₀‖)] with n h1 h2 h3 ζ hζ
    refine ⟨?_, h1 ζ hζ⟩
    rw [mem_ball, dist_eq_norm, hdist n, inv_mul_lt_iff₀ (hM0 n), mul_comm (M n)]
    exact ((norm_sub_le _ _).trans (add_le_add (mem_ball_zero_iff.1 hζ).le h3)).trans_lt h2
  have hζ₀ : ζ₀ ∈ S' := by
    refine hcl'.mem_of_tendsto hζ ?_
    filter_upwards [hball (‖ζ₀‖ + 1), hζ.norm.eventually_lt_const (lt_add_one ‖ζ₀‖)] with n h1 h2
    refine (h1 _ (mem_ball_zero_iff.2 h2)).2.1 ?_
    rw [hxb]
    exact hx n
  have hbox : ∀ᶠ n in atTop, scaleFibre (s n) (u n (b n + (M n)⁻¹ * ζ₀)) ∈ box (|R| + 2) := by
    filter_upwards [hball (‖ζ₀‖ + 1), (hζ.const_sub ζ₀).norm.eventually_le_const
      (by simp : ‖ζ₀ - ζ₀‖ < 1)] with n h1 h2
    obtain ⟨h3, h4⟩ := h1 ζ₀ (mem_ball_zero_iff.2 (lt_add_one _))
    have hy : b n + (M n)⁻¹ * ζ₀ ∈ ball (x n) (ε n) ∩ S := ⟨h3, h4.2 hζ₀⟩
    have h5 := (norm_sub_le_of_gradientSize_le (hu n).contDiffOn isOpen_ball (hu n).mapsTo
      ((convex_ball _ _).inter hconv) Subset.rfl (hG n) (hxε n) hy).2
    have h6 := (hu n).mapsTo hy
    have h7 : ‖(scaleFibre (s n) (u n (b n + (M n)⁻¹ * ζ₀))).2‖ =
        s n * ‖(u n (b n + (M n)⁻¹ * ζ₀)).2‖ := by
      rw [scaleFibre, norm_smul, Real.norm_of_nonneg (hs0 n).le]
    refine (mem_box_iff (smul_ne_zero (hs0 n).ne' h6)).2
      ⟨((hu n).norm_le _ hy).trans ((le_abs_self R).trans (by linarith)), ?_⟩
    rw [h7, Real.log_mul (hs0 n).ne' (norm_ne_zero_iff.2 h6), Real.log_inv, neg_add_eq_sub]
    refine h5.trans ?_
    rw [hdist, mul_assoc, mul_inv_cancel_left₀ (hM0 n).ne']
    linarith [abs_nonneg R]
  obtain ⟨T', hT', w, φ, hφ, hw, hTT', hlim⟩ := h.exists_subseq_isBoundedCurve hL hS' isOpen_univ
    (by rw [univ_inter]; exact hconv'.isPreconnected) hT (Eventually.of_forall hu)
    (b := b) (ρ := fun n => (M n)⁻¹) (s := s) (fun n => inv_pos.2 (hM0 n)) hs0
    (fun ζ _ => ⟨1, one_pos, 2, by
      filter_upwards [hball (‖ζ‖ + 1)] with n hn y hy
      have h1 := hn y (mem_ball_zero_iff.2 (by
        linarith [norm_le_norm_add_norm_sub' y ζ, mem_ball_iff_norm.1 hy]))
      refine ⟨h1.1, h1.2, fun hyS => ?_⟩
      rw [inv_mul_le_iff₀ (hM0 n), mul_comm (M n)]
      exact hG n _ ⟨h1.1, h1.2.2 hyS⟩⟩) ⟨mem_univ ζ₀, hζ₀⟩ hbox
  have hgr : ∀ m : ℝ, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) m ∩ S',
      gradientSize S' (fun ζ => scaleFibre (s n) (u n (b n + (M n)⁻¹ * ζ))) ζ =
        (M n)⁻¹ * gradientSize S (u n) (b n + (M n)⁻¹ * ζ) := fun m => (hball m).mono fun n hn =>
    ((hu n).rescale hL (h.apply_apply _ (hT n)) hSu' (inv_pos.2 (hM0 n)) (hs0 n) isOpen_ball
      hn).2
  have hgl := fun {ζ : ℂ} (hζ : ζ ∈ S') => hlim.tendsto_gradientSize hw.contDiffOn isOpen_univ hSu'
    ⟨mem_univ ζ, hζ⟩ (hw.mapsTo ⟨mem_univ ζ, hζ⟩)
  have hφ' := hφ.tendsto_atTop
  refine ⟨T', hT', w, φ, fun n => s (φ n), hφ, fun n => hs0 _, hw, fun ζ hζ => ?_, ⟨ζ₀, hζ₀, ?_⟩,
    fun m => hφ'.eventually (hball m), hTT', hlim⟩
  · refine le_of_tendsto ((hgl hζ).comp (tendsto_const_prod ⟨mem_univ ζ, hζ⟩)) ?_
    filter_upwards [hφ'.eventually (hgr (‖ζ‖ + 1)), hφ'.eventually (hball (‖ζ‖ + 1))] with n h1 h2
    have hm : ζ ∈ ball (0 : ℂ) (‖ζ‖ + 1) := mem_ball_zero_iff.2 (lt_add_one _)
    refine (h1 ζ ⟨hm, hζ⟩).trans_le ?_
    rw [inv_mul_le_iff₀ (hM0 _), mul_comm (M _)]
    exact hG _ _ ⟨(h2 ζ hm).1, (h2 ζ hm).2.2 hζ⟩
  · have h1 : ∀ᶠ n in atTop, (M n * (x n - b n) : ℂ) ∈ ball 0 (‖ζ₀‖ + 1) ∩ S' := by
      filter_upwards [hball (‖ζ₀‖ + 1), hζ.norm.eventually_lt_const (lt_add_one ‖ζ₀‖)] with n h1 h2
      refine ⟨mem_ball_zero_iff.2 h2, (h1 _ (mem_ball_zero_iff.2 h2)).2.1 ?_⟩
      rw [hxb]
      exact hx n
    have h2 := (hgl hζ₀).comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
      ⟨hζ.comp hφ', (hφ'.eventually h1).mono fun n hn => ⟨mem_univ _, hn.2⟩⟩))
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hφ'.eventually h1, hφ'.eventually (hgr (‖ζ₀‖ + 1))] with n h3 h4
    refine Eq.trans ?_ (h4 _ h3).symm
    rw [hxb, hM, inv_mul_cancel₀ (hM0 _).ne']

/-- Coordinates about points of a closed domain at given scales, in which a subsequence of the
points converges and the domain is the same, or the whole plane. -/
theorem exists_coordinates (hS : S = univ ∨ S = upperHalf) {x : ℕ → ℂ} {M : ℕ → ℝ}
    (hx : ∀ n, x n ∈ S) (hM : ∀ n, 0 < M n) :
    ∃ (S' : Set ℂ) (φ : ℕ → ℕ) (b : ℕ → ℂ) (ζ₀ : ℂ), (S' = univ ∨ S' = S) ∧ StrictMono φ ∧
      (∀ m : ℝ, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) m, (b n + (M (φ n))⁻¹ * ζ ∈ S ↔ ζ ∈ S')) ∧
        Tendsto (fun n => M (φ n) * (x (φ n) - b n)) atTop (𝓝 ζ₀) := by
  rcases hS with rfl | rfl
  · exact ⟨univ, id, x, 0, Or.inl rfl, strictMono_id, by simp, by simp⟩
  by_cases hbd : ∃ c, ∃ᶠ n in atTop, M n * (x n).im ≤ c
  · obtain ⟨c, hc⟩ := hbd
    obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_Icc (a := 0) (b := c)).tendsto_subseq'
      (x := fun n => M n * (x n).im) (hc.mono fun n hn => ⟨mul_nonneg (hM n).le (hx n), hn⟩)
    refine ⟨upperHalf, φ, fun n => (x (φ n)).re, a * Complex.I, Or.inr rfl, hφ, fun m =>
      Eventually.of_forall fun n ζ _ => ?_, ?_⟩
    · simp [upperHalf, hM]
    · refine (((Complex.continuous_ofReal.tendsto a).comp ha).mul_const Complex.I).congr fun n => ?_
      have h1 : x (φ n) - (x (φ n)).re = (x (φ n)).im * Complex.I :=
        sub_eq_iff_eq_add'.2 (Complex.re_add_im _).symm
      rw [h1]
      simp [mul_assoc]
  · push Not at hbd
    refine ⟨univ, id, x, 0, Or.inl rfl, strictMono_id, fun m => ?_, by simp⟩
    filter_upwards [hbd m] with n hn ζ hζ
    refine iff_of_true ?_ (mem_univ ζ)
    have h1 := (abs_le.1 (Complex.abs_im_le_norm ζ)).1
    have h2 := mem_ball_zero_iff.1 hζ
    have h3 : (x n + ((M n)⁻¹ : ℝ) * ζ).im = (M n)⁻¹ * (M n * (x n).im + ζ.im) := by
      rw [mul_add, inv_mul_cancel_left₀ (hM n).ne']
      simp
    show 0 ≤ (x n + ((M n)⁻¹ : ℝ) * ζ).im
    rw [h3]
    exact mul_nonneg (inv_pos.2 (hM n)).le (by linarith)

/-- **Rescaling.**  If the gradients of bounded curves at the centres of balls, times the radii,
tend to infinity, then in coordinates of smaller and smaller scale a subsequence converges to a
curve on the whole domain, or on the plane, with gradient at most two, and one at some point. -/
theorem IsFamily.exists_rescaled (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : S = univ ∨ S = upperHalf) {T : ℕ → Target} (hT : ∀ n, T n ∈ 𝒯) {R : ℝ}
    {u : ℕ → ℂ → Phase} {z : ℕ → ℂ} {r : ℕ → ℝ} (hz : ∀ n, z n ∈ S) (hr : ∀ n, 0 < r n)
    (hu : ∀ n, IsBoundedCurve (T n) L R S (ball (z n) (r n)) (u n))
    (hg : Tendsto (fun n => r n * gradientSize S (u n) (z n)) atTop atTop) :
    ∃ (S' : Set ℂ) (T' : Target) (w : ℂ → Phase) (φ : ℕ → ℕ) (b : ℕ → ℂ) (ρ s : ℕ → ℝ),
      (S' = univ ∨ S' = S) ∧ T' ∈ 𝒯 ∧ IsBoundedCurve T' L R S' univ w ∧
      (∀ ζ ∈ S', gradientSize S' w ζ ≤ 2) ∧ (∃ ζ ∈ S', gradientSize S' w ζ = 1) ∧
      StrictMono φ ∧ (∀ n, 0 < ρ n ∧ 0 < s n) ∧ (∀ m : ℝ, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) m,
        b n + ρ n * ζ ∈ ball (z (φ n)) (r (φ n)) ∧ (b n + ρ n * ζ ∈ S ↔ ζ ∈ S')) ∧
      TendstoTarget (fun n => (T (φ n)).scale (s n)⁻¹) T' ∧
      TendstoSmoothlyOn S' univ (fun n ζ => scaleFibre (s n) (u (φ n) (b n + ρ n * ζ))) w := by
  obtain ⟨hcl, hconv, hSu⟩ := isClosed_convex_uniqueDiffOn hS
  choose x hxS ε hε hsub hle hG using fun n => exists_gradientSize_le_two_mul hcl hSu
    (hu n).contDiffOn (hu n).mapsTo (hz n) (hr n)
  have hεM : Tendsto (fun n => ε n * gradientSize S (u n) (x n)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hle n])
      (hg.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  obtain ⟨φ₀, hφ₀, hpos⟩ := extraction_of_eventually_atTop (hεM.eventually_gt_atTop 0)
  have hM : ∀ n, 0 < gradientSize S (u (φ₀ n)) (x (φ₀ n)) := fun n =>
    pos_of_mul_pos_right (hpos n) (hε _).le
  obtain ⟨S', φ₁, b, ζ₀, hS', hφ₁, hb, hζ₀⟩ := exists_coordinates hS (fun n => hxS (φ₀ n)) hM
  have hφ := hφ₀.comp hφ₁
  obtain ⟨T', hT', w, φ₂, s, hφ₂, hs, hw, h1, h2, h3, h4, h5⟩ :=
    h.exists_limit_of_gradientSize hL hS (hS'.elim Or.inl fun e => e ▸ hS)
    (T := fun n => T (φ₀ (φ₁ n))) (fun n => hT _)
    (u := fun n => u (φ₀ (φ₁ n))) (x := fun n => x (φ₀ (φ₁ n))) (ε := fun n => ε (φ₀ (φ₁ n)))
    (fun n => hxS _) (fun n => (hu _).mono isOpen_ball (hsub _)) (fun n => hε _) (fun n => rfl)
    (fun n => hM _) (fun n => hG _) (hεM.comp hφ.tendsto_atTop) hb hζ₀
  exact ⟨S', T', w, fun n => φ₀ (φ₁ (φ₂ n)), fun n => b (φ₂ n), _, s, hS', hT', hw, h1, h2,
    hφ.comp hφ₂, fun n => ⟨inv_pos.2 (hM _), hs n⟩, fun m => (h3 m).mono fun n hn ζ hζ =>
      ⟨hsub _ (hn ζ hζ).1, (hn ζ hζ).2⟩, h4, h5⟩

/-- **Rescaling with energies**: the limit of the curves is a curve for a limit of scaled targets,
and its energy is at most that of the curves. -/
theorem IsFamily.exists_rescaled_energy (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : S = univ ∨ S = upperHalf) {T : ℕ → Target} (hT : ∀ n, T n ∈ 𝒯) {R : ℝ}
    {u : ℕ → ℂ → Phase} {z : ℕ → ℂ} {r : ℕ → ℝ} (hz : ∀ n, z n ∈ S) (hr : ∀ n, 0 < r n)
    (hu : ∀ n, IsBoundedCurve (T n) L R S (ball (z n) (r n)) (u n))
    (hg : Tendsto (fun n => r n * gradientSize S (u n) (z n)) atTop atTop) :
    ∃ (S' : Set ℂ) (T' : Target) (w : ℂ → Phase) (φ : ℕ → ℕ) (σ : ℕ → ℝ),
      (S' = univ ∨ S' = S) ∧ T' ∈ 𝒯 ∧ StrictMono φ ∧ (∀ n, 0 < σ n) ∧
      TendstoTarget (fun n => (T (φ n)).scale (σ n)) T' ∧ IsBoundedCurve T' L R S' univ w ∧
      (∃ ζ ∈ S', gradientSize S' w ζ = 1) ∧ ∀ E : ℝ≥0∞,
        (∀ᶠ n in atTop, (T n).energy S (ball (z n) (r n)) (u n) ≤ E) → T'.energy S' univ w ≤ E := by
  obtain ⟨S', T', w, φ, b, ρ, s, hS', hT', hw, -, h2, hφ, hρs, h3, h4, h5⟩ :=
    h.exists_rescaled hL hS hT hz hr hu hg
  obtain ⟨hcl', -, hSu'⟩ := isClosed_convex_uniqueDiffOn (hS'.elim Or.inl fun e => e ▸ hS)
  refine ⟨S', T', w, φ, _, hS', hT', hφ, fun n => inv_pos.2 (hρs n).2, h4, hw, h2, fun E hE => ?_⟩
  have hφ' := hφ.tendsto_atTop
  refine h5.energy_le hw.contDiffOn hw.mapsTo isOpen_univ hSu' hcl' h4 (h.contDiffOn_weight T' hT')
    (fun n => h.contDiffOn_weight _ (h.scale_mem _ (hT _) _ (inv_pos.2 (hρs n).2)))
    (fun ζ _ => ⟨1, one_pos, (h3 (‖ζ‖ + 1)).mono fun n hn => ?_⟩) fun K _ hK => ?_
  · have h6 := ((hu (φ n)).rescale hL (h.apply_apply _ (hT _)) hSu' (hρs n).1 (hρs n).2
      isOpen_ball hn).1.mono isOpen_ball (D' := ball ζ 1) fun y hy => mem_ball_zero_iff.2 (by
        linarith [norm_le_norm_add_norm_sub' y ζ, mem_ball_iff_norm.1 hy])
    exact ⟨h6.contDiffOn, h6.mapsTo⟩
  · obtain ⟨m, hm⟩ := hK.isBounded.subset_ball (0 : ℂ)
    refine ((h3 m).and (hφ'.eventually hE)).frequently.mono fun n ⟨hn, hn'⟩ => ?_
    refine (lintegral_mono_set (inter_subset_inter_left S' hm)).trans ?_
    refine (Target.energy_rescale ((h.contDiffOn_weight _ (hT _)).differentiableOn (by simp))
      hSu' hcl'.measurableSet (hu (φ n)).contDiffOn (hu (φ n)).mapsTo (hρs n).1 (hρs n).2
        isOpen_ball hn).trans_le ((lintegral_mono_set (inter_subset_inter_left S ?_)).trans hn')
    exact image_subset_iff.2 fun y hy => (hn y hy).1

end KnotContact.Compactness
