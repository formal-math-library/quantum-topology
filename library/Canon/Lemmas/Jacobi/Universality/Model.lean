/-
The push-offs of a singular knot with uniform bounds.
-/
import Canon.Lemmas.Jacobi.Convergence.Chord
import Canon.Lemmas.Jacobi.Universality.Circle
import Canon.Lemmas.Vassiliev.PositivePushoff
import Canon.Lemmas.Vassiliev.UnfoldingMap
import Canon.Vassiliev.Symbol

/-!
# The model resolutions of a singular knot

A singular knot has, for a regular direction `e`, push-offs with height equal to the radius of
their windows.  Short chords are controlled by the projection along `e`, pairs of points near a
double point by the independence of the two velocities and `e`, and all other pairs of points by
compactness; so the bounds do not depend on the radius.

## Main results

* `Jacobi.Universality.exists_model`
-/

open Set Filter Knot
open scoped ContDiff Manifold Topology

noncomputable section

namespace Jacobi.Universality

open Vassiliev (IsSingCurve IsChordParams IsRegularDir SamePt)
open Vassiliev.Pushoff (bump)

namespace Model

theorem circleDist_le_turns (u v : ℝ) (m : ℤ) :
    circleDist u v ≤ |u - v - m * (2 * Real.pi)| := by
  rw [← circleDist_add_turns u v (-m)]
  refine (circleDist_le_abs _ _).trans (le_of_eq (congrArg _ ?_))
  push_cast
  ring

theorem circleDist_eq_zero_of_samePt {u v : ℝ} (h : SamePt u v) : circleDist u v = 0 := by
  obtain ⟨m, hm⟩ := h
  refine le_antisymm ((circleDist_le_turns u v m).trans (le_of_eq ?_)) (circleDist_nonneg u v)
  rw [hm, sub_self, abs_zero]

theorem continuous_circleDist {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => circleDist (f x) (g x) :=
  continuous_norm.comp ((AddCircle.continuous_mk' _).comp (hf.sub hg))

/-- A parameter differs from one in the first period by whole turns. -/
theorem exists_mem_Icc_turns (u : ℝ) :
    ∃ m : ℤ, u + m * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  obtain ⟨h, k, hk⟩ := (toIcoMod_eq_iff (hp := Real.two_pi_pos) (a := 0) (b := u)).1 rfl
  refine ⟨-k, ?_⟩
  rw [zsmul_eq_mul] at hk
  have e : u + ((-k : ℤ) : ℝ) * (2 * Real.pi) = toIcoMod Real.two_pi_pos 0 u := by
    push_cast
    linarith
  rw [e]
  exact ⟨h.1, by linarith [h.2]⟩

/-! ### The bump -/

theorem bump_eq_zero_of_le {r c t : ℝ} (hr : 0 < r) (h : 3 * r ≤ circleDist t c) :
    bump r c t = 0 :=
  Vassiliev.Pushoff.bump_eq_zero hr fun m => h.trans (circleDist_le_turns t c m)

theorem smoothTransition_half_le_bump {r c t : ℝ} (hr : 0 < r) (h : circleDist t c ≤ r) :
    Real.smoothTransition (1 / 2) ≤ bump r c t := by
  obtain ⟨m, hm⟩ := exists_eq_circleDist t c
  refine Real.smoothTransition.monotone ?_
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t - c - m * (2 * Real.pi))
  rw [Real.cos_sub_int_mul_two_pi] at h1
  have h2 : (t - c - m * (2 * Real.pi)) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs (t - c - m * (2 * Real.pi)), ← hm]
    exact pow_le_pow_left₀ (circleDist_nonneg t c) h 2
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith

/-- The first two derivatives of the transition function vanish up to zero and are bounded. -/
theorem exists_bound_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x,
      |deriv Real.smoothTransition x| ≤ M ∧ |deriv (deriv Real.smoothTransition) x| ≤ M ∧
        (x ≤ 0 → deriv Real.smoothTransition x = 0 ∧
          deriv (deriv Real.smoothTransition) x = 0) := by
  set s₁ := deriv Real.smoothTransition
  set s₂ := deriv s₁
  have hs : ContDiff ℝ ∞ s₁ :=
    (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2
  have hc₁ : Continuous s₁ := hs.continuous
  have hc₂ : Continuous s₂ := (contDiff_infty_iff_deriv.1 hs).2.continuous
  have hout : ∀ x, x < 0 ∨ 1 < x → s₁ x = 0 ∧ s₂ x = 0 := by
    intro x hx
    have hev : ∀ᶠ y in 𝓝 x, s₁ y = 0 := by
      rcases hx with hx | hx
      · filter_upwards [eventually_lt_nhds hx] with y hy
        have he : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          (eventually_lt_nhds hy).mono fun z hz => Real.smoothTransition.zero_of_nonpos hz.le
        simpa [s₁] using he.deriv_eq
      · filter_upwards [eventually_gt_nhds hx] with y hy
        have he : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
          (eventually_gt_nhds hy).mono fun z hz => Real.smoothTransition.one_of_one_le hz.le
        simpa [s₁] using he.deriv_eq
    refine ⟨hev.self_of_nhds, ?_⟩
    have he : s₁ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hev
    simpa [s₂] using he.deriv_eq
  have hnonpos : ∀ x ≤ (0 : ℝ), s₁ x = 0 ∧ s₂ x = 0 := by
    have h₁ : EqOn s₁ 0 (closure (Iio 0)) :=
      EqOn.closure (fun x hx => (hout x (Or.inl hx)).1) hc₁ continuous_const
    have h₂ : EqOn s₂ 0 (closure (Iio 0)) :=
      EqOn.closure (fun x hx => (hout x (Or.inl hx)).2) hc₂ continuous_const
    rw [closure_Iio] at h₁ h₂
    exact fun x hx => ⟨h₁ hx, h₂ hx⟩
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc₂.continuousOn
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun x => ?_⟩
  by_cases hx : x < 0 ∨ 1 < x
  · obtain ⟨h1, h2⟩ := hout x hx
    rw [h1, h2, abs_zero]
    exact ⟨le_max_left _ _, le_max_left _ _, fun _ => ⟨rfl, rfl⟩⟩
  · rw [not_or, not_lt, not_lt] at hx
    exact ⟨(hM₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _)), fun h => hnonpos x h⟩

/-- The first two derivatives of a bump are bounded by the powers of the inverse radius and
vanish outside its window. -/
theorem exists_bound_bump : ∃ M : ℝ, 0 ≤ M ∧ ∀ r c t : ℝ, 0 < r →
    |deriv (bump r c) t| * r ≤ M ∧ |deriv (deriv (bump r c)) t| * r ^ 2 ≤ M ∧
      (3 * r ≤ circleDist t c → deriv (deriv (bump r c)) t = 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_smoothTransition
  refine ⟨10 * M, by positivity, fun r c t hr => ?_⟩
  set g : ℝ → ℝ := fun x => 1 - (1 - Real.cos (x - c)) / r ^ 2 with hg
  set g' : ℝ → ℝ := fun x => -Real.sin (x - c) / r ^ 2 with hg'
  have hdg : ∀ x, HasDerivAt g (g' x) x := fun x => by
    have h := (((((hasDerivAt_id' x).sub_const c).cos).const_sub 1).div_const (r ^ 2)).const_sub 1
    refine h.congr_deriv ?_
    simp only [hg']
    ring
  have hdg' : ∀ x, HasDerivAt g' (-Real.cos (x - c) / r ^ 2) x := fun x => by
    have h := ((((hasDerivAt_id' x).sub_const c).sin).neg).div_const (r ^ 2)
    simpa [hg'] using h
  have hs : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hs' : Differentiable ℝ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2.differentiable (by simp)
  have hd : deriv (bump r c) = fun x => deriv Real.smoothTransition (g x) * g' x :=
    funext fun x => ((hs _).hasDerivAt.comp x (hdg x)).deriv
  have hdd : deriv (deriv (bump r c)) t = deriv (deriv Real.smoothTransition) (g t) * g' t * g' t +
      deriv Real.smoothTransition (g t) * (-Real.cos (t - c) / r ^ 2) := by
    rw [hd]
    exact (((hs' _).hasDerivAt.comp t (hdg t)).mul (hdg' t)).deriv
  obtain ⟨h1, h2, h3⟩ := hM (g t)
  by_cases hg0 : g t ≤ 0
  · obtain ⟨z1, z2⟩ := h3 hg0
    rw [hdd, hd]
    simp [z1, z2, hM0]
  have hin : circleDist t c < 3 * r := by
    by_contra h
    exact hg0 (Real.smoothTransition.zero_iff_nonpos.1 (bump_eq_zero_of_le hr (not_lt.1 h)))
  refine ⟨?_, ?_, fun h => absurd h (not_le.2 hin)⟩
  all_goals
    obtain ⟨m, hm⟩ := exists_eq_circleDist t c
    have hsin : |g' t| * r ≤ 3 := by
      have h' : |Real.sin (t - c)| ≤ 3 * r := by
        rw [← Real.sin_sub_int_mul_two_pi (t - c) m]
        exact Real.abs_sin_le_abs.trans (hm ▸ hin.le)
      rw [hg', abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith
  · rw [hd, abs_mul, mul_assoc]
    exact (mul_le_mul h1 hsin (by positivity) hM0).trans (by linarith)
  · have hcos : |-Real.cos (t - c) / r ^ 2| * r ^ 2 ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2),
        div_mul_cancel₀ _ (by positivity)]
      exact Real.abs_cos_le_one _
    rw [hdd]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
    have hA : |deriv (deriv Real.smoothTransition) (g t) * g' t * g' t| * r ^ 2 ≤ M * (3 * 3) := by
      rw [abs_mul, abs_mul, show ∀ p q : ℝ, p * q * q * r ^ 2 = p * ((q * r) * (q * r)) from
        fun p q => by ring]
      exact mul_le_mul h2 (mul_le_mul hsin hsin (by positivity) (by norm_num)) (by positivity) hM0
    have hB : |deriv Real.smoothTransition (g t) * (-Real.cos (t - c) / r ^ 2)| * r ^ 2 ≤
        M * 1 := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul h1 hcos (by positivity) hM0
    rw [add_mul]
    linarith

/-! ### The geometry of a singular curve -/

variable {k : ℕ} {κ : ℝ → Space} {e : Space}

/-- The projection along a unit vector. -/
theorem norm_sub_inner_smul_le (he : ‖e‖ = 1) (x : Space) :
    ‖x - inner ℝ e x • e‖ ≤ 2 * ‖x‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h : ‖inner ℝ e x • e‖ ≤ ‖x‖ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    simpa [he] using abs_real_inner_le_norm e x
  linarith

/-- **Short chords**, also after pushing along `e`. -/
theorem exists_short (hκ : ContDiff ℝ ∞ κ) (hper : Function.Periodic κ (2 * Real.pi))
    (he : ‖e‖ = 1) (hind : ∀ t, LinearIndependent ℝ ![deriv κ t, e]) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ (u v w : ℝ), circleDist u v ≤ η →
      c * circleDist u v ≤ ‖κ u - κ v + w • e‖ := by
  set P : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space - (innerSL ℝ e).smulRight e with hP
  have hPx : ∀ x, P x = x - inner ℝ e x • e := fun x => by simp [hP, innerSL_apply_apply]
  have hPe : ∀ w : ℝ, P (w • e) = 0 := fun w => by
    rw [map_smul, hPx, real_inner_self_eq_norm_sq, he]
    simp
  set φ : ℝ → Space := fun t => P (κ t) with hφ
  have hφs : ContDiff ℝ ∞ φ := P.contDiff.comp hκ
  have hφper : Function.Periodic φ (2 * Real.pi) := fun t => congrArg P (hper t)
  have hd : ∀ t, deriv φ t = P (deriv κ t) := fun t =>
    (P.hasFDerivAt.comp_hasDerivAt t ((hκ.differentiable (by simp)) t).hasDerivAt).deriv
  have hne : ∀ u, Convergence.chord φ (u, 0) ≠ 0 := fun u h => by
    have h0 : P (deriv κ u) = 0 := by rw [← hd]; simpa [Convergence.chord] using h
    rw [hPx, sub_eq_zero] at h0
    have h1 := LinearIndependent.pair_iff.1 (hind u) 1 (-(inner ℝ e (deriv κ u)))
    rw [one_smul, neg_smul, ← h0, add_neg_cancel] at h1
    exact one_ne_zero (h1 rfl).1
  have hf : Continuous fun q : ℝ × ℝ => ‖Convergence.chord φ q‖ :=
    (Convergence.contDiff_chord hφs).continuous.norm
  obtain ⟨c, hc, hcle⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_forall_le'
    (hf.comp (continuous_id.prodMk continuous_const)).continuousOn
    (a := 0) fun u _ => norm_pos_iff.2 (hne u)
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) (2 * Real.pi),
      c / 2 < ‖Convergence.chord φ (u, δ)‖ :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      ((hf.comp (continuous_snd.prodMk continuous_fst)).tendsto ((0 : ℝ), u)).eventually_const_lt
        (lt_of_lt_of_le (half_lt_self hc) (hcle u hu))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η / 2, c / 4, half_pos hη, by positivity, fun u v w huv => ?_⟩
  obtain ⟨m, hm⟩ := exists_eq_circleDist u v
  obtain ⟨i, hi⟩ := exists_mem_Icc_turns v
  set v' := v + i * (2 * Real.pi)
  set δ := u - v - m * (2 * Real.pi)
  have hδ : |δ| < η := by rw [← hm]; linarith
  have he' : δ • Convergence.chord φ (v', δ) = P (κ u - κ v + w • e) := by
    rw [Convergence.smul_chord hφs, map_add, hPe, add_zero, map_sub]
    simp only [hφ, v', δ]
    rw [periodic_apply_add_turns hper v i,
      show v + i * (2 * Real.pi) + (u - v - m * (2 * Real.pi)) =
        u + ((i - m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      periodic_apply_add_turns hper u]
  have h1 := hball (show dist δ 0 < η by simpa [Real.dist_eq] using hδ) v' hi
  have h2 := norm_sub_inner_smul_le he (κ u - κ v + w • e)
  rw [← hPx, ← he', norm_smul, Real.norm_eq_abs, ← hm] at h2
  nlinarith [circleDist_nonneg u v]

variable {a b : Fin k → ℝ}

/-- **Pairs of points near a double point**, also after pushing the first branch along `e`. -/
theorem exists_near (hκ : IsSingCurve κ a b)
    (hind : ∀ j, LinearIndependent ℝ ![deriv κ (a j), deriv κ (b j), e]) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (j : Fin k) (u v w : ℝ),
      circleDist u (a j) ≤ δ → circleDist v (b j) ≤ δ →
        c * (circleDist u (a j) + circleDist v (b j) + |w|) ≤ ‖κ u + w • e - κ v‖ := by
  have hlin : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ x y w : ℝ,
      c * (|x| + |y| + |w|) ≤ ‖x • deriv κ (a j) + y • deriv κ (b j) + w • e‖ := by
    intro j
    obtain ⟨L, hL0, hL⟩ := LinearMap.exists_antilipschitzWith
      (Fintype.linearCombination ℝ ![deriv κ (a j), deriv κ (b j), e])
      (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 (hind j)))
    refine ⟨((3 : ℝ) * L)⁻¹, by positivity, fun x y w => ?_⟩
    have h := hL.le_mul_dist ![x, y, w] 0
    rw [map_zero, dist_zero_right, dist_zero_right, Fintype.linearCombination_apply,
      Fin.sum_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h
    have hi := fun i => norm_le_pi_norm (f := ![x, y, w]) i
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.norm_eq_abs] at h0 h1 h2
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  choose c₀ hc₀ hlin using hlin
  obtain ⟨c, hc, hcle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ c₀ j := by
    rcases isEmpty_or_nonempty (Fin k) with h | h
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min c₀
      exact ⟨c₀ i, hc₀ i, hi⟩
  refine ⟨c / 2, half_pos hc, eventually_all.2 fun j => ?_⟩
  have hd : ∀ p : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, |x| ≤ δ →
      ‖κ (p + x) - κ p - x • deriv κ p‖ ≤ c / 2 * |x| := by
    intro p
    have h := (hasDerivAt_iff_isLittleO_nhds_zero.1
      ((hκ.1.differentiable (by simp)) p).hasDerivAt).def (half_pos hc)
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hρ)] with δ hδ x hx
    simpa [Real.norm_eq_abs] using hball (show dist x 0 < ρ by
      simpa [Real.dist_eq] using hx.trans_lt hδ)
  filter_upwards [hd (a j), hd (b j)] with δ hA hB u v w hu hv
  obtain ⟨mu, hmu⟩ := exists_eq_circleDist u (a j)
  obtain ⟨mv, hmv⟩ := exists_eq_circleDist v (b j)
  set x := u - a j - mu * (2 * Real.pi)
  set y := v - b j - mv * (2 * Real.pi)
  have hu' : κ u = κ (a j + x) := by
    rw [show a j + x = u + ((-mu : ℤ) : ℝ) * (2 * Real.pi) by simp [x]; ring,
      periodic_apply_add_turns hκ.periodic]
  have hv' : κ v = κ (b j + y) := by
    rw [show b j + y = v + ((-mv : ℤ) : ℝ) * (2 * Real.pi) by simp [y]; ring,
      periodic_apply_add_turns hκ.periodic]
  have hab : κ (a j) = κ (b j) :=
    (hκ.2.2.1 _ _).2 (Or.inr ⟨j, Or.inl ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩)
  have hxa := hA x (hmu ▸ hu)
  have hyb := hB y (hmv ▸ hv)
  have key := hlin j x (-y) w
  rw [abs_neg] at key
  rw [hu', hv', hmu, hmv]
  have e1 : x • deriv κ (a j) + (-y) • deriv κ (b j) + w • e =
      (κ (a j + x) + w • e - κ (b j + y)) - (κ (a j + x) - κ (a j) - x • deriv κ (a j)) +
        (κ (b j + y) - κ (b j) - y • deriv κ (b j)) := by
    rw [hab, neg_smul]
    abel
  rw [e1] at key
  have h3 := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _) |>.trans' key
  nlinarith [mul_le_mul_of_nonneg_right (hcle j) (by positivity : 0 ≤ |x| + |y| + |w|),
    mul_nonneg hc.le (abs_nonneg w)]

/-- **The other pairs of points** keep a distance. -/
theorem exists_apart (hκ : IsSingCurve κ a b) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v : ℝ, η ≤ circleDist u v →
      (∀ j, (δ ≤ circleDist u (a j) ∨ δ ≤ circleDist v (b j)) ∧
        (δ ≤ circleDist v (a j) ∨ δ ≤ circleDist u (b j))) → ρ ≤ ‖κ u - κ v‖ := by
  set S : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) ∩
    ({q | η ≤ circleDist q.1 q.2} ∩ ⋂ j,
      (({q | δ ≤ circleDist q.1 (a j)} ∪ {q | δ ≤ circleDist q.2 (b j)}) ∩
        ({q | δ ≤ circleDist q.2 (a j)} ∪ {q | δ ≤ circleDist q.1 (b j)}))) with hS
  have h1 : ∀ z, IsClosed {q : ℝ × ℝ | δ ≤ circleDist q.1 z} := fun z =>
    isClosed_le continuous_const
      (continuous_circleDist continuous_fst continuous_const)
  have h2 : ∀ z, IsClosed {q : ℝ × ℝ | δ ≤ circleDist q.2 z} := fun z =>
    isClosed_le continuous_const
      (continuous_circleDist continuous_snd continuous_const)
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (continuous_circleDist continuous_fst continuous_snd)).inter
      (isClosed_iInter fun j => ((h1 _).union (h2 _)).inter ((h2 _).union (h1 _))))
  obtain ⟨ρ, hρ, hle⟩ := hSc.exists_forall_le'
    (show Continuous fun q : ℝ × ℝ => ‖κ q.1 - κ q.2‖ from
      ((hκ.1.continuous.comp continuous_fst).sub
        (hκ.1.continuous.comp continuous_snd)).norm).continuousOn (a := 0) (by
    rintro ⟨u, v⟩ ⟨-, huv, hj⟩
    rw [mem_iInter] at hj
    show 0 < ‖κ u - κ v‖
    rw [norm_pos_iff, Ne, sub_eq_zero]
    intro h
    rcases (hκ.2.2.1 u v).1 h with hs | ⟨j, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · have h0 : η ≤ circleDist u v := huv
      linarith [circleDist_eq_zero_of_samePt hs]
    · have h' : δ ≤ circleDist u (a j) ∨ δ ≤ circleDist v (b j) := (hj j).1
      rw [circleDist_eq_zero_of_samePt hu, circleDist_eq_zero_of_samePt hv] at h'
      rcases h' with h' | h' <;> linarith
    · have h' : δ ≤ circleDist v (a j) ∨ δ ≤ circleDist u (b j) := (hj j).2
      rw [circleDist_eq_zero_of_samePt hu, circleDist_eq_zero_of_samePt hv] at h'
      rcases h' with h' | h' <;> linarith)
  refine ⟨ρ, hρ, fun u v huv hj => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_Icc_turns u
  obtain ⟨l, hl⟩ := exists_mem_Icc_turns v
  have hr : ∀ x y, circleDist x (y + l * (2 * Real.pi)) = circleDist x y := fun x y => by
    rw [circleDist_comm, circleDist_add_turns, circleDist_comm]
  have h := hle (u + i * (2 * Real.pi), v + l * (2 * Real.pi))
    ⟨⟨hi, hl⟩, by simpa [hr, circleDist_add_turns] using huv, mem_iInter.2 fun j => by
      simpa [circleDist_add_turns] using hj j⟩
  simpa [periodic_apply_add_turns hκ.periodic] using h

/-- A point of the curve off the parameters of a double point keeps a distance from it. -/
theorem exists_apart_centre (hκ : IsSingCurve κ a b) (hab : IsChordParams a b) {δ : ℝ}
    (hδ : 0 < δ) (j : Fin k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, δ ≤ circleDist t (a j) → δ ≤ circleDist t (b j) →
      ρ ≤ ‖κ t - κ (a j)‖ := by
  have h1 : ∀ z, IsClosed {t : ℝ | δ ≤ circleDist t z} := fun z =>
    isClosed_le continuous_const
      (continuous_circleDist continuous_id continuous_const)
  obtain ⟨ρ, hρ, hle⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).inter_right
      ((h1 (a j)).inter (h1 (b j)))).exists_forall_le'
    (show Continuous fun t : ℝ => ‖κ t - κ (a j)‖ from
      (hκ.1.continuous.sub continuous_const).norm).continuousOn (a := 0) (by
    rintro t ⟨-, hta, htb⟩
    show 0 < ‖κ t - κ (a j)‖
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have hta' : δ ≤ circleDist t (a j) := hta
    have htb' : δ ≤ circleDist t (b j) := htb
    rcases (hκ.2.2.1 t (a j)).1 h with hs | ⟨i, ⟨-, hs⟩ | ⟨ht, hs⟩⟩
    · linarith [circleDist_eq_zero_of_samePt hs]
    · exact hab.2.2 j i hs
    · obtain rfl := hab.1 j i hs
      linarith [circleDist_eq_zero_of_samePt ht])
  refine ⟨ρ, hρ, fun t hta htb => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_Icc_turns t
  have h := hle (t + i * (2 * Real.pi))
    ⟨hi, by simpa [circleDist_add_turns] using hta, by simpa [circleDist_add_turns] using htb⟩
  simpa [periodic_apply_add_turns hκ.periodic] using h

/-- A closed curve and its first two derivatives are bounded. -/
theorem exists_bound_curve (hκ : ContDiff ℝ ∞ κ) (hper : Function.Periodic κ (2 * Real.pi)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖κ t‖ ≤ B ∧ ‖deriv κ t‖ ≤ B ∧ ‖deriv (deriv κ) t‖ ≤ B := by
  have h1 := (contDiff_infty_iff_deriv.1 hκ).2
  have hp : Function.Periodic (deriv κ) (2 * Real.pi) := fun x => by
    rw [← deriv_comp_add_const, funext hper]
  have hp' : Function.Periodic (deriv (deriv κ)) (2 * Real.pi) := fun x => by
    rw [← deriv_comp_add_const, funext hp]
  have hK := isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hκ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn h1.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.1 h1).2.continuous.continuousOn
  refine ⟨max 0 (max B₀ (max B₁ B₂)), le_max_left _ _, fun t => ?_⟩
  obtain ⟨m, hm⟩ := exists_mem_Icc_turns t
  have x0 := hB₀ _ hm
  have x1 := hB₁ _ hm
  have x2 := hB₂ _ hm
  rw [periodic_apply_add_turns hper] at x0
  rw [periodic_apply_add_turns hp] at x1
  rw [periodic_apply_add_turns hp'] at x2
  exact ⟨x0.trans (le_max_of_le_right (le_max_left _ _)),
    x1.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    x2.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩

/-! ### The pushed curves -/

variable {r : ℝ} {σ : Fin k → Bool}

theorem abs_coeff (hr : 0 < r) (l : Fin k) :
    |(if σ l then (1 : ℝ) else -1) * (1 * r)| = r := by
  split_ifs <;> simp [abs_of_pos hr]

theorem abs_bump (r c t : ℝ) : |bump r c t| = bump r c t :=
  abs_of_nonneg (Vassiliev.Pushoff.bump_mem_Icc r c t).1

/-- The pushed curve differs from the given one by a multiple of `e`. -/
theorem exists_pushCurve_sub (κ : ℝ → Space) (e : Space) (a : Fin k → ℝ) (r : ℝ)
    (σ : Fin k → Bool) (u v : ℝ) : ∃ w : ℝ,
      pushCurve κ e a 1 r σ u - pushCurve κ e a 1 r σ v = κ u - κ v + w • e := by
  refine ⟨(∑ l, (if σ l then 1 else -1) * (1 * r) * bump r (a l) u) -
    ∑ l, (if σ l then 1 else -1) * (1 * r) * bump r (a l) v, ?_⟩
  rw [pushCurve, pushCurve, sub_smul, add_sub_add_comm]

/-- The pushed curve stays near the given one. -/
theorem norm_pushCurve_sub_le (he : ‖e‖ = 1) (hr : 0 < r) (t : ℝ) :
    ‖pushCurve κ e a 1 r σ t - κ t‖ ≤ k * r := by
  rw [pushCurve, add_sub_cancel_left, norm_smul, he, mul_one]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun l _ => ?_).trans (by simp))
  rw [Real.norm_eq_abs, abs_mul, abs_coeff hr, abs_bump]
  exact mul_le_of_le_one_right hr.le (Vassiliev.Pushoff.bump_mem_Icc r (a l) t).2

/-- The velocity of the pushed curve. -/
theorem deriv_pushCurve (hκ : ContDiff ℝ ∞ κ) (e : Space) (a : Fin k → ℝ) (r : ℝ)
    (σ : Fin k → Bool) : deriv (pushCurve κ e a 1 r σ) = fun x => deriv κ x +
      (∑ l, (if σ l then 1 else -1) * (1 * r) * deriv (bump r (a l)) x) • e :=
  funext fun x => (((hκ.differentiable (by simp)) x).hasDerivAt.add
    ((HasDerivAt.fun_sum fun l _ => ((Vassiliev.Pushoff.differentiable_bump r (a l)
      x).hasDerivAt).const_mul _).smul_const e)).deriv

theorem norm_deriv_pushCurve_le (hκ : ContDiff ℝ ∞ κ) (he : ‖e‖ = 1) (hr : 0 < r) {B M : ℝ}
    (hB : ∀ t, ‖deriv κ t‖ ≤ B) (hM : ∀ c t, |deriv (bump r c) t| * r ≤ M) (t : ℝ) :
    ‖deriv (pushCurve κ e a 1 r σ) t‖ ≤ B + k * M := by
  rw [deriv_pushCurve hκ]
  refine (norm_add_le _ _).trans (add_le_add (hB t) ?_)
  rw [norm_smul, he, mul_one]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun l _ => ?_).trans (by simp))
  rw [Real.norm_eq_abs, abs_mul, abs_coeff hr, mul_comm]
  exact hM (a l) t

theorem norm_deriv_deriv_pushCurve_le (hκ : ContDiff ℝ ∞ κ) (he : ‖e‖ = 1) (hr : 0 < r)
    {B M : ℝ} (hB : ∀ t, ‖deriv (deriv κ) t‖ ≤ B) (hM0 : 0 ≤ M)
    (hM : ∀ c t, |deriv (deriv (bump r c)) t| * r ^ 2 ≤ M ∧
      (3 * r ≤ circleDist t c → deriv (deriv (bump r c)) t = 0))
    {P : Finset ℝ} (hP : ∀ l, a l ∈ P) (t : ℝ) :
    ‖deriv (deriv (pushCurve κ e a 1 r σ)) t‖ * scaleAt P r t ≤
      B * (r + Real.pi) + k * (4 * M) := by
  have hb : ∀ l, Differentiable ℝ (deriv (bump r (a l))) := fun l =>
    (contDiff_infty_iff_deriv.1 (Vassiliev.Pushoff.contDiff_bump r (a l))).2.differentiable
      (by simp)
  have hd : HasDerivAt (deriv (pushCurve κ e a 1 r σ)) (deriv (deriv κ) t +
      (∑ l, (if σ l then 1 else -1) * (1 * r) * deriv (deriv (bump r (a l))) t) • e) t := by
    rw [deriv_pushCurve hκ]
    exact (((contDiff_infty_iff_deriv.1 hκ).2.differentiable (by simp)) t).hasDerivAt.add
      ((HasDerivAt.fun_sum fun l _ => ((hb l t).hasDerivAt).const_mul _).smul_const e)
  rw [hd.deriv]
  have hs0 : 0 ≤ scaleAt P r t := hr.le.trans (r_le_scaleAt _ _ _)
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hs0).trans ?_
  rw [add_mul, norm_smul, he, mul_one]
  refine add_le_add (mul_le_mul (hB t) (scaleAt_le _ _ _) hs0 ((norm_nonneg _).trans (hB t))) ?_
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hs0).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (4 * M) fun l _ => ?_).trans (by simp)
  rw [Real.norm_eq_abs, abs_mul, abs_coeff hr]
  by_cases hl : 3 * r ≤ circleDist t (a l)
  · rw [(hM (a l) t).2 hl, abs_zero, mul_zero, zero_mul]
    positivity
  · have h4 : scaleAt P r t ≤ 4 * r := by linarith [scaleAt_le_of_mem (hP l) r t]
    calc r * |deriv (deriv (bump r (a l))) t| * scaleAt P r t
        ≤ r * |deriv (deriv (bump r (a l))) t| * (4 * r) := by gcongr
      _ = 4 * (|deriv (deriv (bump r (a l))) t| * r ^ 2) := by ring
      _ ≤ 4 * M := by linarith [(hM (a l) t).1]

variable {D δ : ℝ}

/-- Near the first parameter of a double point only its bump counts. -/
theorem exists_pushCurve_near (hr : 0 < r) (hsum : 3 * r + δ ≤ D)
    (hD : ∀ j l, j ≠ l → D ≤ circleDist (a j) (a l)) {j : Fin k} {t : ℝ}
    (ht : circleDist t (a j) ≤ δ) :
    ∃ w : ℝ, |w| = r * bump r (a j) t ∧ pushCurve κ e a 1 r σ t = κ t + w • e := by
  refine ⟨(if σ j then 1 else -1) * (1 * r) * bump r (a j) t,
    by rw [abs_mul, abs_coeff hr, abs_bump], ?_⟩
  rw [pushCurve, Finset.sum_eq_single j (fun l _ hl => ?_)
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [bump_eq_zero_of_le hr, mul_zero]
  have h1 := hD j l hl.symm
  have h2 := circleDist_triangle (a j) t (a l)
  rw [circleDist_comm (a j) t] at h2
  linarith

/-- Near the second parameter of a double point the curve is not pushed. -/
theorem pushCurve_eq_self (hr : 0 < r) (hsum : 3 * r + δ ≤ D)
    (hD : ∀ j l, D ≤ circleDist (b j) (a l)) {j : Fin k} {t : ℝ} (ht : circleDist t (b j) ≤ δ) :
    pushCurve κ e a 1 r σ t = κ t := by
  rw [pushCurve, Finset.sum_eq_zero fun l _ => ?_, zero_smul, add_zero]
  rw [bump_eq_zero_of_le hr, mul_zero]
  have h1 := hD j l
  have h2 := circleDist_triangle (b j) t (a l)
  rw [circleDist_comm (b j) t] at h2
  linarith

/-- **The scales of two parameters near a double point** are bounded by the distance of their
pushed points. -/
theorem pair_le (hr : 0 < r) (hsum : 3 * r + δ ≤ D)
    (hDa : ∀ j l, j ≠ l → D ≤ circleDist (a j) (a l))
    (hDb : ∀ j l, D ≤ circleDist (b j) (a l)) {c : ℝ} (hc : 0 < c)
    (hnear : ∀ (j : Fin k) (u v w : ℝ), circleDist u (a j) ≤ δ → circleDist v (b j) ≤ δ →
      c * (circleDist u (a j) + circleDist v (b j) + |w|) ≤ ‖κ u + w • e - κ v‖)
    {j : Fin k} {u v : ℝ} (hu : circleDist u (a j) ≤ δ) (hv : circleDist v (b j) ≤ δ) :
    2 * r + circleDist u (a j) + circleDist v (b j) ≤
      (3 + 2 / Real.smoothTransition (1 / 2)) / c *
        ‖pushCurve κ e a 1 r σ u - pushCurve κ e a 1 r σ v‖ := by
  obtain ⟨w, hw, hpu⟩ := exists_pushCurve_near (κ := κ) (e := e) (σ := σ) hr hsum hDa hu
  rw [hpu, pushCurve_eq_self hr hsum hDb hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hnear j u v w hu hv) ?_)
  swap
  · have := Real.smoothTransition.nonneg (1 / 2)
    positivity
  set s₀ := Real.smoothTransition (1 / 2)
  have hs₀ : 0 < s₀ := Real.smoothTransition.pos_of_pos (by norm_num)
  have h1 := circleDist_nonneg u (a j)
  have h2 := circleDist_nonneg v (b j)
  rw [div_mul_eq_mul_div, mul_comm c, ← mul_assoc, mul_div_assoc, div_self hc.ne', mul_one]
  have hrad : r ≤ circleDist u (a j) + |w| / s₀ := by
    rcases le_total (circleDist u (a j)) r with h' | h'
    · refine le_add_of_nonneg_of_le h1 ?_
      rw [le_div_iff₀ hs₀, hw]
      exact mul_le_mul_of_nonneg_left (smoothTransition_half_le_bump hr h') hr.le
    · exact h'.trans (le_add_of_nonneg_right (by positivity))
  have e1 : (3 + 2 / s₀) * (circleDist u (a j) + circleDist v (b j) + |w|) =
      3 * (circleDist u (a j) + circleDist v (b j) + |w|) +
        2 / s₀ * (circleDist u (a j) + circleDist v (b j)) + 2 * (|w| / s₀) := by
    ring
  rw [e1]
  nlinarith [abs_nonneg w, mul_nonneg (div_nonneg two_pos.le hs₀.le) (add_nonneg h1 h2)]

/-- **The uniform bounds of the pushed curves.** -/
theorem curveBounds_pushCurve (hκ : IsSingCurve κ a b) (he : ‖e‖ = 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {η B M C c c' ρ : ℝ} (hη : 0 < η) (hηπ : η ≤ Real.pi) (hM0 : 0 ≤ M)
    (hB : ∀ t, ‖κ t‖ ≤ B ∧ ‖deriv κ t‖ ≤ B ∧ ‖deriv (deriv κ) t‖ ≤ B)
    (hM : ∀ q t, |deriv (bump r q) t| * r ≤ M ∧ |deriv (deriv (bump r q)) t| * r ^ 2 ≤ M ∧
      (3 * r ≤ circleDist t q → deriv (deriv (bump r q)) t = 0))
    (hc : 0 < c) (hshort : ∀ u v w : ℝ, circleDist u v ≤ η →
      c * circleDist u v ≤ ‖κ u - κ v + w • e‖)
    (hpair : ∀ j u v, circleDist u (a j) ≤ δ → circleDist v (b j) ≤ δ →
      2 * r + circleDist u (a j) + circleDist v (b j) ≤
        c' * ‖pushCurve κ e a 1 r σ u - pushCurve κ e a 1 r σ v‖)
    (hlong : ∀ u v : ℝ, η ≤ circleDist u v →
      (∀ j, (δ ≤ circleDist u (a j) ∨ δ ≤ circleDist v (b j)) ∧
        (δ ≤ circleDist v (a j) ∨ δ ≤ circleDist u (b j))) → ρ ≤ ‖κ u - κ v‖)
    (hρ : 0 < ρ) (hkr : 2 * k * r ≤ ρ / 2)
    (hC : 1 ≤ C ∧ B + k ≤ C ∧ B + k * M ≤ C ∧ B * (1 + Real.pi) + k * (4 * M) ≤ C ∧ c⁻¹ ≤ C ∧
      c' ≤ C ∧ Real.pi / (ρ / 2) ≤ C) :
    CurveBounds (pushCurve κ e a 1 r σ) (centres a b) r η C := by
  obtain ⟨hC1, hCB, hCspeed, hCcurv, hCc, hCpair, hCρ⟩ := hC
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have hpa : ∀ j, a j ∈ centres a b := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ j))
  have hpb : ∀ j, b j ∈ centres a b := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j))
  have hchord : ∀ u v, circleDist u v ≤ η →
      circleDist u v ≤ C * ‖pushCurve κ e a 1 r σ u - pushCurve κ e a 1 r σ v‖ := by
    intro u v huv
    obtain ⟨w, hw⟩ := exists_pushCurve_sub κ e a r σ u v
    rw [hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hCc (norm_nonneg _))
    rw [le_inv_mul_iff₀ hc]
    exact hshort u v w huv
  refine
    { smooth := hκ.1.add ((ContDiff.sum fun l _ => contDiff_const.mul
        (Vassiliev.Pushoff.contDiff_bump r (a l))).smul contDiff_const)
      periodic := fun t => ?_
      r_pos := hr
      r_le := hr1
      eta_pos := hη
      eta_le := hηπ
      one_le := hC1
      bounded := fun t => ?_
      speed := fun t => (norm_deriv_pushCurve_le hκ.1 he hr (fun t => (hB t).2.1)
        (fun q t => (hM q t).1) t).trans hCspeed
      curvature := fun t => (norm_deriv_deriv_pushCurve_le hκ.1 he hr (fun t => (hB t).2.2) hM0
        (fun q t => (hM q t).2) hpa t).trans (le_trans ?_ hCcurv)
      short := hchord
      long := fun u v => ?_ }
  · simp only [pushCurve, hκ.periodic t]
    congr 2
    refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
    simpa using Vassiliev.Pushoff.bump_add_int_mul r (a l) t 1
  · have h1 := norm_le_norm_add_norm_sub' (pushCurve κ e a 1 r σ t) (κ t)
    have h2 : (k : ℝ) * r ≤ k := mul_le_of_le_one_right (Nat.cast_nonneg k) hr1
    linarith [norm_pushCurve_sub_le (κ := κ) (a := a) (σ := σ) he hr t, (hB t).1]
  · have := mul_le_mul_of_nonneg_left (show r + Real.pi ≤ 1 + Real.pi by linarith) hB0
    linarith
  · by_cases hclose : circleDist u v ≤ η
    · exact (min_le_left _ _).trans (hchord u v hclose)
    by_cases hj : ∀ j, (δ ≤ circleDist u (a j) ∨ δ ≤ circleDist v (b j)) ∧
        (δ ≤ circleDist v (a j) ∨ δ ≤ circleDist u (b j))
    · refine (min_le_left _ _).trans ((circleDist_le_pi u v).trans ?_)
      have h1 := hlong u v (not_le.1 hclose).le hj
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hCρ (norm_nonneg _))
      rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hρ)]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have h2 := norm_pushCurve_sub_le (κ := κ) (a := a) (σ := σ) he hr u
      have h3 := norm_pushCurve_sub_le (κ := κ) (a := a) (σ := σ) he hr v
      have h4 := norm_sub_le_norm_sub_add_norm_sub (κ u) (pushCurve κ e a 1 r σ u) (κ v)
      have h5 := norm_sub_le_norm_sub_add_norm_sub (pushCurve κ e a 1 r σ u)
        (pushCurve κ e a 1 r σ v) (κ v)
      rw [norm_sub_rev (κ u) (pushCurve κ e a 1 r σ u)] at h4
      linarith
    refine (min_le_right _ _).trans ?_
    simp only [not_forall, not_and_or, not_or, not_le] at hj
    obtain ⟨j, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := hj
    · have h1 := (hpair j u v hu.le hv.le).trans
        (mul_le_mul_of_nonneg_right hCpair (norm_nonneg _))
      linarith [scaleAt_le_of_mem (hpa j) r u, scaleAt_le_of_mem (hpb j) r v]
    · have h1 := (hpair j v u hv.le hu.le).trans
        (mul_le_mul_of_nonneg_right hCpair (norm_nonneg _))
      rw [norm_sub_rev] at h1
      linarith [scaleAt_le_of_mem (hpa j) r v, scaleAt_le_of_mem (hpb j) r u]

/-- **The bounds at the double points.** -/
theorem centreBounds_pushCurve (hκ : IsSingCurve κ a b) (he : ‖e‖ = 1) (hr : 0 < r) (hδ : 0 < δ)
    (hsum : 3 * r + δ ≤ D) (hDb : ∀ j l, D ≤ circleDist (b j) (a l))
    {η B C c c' ρ : ℝ} (hB : ∀ t, ‖κ t‖ ≤ B)
    (hapart : ∀ i j, i ≠ j → η ≤ ‖κ (a i) - κ (a j)‖)
    (hnear : ∀ (j : Fin k) (u v w : ℝ), circleDist u (a j) ≤ δ → circleDist v (b j) ≤ δ →
      c * (circleDist u (a j) + circleDist v (b j) + |w|) ≤ ‖κ u + w • e - κ v‖)
    (hc : 0 < c)
    (hpair : ∀ j u v, circleDist u (a j) ≤ δ → circleDist v (b j) ≤ δ →
      2 * r + circleDist u (a j) + circleDist v (b j) ≤
        c' * ‖pushCurve κ e a 1 r σ u - pushCurve κ e a 1 r σ v‖)
    (hcentre : ∀ j t, δ ≤ circleDist t (a j) → δ ≤ circleDist t (b j) →
      ρ ≤ ‖κ t - κ (a j)‖)
    (hρ : 0 < ρ) (hkr : k * r ≤ ρ / 2)
    (hC : 1 ≤ C ∧ B ≤ C ∧ c⁻¹ ≤ C ∧ c' ≤ C ∧ Real.pi / (ρ / 2) ≤ C) :
    CentreBounds (pushCurve κ e a 1 r σ) (centres a b) (fun j => κ (a j)) r η C := by
  obtain ⟨hC1, hCB, hCc, hCpair, hCρ⟩ := hC
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨fun j => (hB _).trans hCB, hapart, fun j t => ?_⟩
  have hpa : a j ∈ centres a b :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ j))
  have hpb : b j ∈ centres a b :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j))
  have hab : κ (a j) = κ (b j) :=
    (hκ.2.2.1 _ _).2 (Or.inr ⟨j, Or.inl ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩)
  have hself : circleDist (b j) (b j) ≤ δ := (circleDist_self _).le.trans hδ.le
  have hrC : r ≤ C * r := le_mul_of_one_le_left hr.le hC1
  rw [mul_add]
  rcases le_total (circleDist t (a j)) δ with ht | hta
  · have h1 := (hpair j t (b j) ht hself).trans
      (mul_le_mul_of_nonneg_right hCpair (norm_nonneg _))
    rw [pushCurve_eq_self hr hsum hDb hself, circleDist_self, add_zero, ← hab] at h1
    linarith [scaleAt_le_of_mem hpa r t]
  rcases le_total (circleDist t (b j)) δ with ht | htb
  · have h1 := hnear j (a j) t 0 ((circleDist_self _).le.trans hδ.le) ht
    rw [circleDist_self, zero_smul, add_zero, abs_zero, zero_add, add_zero, norm_sub_rev] at h1
    rw [pushCurve_eq_self hr hsum hDb ht]
    have h2 : circleDist t (b j) ≤ C * ‖κ t - κ (a j)‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hCc (norm_nonneg _))
      rwa [le_inv_mul_iff₀ hc]
    linarith [scaleAt_le_of_mem hpb r t]
  · have h1 := hcentre j t hta htb
    have h2 := norm_pushCurve_sub_le (κ := κ) (a := a) (σ := σ) he hr t
    have h3 := norm_sub_le_norm_sub_add_norm_sub (κ t) (pushCurve κ e a 1 r σ t) (κ (a j))
    rw [norm_sub_rev (κ t) (pushCurve κ e a 1 r σ t)] at h3
    have h4 : Real.pi ≤ C * (ρ / 2) := (div_le_iff₀ (half_pos hρ)).1 hCρ
    have h5 := mul_le_mul_of_nonneg_left
      (show ρ / 2 ≤ ‖pushCurve κ e a 1 r σ t - κ (a j)‖ by linarith) hC0
    linarith [scaleAt_le (centres a b) r t]

/-- **The resolutions are isotopic to the pushed curves.** -/
theorem exists_resolution (K : MarkedSingularLink 𝓘(ℝ, Space) Space 1 k)
    (he : IsRegularDir (K 0) (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) e)
    {δ₀ : ℝ} (hwin : ∀ ζ : Fin k → ℝ → ℝ,
      (∀ l t, ζ l t ≠ 0 → ∃ m : ℤ, |t - (K.branch l true).2 - m * (2 * Real.pi)| < δ₀) →
      (∀ l j, j ≠ l → ζ l (K.branch j true).2 = 0) ∧ (∀ l j, ζ l (K.branch j false).2 = 0) ∧
      ∀ (l : Fin k) (s t r : ℝ), r ≠ 0 → K 0 s - K 0 t = r • e → ζ l s = 0 ∧ ζ l t = 0)
    (hr : 0 < r) (hrδ : 3 * r ≤ δ₀) :
    ∃ T : (Fin k → Bool) → Link 𝓘(ℝ, Space) Space 1, K.IsPositiveResolution T ∧
      ∀ ε, ∃ L : Link 𝓘(ℝ, Space) Space 1, (T ε).IsotopicB L ∧
        L 0 = pushCurve (K 0) e (fun j => (K.branch j true).2) 1 r fun j =>
          decide (ε j = decide (0 < tripleProduct (deriv (K 0) (K.branch j true).2)
            (deriv (K 0) (K.branch j false).2) e)) := by
  set ζ : Fin k → ℝ → ℝ := fun l => bump r (K.branch l true).2 with hζ
  obtain ⟨z4, z5, z6⟩ := hwin ζ fun l t h => by
    obtain ⟨m, hm⟩ := Vassiliev.Pushoff.exists_abs_lt_of_bump_ne_zero hr h
    exact ⟨m, hm.trans_le (by linarith)⟩
  have z1 : ∀ l, ContDiff ℝ ∞ (ζ l) := fun l => Vassiliev.Pushoff.contDiff_bump _ _
  have z2 : ∀ l t, ζ l (t + 2 * Real.pi) = ζ l t := fun l t => by
    simpa using Vassiliev.Pushoff.bump_add_int_mul r (K.branch l true).2 t 1
  have z3 : ∀ l, ζ l (K.branch l true).2 = 1 := fun l => Vassiliev.Pushoff.bump_center _ _
  have hG := Vassiliev.isUnfolding_add_height K he z1 z2 z3 z4 z5 z6
  set tp : Fin k → ℝ := fun j =>
    tripleProduct (deriv (K 0) (K.branch j true).2) (deriv (K 0) (K.branch j false).2) e
  have htp0 : ∀ j, tp j ≠ 0 := fun j =>
    Vassiliev.tripleProduct_ne_zero_of_linearIndependent (he.2.1 j)
  set σ₀ : Fin k → Bool := fun j => decide (tp j < 0) with hσ₀
  have hGc := hG.isCurveUnfolding.comp_negCoords σ₀
  have hF := MarkedSingularLink.isUnfolding_of_isCurveUnfolding hGc
  have hpos := hGc.wallTriple_pos fun j => by
    have hw := Vassiliev.wallTriple_comp_negCoords
      (fun u (_ : Fin 1) t => K 0 t + (∑ l, u l * ζ l t) • e) K.branch σ₀ j 0
    rw [Vassiliev.negCoords_zero, Vassiliev.wallTriple_add_height_zero K e z3 z4 z5 j] at hw
    refine lt_of_lt_of_eq ?_ hw.symm
    show 0 < (if σ₀ j = true then (-1 : ℝ) else 1) * tp j
    rcases lt_or_gt_of_ne (htp0 j) with hj | hj
    · rw [if_pos (by simp [hσ₀, hj])]
      linarith
    · rw [if_neg (by simp [hσ₀, hj.le])]
      linarith
  have hu : ∀ ε : Fin k → Bool, ∀ j, (if ε j then 1 * r else -(1 * r)) ≠ 0 := fun ε j => by
    split_ifs <;> simp [hr.ne']
  refine ⟨fun ε => hF.link (fun j => if ε j then 1 else -1)
    (MarkedSingularLink.IsUnfolding.corner_ne_zero ε), ⟨_, hF, fun u j hu' => ?_,
      fun ε i t => rfl⟩, fun ε => ⟨hF.link _ (hu ε), hF.isotopic_link _ _ fun j => ?_,
        funext fun t => ?_⟩⟩
  · exact lt_of_lt_of_eq (hpos u j hu') (MarkedSingularLink.wallTriple_eq_velocity
      (fun u (_ : Fin 1) t => K 0 t + (∑ l, Vassiliev.negCoords σ₀ u l * ζ l t) • e) K.branch j u)
  · split_ifs <;> simpa using hr
  · rw [MarkedSingularLink.IsUnfolding.link_apply]
    show K 0 t + (∑ l, Vassiliev.negCoords σ₀ _ l * ζ l t) • e = _
    unfold pushCurve
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    show (if σ₀ l then -(if ε l then 1 * r else -(1 * r))
      else if ε l then 1 * r else -(1 * r)) =
        (if decide (ε l = decide (0 < tp l)) then (1 : ℝ) else -1) * (1 * r)
    rcases lt_or_gt_of_ne (htp0 l) with hl | hl
    · cases ε l <;> simp [hσ₀, hl, hl.le]
    · cases ε l <;> simp [hσ₀, hl, hl.le]

/-- A small positive number with finitely many upper bounds. -/
theorem exists_pos_mul_le {ι : Type*} [Finite ι] (c L : ι → ℝ) (hL : ∀ i, 0 < L i) :
    ∃ x : ℝ, 0 < x ∧ ∀ i, c i * x ≤ L i :=
  (((eventually_all.2 fun i =>
    (nhdsWithin_le_nhds (((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero _)).eventually (eventually_le_nhds (hL i))) :
        ∀ᶠ x in 𝓝[>] (0 : ℝ), c i * x ≤ L i)).and self_mem_nhdsWithin).exists).imp
    fun _ h => ⟨h.2, h.1⟩

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le {ι : Type*} [Finite ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i) :
    ∃ x : ℝ, 0 < x ∧ ∀ i, x ≤ L i := by
  obtain ⟨x, hx, h⟩ := exists_pos_mul_le (fun _ => 1) L hL
  exact ⟨x, hx, fun i => by simpa using h i⟩

end Model

open Model

variable {k : ℕ}

/-- **The model resolutions of a singular knot.** -/
theorem exists_model (K : MarkedSingularLink 𝓘(ℝ, Space) Space 1 k) :
    ∃ (e : Space) (μ η C r₀ : ℝ), 0 < μ ∧ 0 < r₀ ∧ ‖e‖ = 1 ∧
      (∀ j, LinearIndependent ℝ
        ![deriv (K 0) (K.branch j true).2, deriv (K 0) (K.branch j false).2, e]) ∧
      ∀ r ∈ Ioo 0 r₀,
        (∀ σ : Fin k → Bool,
          CurveBounds (pushCurve (K 0) e (fun j => (K.branch j true).2) μ r σ)
            (centres (fun j => (K.branch j true).2) fun j => (K.branch j false).2) r η C ∧
          CentreBounds (pushCurve (K 0) e (fun j => (K.branch j true).2) μ r σ)
            (centres (fun j => (K.branch j true).2) fun j => (K.branch j false).2)
            (fun j => K 0 (K.branch j true).2) r η C ∧
          ∀ j, ∀ t ∈ window r (K.branch j true).2,
            ‖pushCurve (K 0) e (fun j => (K.branch j true).2) μ r σ t - K 0 (K.branch j true).2‖ ≤
              C * r) ∧
        (Pairwise fun i j =>
          Disjoint (window r (K.branch i true).2) (window r (K.branch j true).2)) ∧
        (∀ i j, (K.branch i false).2 ∉ window r (K.branch j true).2) ∧
        ∃ T : (Fin k → Bool) → Link 𝓘(ℝ, Space) Space 1, K.IsPositiveResolution T ∧
          ∀ ε, ∃ L : Link 𝓘(ℝ, Space) Space 1, (T ε).IsotopicB L ∧
            L 0 = pushCurve (K 0) e (fun j => (K.branch j true).2) μ r fun j =>
              decide (ε j = decide (0 < tripleProduct (deriv (K 0) (K.branch j true).2)
                (deriv (K 0) (K.branch j false).2) e)) := by
  set a : Fin k → ℝ := fun j => (K.branch j true).2 with ha
  set b : Fin k → ℝ := fun j => (K.branch j false).2 with hb
  have hκ : IsSingCurve (K 0) a b := Vassiliev.isSingCurve_singularLink K
  have hab : IsChordParams a b := Vassiliev.isChordParams_branch K
  obtain ⟨e, he1, he⟩ := Vassiliev.exists_isRegularDir hκ
  obtain ⟨δ₀, hδ₀, hwin⟩ := Vassiliev.exists_window_off_crossings hκ hab he
  obtain ⟨M, hM0, hM⟩ := exists_bound_bump
  obtain ⟨B, hB0, hB⟩ := exists_bound_curve hκ.1 hκ.periodic
  obtain ⟨η₁, c₁, hη₁, hc₁, hshort⟩ := exists_short hκ.1 hκ.periodic he1 he.1
  obtain ⟨c₂, hc₂, hnear⟩ := exists_near hκ he.2.1
  -- the distance of the parameters of the double points
  obtain ⟨D, hD, hDsep⟩ := Vassiliev.Pushoff.exists_pos_separation
    (fun x : Fin k × Bool => K.branch x.1 x.2)
    fun x y h => Prod.ext (K.branch_injective x.1 x.2 y.1 y.2 h).1
      (K.branch_injective x.1 x.2 y.1 y.2 h).2
  have hsep : ∀ x y : Fin k × Bool, x ≠ y →
      D ≤ circleDist (K.branch x.1 x.2).2 (K.branch y.1 y.2).2 := fun x y h => by
    obtain ⟨m, hm⟩ := exists_eq_circleDist (K.branch x.1 x.2).2 (K.branch y.1 y.2).2
    exact hm ▸ hDsep x y h (Subsingleton.elim _ _) m
  have hDa : ∀ j l, j ≠ l → D ≤ circleDist (a j) (a l) := fun j l h =>
    hsep (j, true) (l, true) (by simp [h])
  have hDb : ∀ j l, D ≤ circleDist (b j) (a l) := fun j l => hsep (j, false) (l, true) (by simp)
  obtain ⟨δ, hδ, hnear', hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ (j : Fin k) (u v w : ℝ),
      circleDist u (a j) ≤ δ → circleDist v (b j) ≤ δ →
        c₂ * (circleDist u (a j) + circleDist v (b j) + |w|) ≤ ‖K 0 u + w • e - K 0 v‖) ∧
      δ < D / 2 := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < D / 2 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hD))
    exact (h1.and (hnear.and h2)).exists
  -- the radius of short chords and the distance of the double points
  obtain ⟨η₂, hη₂, hapart⟩ := exists_pos_le (ι := {p : Fin k × Fin k // p.1 ≠ p.2})
    (L := fun p => ‖K 0 (a p.1.1) - K 0 (a p.1.2)‖) fun p =>
      norm_pos_iff.2 <| sub_ne_zero.2 fun h => by
      rcases (hκ.2.2.1 _ _).1 h with hs | ⟨l, ⟨-, hs⟩ | ⟨hs, -⟩⟩
      · exact p.2 (hab.1 _ _ hs)
      · exact hab.2.2 _ l hs
      · exact hab.2.2 _ l hs
  set η := min Real.pi (min η₁ η₂) with hη_def
  have hη : 0 < η := lt_min Real.pi_pos (lt_min hη₁ hη₂)
  obtain ⟨ρ, hρ, hlong⟩ := exists_apart hκ hη hδ
  obtain ⟨ρ', hρ', hcentre⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ∀ j t, δ ≤ circleDist t (a j) →
      δ ≤ circleDist t (b j) → ρ' ≤ ‖K 0 t - K 0 (a j)‖ := by
    choose f hf hf' using fun j => exists_apart_centre hκ hab hδ j
    obtain ⟨x, hx, hxf⟩ := exists_pos_le hf
    exact ⟨x, hx, fun j t h1 h2 => (hxf j).trans (hf' j t h1 h2)⟩
  set c' := (3 + 2 / Real.smoothTransition (1 / 2)) / c₂
  obtain ⟨C, hC⟩ := Finset.exists_le ({1, B, B + k, B + k * M,
    B * (1 + Real.pi) + k * (4 * M), c₁⁻¹, c₂⁻¹, c', Real.pi / (ρ / 2), Real.pi / (ρ' / 2),
    3 * B + k} : Finset ℝ)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at hC
  obtain ⟨hC1, hCB, hCk, hCs, hCc, hCc₁, hCc₂, hCp, hCρ, hCρ', hCw⟩ := hC
  obtain ⟨r₀, hr₀, hle⟩ := exists_pos_mul_le ![1, 3, 6, 3, 2 * k, (k : ℝ)]
    ![1, D / 2, D / 2, δ₀, ρ / 2, ρ' / 2] (by
      intro i
      fin_cases i <;> simp [hρ, hρ', hδ₀, hD])
  refine ⟨e, 1, η, C, r₀, one_pos, hr₀, he1, he.2.1, fun r hr => ?_⟩
  obtain ⟨hr0, hrlt⟩ := hr
  have hl : ∀ x L : ℝ, 0 ≤ x → x * r₀ ≤ L → x * r ≤ L := fun x L hx h =>
    (mul_le_mul_of_nonneg_left hrlt.le hx).trans h
  have hr1 : r ≤ 1 := by simpa using hl 1 1 zero_le_one (by simpa using hle 0)
  have hsum : 3 * r + δ ≤ D := by
    have := hl 3 (D / 2) (by norm_num) (by simpa using hle 1)
    linarith
  have h6 : 6 * r ≤ D / 2 := hl 6 (D / 2) (by norm_num) (by simpa using hle 2)
  refine ⟨fun σ => ?_, fun i j hij => ?_, fun i j => ?_,
    exists_resolution K he hwin hr0 (hl 3 δ₀ (by norm_num) (by simpa using hle 3))⟩
  · have hpair := fun j u v (hu : circleDist u (a j) ≤ δ) (hv : circleDist v (b j) ≤ δ) =>
      pair_le (σ := σ) hr0 hsum hDa hDb hc₂ hnear' hu hv
    refine ⟨curveBounds_pushCurve hκ he1 hr0 hr1 hη (min_le_left _ _) hM0 hB
      (fun q t => hM r q t hr0) hc₁
      (fun u v w h => hshort u v w (h.trans ((min_le_right _ _).trans (min_le_left _ _))))
      hpair hlong hρ (hl _ _ (by positivity) (by simpa using hle 4))
      ⟨hC1, hCk, hCs, hCc, hCc₁, hCp, hCρ⟩,
      centreBounds_pushCurve hκ he1 hr0 hδ hsum hDb (fun t => (hB t).1)
        (fun i j h => ((min_le_right _ _).trans (min_le_right _ _)).trans (hapart ⟨(i, j), h⟩))
        hnear' hc₂ hpair hcentre hρ' (hl _ _ (Nat.cast_nonneg k) (by simpa using hle 5))
        ⟨hC1, hCB, hCc₂, hCp, hCρ'⟩, fun j t ht => ?_⟩
    have ht' : circleDist t (a j) ≤ 3 * r := ht
    obtain ⟨m, hm⟩ := exists_eq_circleDist t (a j)
    have h1 := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := K 0)
      (fun x _ => hκ.1.differentiable (by simp) x)
      (fun x _ => (hB x).2.1) (mem_univ (a j + m * (2 * Real.pi))) (mem_univ t)
    rw [periodic_apply_add_turns hκ.periodic, Real.norm_eq_abs, ← sub_sub, ← hm] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (pushCurve (K 0) e a 1 r σ t) (K 0 t)
      (K 0 (a j))
    have h3 := norm_pushCurve_sub_le (κ := K 0) (a := a) (σ := σ) he1 hr0 t
    have h4 := mul_le_mul_of_nonneg_left ht' hB0
    have h5 := mul_le_mul_of_nonneg_right hCw hr0.le
    linarith
  · refine Set.disjoint_left.2 fun t hi hj => ?_
    have hi' : circleDist t (a i) ≤ 3 * r := hi
    have hj' : circleDist t (a j) ≤ 3 * r := hj
    have h2 := circleDist_triangle (a i) t (a j)
    rw [circleDist_comm (a i) t] at h2
    linarith [hDa i j hij]
  · intro h
    have h' : circleDist (b i) (a j) ≤ 3 * r := h
    linarith [hDb i j]

end Jacobi.Universality
