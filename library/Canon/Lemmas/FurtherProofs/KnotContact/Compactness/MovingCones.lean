/-
The cones of converging knots converge with their tangent spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence

/-!
# Converging conical Lagrangians

When knots and points converge the cones over their conormals and fibres converge with their
tangent spaces, and the form `p dq` is small on them, uniformly.

## Main definition

* `KnotContact.Compactness.ConeTendsto`: this convergence near a sequence of points.

## Main result

* `KnotContact.Compactness.coneTendsto_union`: the cones of a knot and a point.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact.Compactness

/-- Near the points `x n` the sets `L n` converge to `L₀` near `x₀` with their tangent spaces, and
the form `p dq` is small on them. -/
structure ConeTendsto (L : ℕ → Set Phase) (x : ℕ → Phase) (L₀ : Set Phase) (x₀ : Phase) :
    Prop where
  near : ∀ ε > 0, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ L n, ‖y - x n‖ ≤ r →
    ∃ z ∈ L₀, ‖y - x n - (z - x₀)‖ ≤ ε * ‖y - x n‖
  inner_le : ∃ C r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ y ∈ L n, ‖y - x n‖ ≤ r →
    |⟪y.1 - (x n).1, y.2⟫| ≤ C * ‖y - x n‖ ^ 2

variable {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p : ℕ → Space} {p₀ : Space}

theorem differentiable_iteratedDeriv (K : SpaceKnot) (j : ℕ) :
    Differentiable ℝ (iteratedDeriv j (K 0)) :=
  (K.contDiff 0).differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top j)

/-- The derivatives of converging knots are nearly constant near a parameter. -/
theorem _root_.KnotContact.KnotTendsto.exists_norm_iteratedDeriv_sub_le (hK : KnotTendsto K K₀)
    (j : ℕ) (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ᶠ n in atTop, ∀ σ ∈ closedBall s₀ r,
      ‖iteratedDeriv j (K n 0) σ - iteratedDeriv j (K₀ 0) s₀‖ ≤ ε := by
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((differentiable_iteratedDeriv K₀ j).continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (iteratedDeriv j (K₀ 0) s₀) (half_pos hε)))
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 (hK j) (ε / 2) (half_pos hε)] with n hn σ hσ
  rw [← dist_eq_norm]
  have h1 := dist_triangle (iteratedDeriv j (K n 0) σ) (iteratedDeriv j (K₀ 0) σ)
    (iteratedDeriv j (K₀ 0) s₀)
  have h2 := hn σ
  rw [dist_comm] at h2
  have h3 : dist (iteratedDeriv j (K₀ 0) σ) (iteratedDeriv j (K₀ 0) s₀) < ε / 2 := hr' hσ
  linarith

/-- The derivatives of converging knots are nearly linear near a parameter. -/
theorem _root_.KnotContact.KnotTendsto.exists_norm_sub_le (hK : KnotTendsto K K₀) (j : ℕ) (s₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ᶠ n in atTop, ∀ a ∈ closedBall s₀ r, ∀ b ∈ closedBall s₀ r,
      ‖iteratedDeriv j (K n 0) b - iteratedDeriv j (K n 0) a -
        (b - a) • iteratedDeriv (j + 1) (K₀ 0) s₀‖ ≤ ε * |b - a| := by
  obtain ⟨r, hr, h⟩ := hK.exists_norm_iteratedDeriv_sub_le (j + 1) s₀ hε
  refine ⟨r, hr, h.mono fun n hn a ha b hb => ?_⟩
  set w := iteratedDeriv (j + 1) (K₀ 0) s₀
  have h1 (σ : ℝ) : HasDerivAt (fun σ => iteratedDeriv j (K n 0) σ - σ • w)
      (iteratedDeriv (j + 1) (K n 0) σ - w) σ := by
    have h2 := (differentiable_iteratedDeriv (K n) j σ).hasDerivAt
    rw [← iteratedDeriv_succ] at h2
    exact (h2.sub ((hasDerivAt_id σ).smul_const w)).congr_deriv (by rw [one_smul])
  have h2 := (convex_closedBall s₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun σ _ => (h1 σ).hasDerivWithinAt) (C := ε) hn ha hb
  rw [Real.norm_eq_abs] at h2
  refine (congrArg norm ?_).trans_le h2
  module

/-- Taylor's formula for converging knots. -/
theorem _root_.KnotContact.KnotTendsto.exists_norm_sub_smul_le (hK : KnotTendsto K K₀) (s₀ : ℝ) :
    ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ᶠ n in atTop, ∀ a ∈ closedBall s₀ r, ∀ b ∈ closedBall s₀ r,
      ‖K n 0 b - K n 0 a - (b - a) • deriv (K n 0) b‖ ≤ M * |b - a| ^ 2 := by
  obtain ⟨r, hr, h⟩ := hK.exists_norm_sub_le 1 s₀ one_pos
  set w := iteratedDeriv 2 (K₀ 0) s₀
  refine ⟨‖w‖ + 1, r, by positivity, hr, ?_⟩
  filter_upwards [h] with n hn a ha b hb
  simp only [iteratedDeriv_one] at hn
  have h1 (σ : ℝ) : HasDerivAt (fun σ => K n 0 σ - σ • deriv (K n 0) b)
      (deriv (K n 0) σ - deriv (K n 0) b) σ :=
    ((((K n).contDiff 0).differentiable (by simp) σ).hasDerivAt.sub
      ((hasDerivAt_id σ).smul_const _)).congr_deriv (by rw [one_smul])
  have h2 := ((convex_closedBall s₀ r).inter
    (convex_closedBall b |b - a|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun σ _ => (h1 σ).hasDerivWithinAt) (C := (‖w‖ + 1) * |b - a|) (fun σ hσ => ?_)
        (x := a) (y := b) ⟨ha, ?_⟩ ⟨hb, by simp⟩
  · rw [Real.norm_eq_abs] at h2
    refine (congrArg norm ?_).trans_le (h2.trans_eq (by ring))
    module
  · have h3 := hn b hb σ hσ.1
    have h4 : |σ - b| ≤ |b - a| := hσ.2
    have h5 : ‖(σ - b) • w‖ = |σ - b| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h6 := norm_le_norm_sub_add (deriv (K n 0) σ - deriv (K n 0) b) ((σ - b) • w)
    nlinarith [norm_nonneg w]
  · rw [mem_closedBall, Real.dist_eq, abs_sub_comm]

/-- The parameters of the points of the cones near a point. -/
theorem _root_.KnotContact.KnotTendsto.exists_parameter (hK : KnotTendsto K K₀) (s₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ conormalCone (K n), ‖y.1 - K₀ 0 s₀‖ ≤ r →
      ∃ τ ∈ closedBall s₀ ε, K n 0 τ = y.1 ∧ ⟪y.2, deriv (K n 0) τ⟫ = 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1
    (ContactCurves.ConormalDGA.eventually_small_parameter K₀ s₀ hε)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 (hK 0) (δ / 2) (half_pos hδ)]
    with n hn y ⟨_, σ, hσ, hy⟩ hyr
  simp only [iteratedDeriv_zero] at hn
  obtain ⟨τ, hτ, hτσ⟩ := h ⟨mem_ball.2 (by
    have h1 := dist_triangle (K₀ 0 σ) (K n 0 σ) (K₀ 0 s₀)
    rw [← dist_eq_norm, ← hσ] at hyr
    linarith [hn σ]), σ, rfl⟩
  obtain ⟨-, k, hk⟩ := K₀.injective hτσ
  have e : τ = σ + k * (2 * Real.pi) := by linarith
  have hp : Function.Periodic (deriv (K n 0)) (2 * Real.pi) := fun x => by
    rw [← deriv_comp_add_const, show (fun y => K n 0 (y + 2 * Real.pi)) = K n 0 from
      funext ((K n).periodic 0)]
  refine ⟨τ, hτ.le, ?_, ?_⟩
  · rw [e, ← hσ]
    exact ((K n).periodic 0).int_mul k σ
  · rw [e, show deriv (K n 0) (σ + k * (2 * Real.pi)) = deriv (K n 0) σ from hp.int_mul k σ, hy]

/-- The tangents of converging knots near a parameter. -/
theorem _root_.KnotContact.KnotTendsto.exists_near (hK : KnotTendsto K K₀) (s₀ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) : ∃ r > 0, ∀ᶠ n in atTop, ∀ a ∈ closedBall s₀ r, ∀ b ∈ closedBall s₀ r,
      ‖K n 0 b - K n 0 a - (b - a) • deriv (K₀ 0) s₀‖ ≤ κ * |b - a| ∧
      ‖deriv (K n 0) b - deriv (K n 0) a - (b - a) • iteratedDeriv 2 (K₀ 0) s₀‖ ≤ κ * |b - a| ∧
      ‖deriv (K n 0) b - deriv (K₀ 0) s₀‖ ≤ κ := by
  obtain ⟨r₁, hr₁, h₁⟩ := hK.exists_norm_sub_le 0 s₀ hκ
  obtain ⟨r₂, hr₂, h₂⟩ := hK.exists_norm_sub_le 1 s₀ hκ
  obtain ⟨r₃, hr₃, h₃⟩ := hK.exists_norm_iteratedDeriv_sub_le 1 s₀ hκ
  refine ⟨min r₁ (min r₂ r₃), by positivity, ?_⟩
  filter_upwards [h₁, h₂, h₃] with n h₁ h₂ h₃ a ha b hb
  simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at h₁ h₂ h₃
  simp only [mem_closedBall, le_min_iff] at ha hb
  exact ⟨h₁ a ha.1 b hb.1, h₂ a ha.2.1 b hb.2.1, h₃ b hb.2.2⟩

/-- The covectors normal to a moved curve are nearly normal to the curve. -/
theorem abs_inner_le_of_near {e₀ e f v₀ w A B V : Space} {δ κ : ℝ} (h₀ : ⟪e₀, v₀⟫ = 0)
    (he : ⟪e, A⟫ = 0) (hf : ⟪f, B⟫ = 0) (hAB : ‖B - A - δ • w‖ ≤ κ * |δ|)
    (hV : ‖V - v₀ - δ • w‖ ≤ κ * |δ|) (hVB : ‖V - B‖ ≤ κ) (hee : ‖e₀ - e‖ ≤ κ) (hκ : κ ≤ 1) :
    |⟪f - e + e₀, V⟫| ≤ κ * (‖f - e‖ + (‖w‖ + 1 + 2 * ‖e₀‖) * |δ|) := by
  have h1 : ⟪f - e + e₀, V⟫ = ⟪f - e, V - B⟫ + ⟪e₀ - e, B - A⟫ +
      ⟪e₀, V - v₀ - δ • w - (B - A - δ • w)⟫ := by
    simp only [inner_add_left, inner_sub_left, inner_sub_right, h₀, he, hf]
    ring
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hVB
  have h2 : ‖B - A‖ ≤ (‖w‖ + 1) * |δ| := by
    have h3 := norm_le_norm_sub_add (B - A) (δ • w)
    rw [norm_smul, Real.norm_eq_abs] at h3
    nlinarith [abs_nonneg δ]
  have h3 : |⟪f - e, V - B⟫| ≤ ‖f - e‖ * κ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have h4 : |⟪e₀ - e, B - A⟫| ≤ κ * ((‖w‖ + 1) * |δ|) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have h5 : |⟪e₀, V - v₀ - δ • w - (B - A - δ • w)⟫| ≤ ‖e₀‖ * (κ * |δ| + κ * |δ|) :=
    (abs_real_inner_le_norm _ _).trans
      (by gcongr; exact (norm_sub_le _ _).trans (add_le_add hV hAB))
  rw [h1]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- **The cones over the conormals of converging knots converge.** -/
theorem coneTendsto_conormalCone (hK : KnotTendsto K K₀) {x : ℕ → Phase} {x₀ : Phase}
    (hx₀ : x₀ ∈ conormalCone K₀) (hx : ∀ᶠ n in atTop, x n ∈ conormalCone (K n))
    (hlim : Tendsto x atTop (𝓝 x₀)) :
    ConeTendsto (fun n => conormalCone (K n)) x (conormalCone K₀) x₀ := by
  obtain ⟨he₀, s₀, hs₀, hp₀⟩ := hx₀
  set v₀ := deriv (K₀ 0) s₀ with hv₀
  have hv : 0 < ‖v₀‖ := norm_pos_iff.2 (K₀.deriv_ne_zero 0 s₀)
  have hK₀ : KnotTendsto (fun _ => K₀) K₀ := fun m u hu =>
    .of_forall fun _ _ => refl_mem_uniformity hu
  set ν := 2 / ‖v₀‖ with hν
  have hν0 : 0 < ν := by positivity
  -- the parameters of the points
  have hpar {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ conormalCone (K n),
      ‖y - x n‖ ≤ r → ∃ a ∈ closedBall s₀ ε, ∃ b ∈ closedBall s₀ ε,
        K n 0 a = (x n).1 ∧ ⟪(x n).2, deriv (K n 0) a⟫ = 0 ∧ K n 0 b = y.1 ∧
          ⟪y.2, deriv (K n 0) b⟫ = 0 ∧ |b - a| ≤ ν * ‖y - x n‖ := by
    obtain ⟨r₁, hr₁, h₁⟩ := hK.exists_norm_sub_le 0 s₀ (half_pos hv)
    obtain ⟨r₂, hr₂, h₂⟩ := hK.exists_parameter s₀ (lt_min hε hr₁)
    refine ⟨r₂ / 2, half_pos hr₂, ?_⟩
    filter_upwards [h₁, h₂, hx, hlim.eventually (closedBall_mem_nhds x₀ (half_pos hr₂))]
      with n h₁ h₂ hxn hxr y hy hyr
    simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at h₁
    rw [dist_eq_norm] at hxr
    have h3 : ‖(x n).1 - K₀ 0 s₀‖ ≤ r₂ / 2 := by
      rw [hs₀]
      exact (_root_.norm_fst_le (x n - x₀)).trans hxr
    have h4 : ‖y.1 - (x n).1‖ ≤ ‖y - x n‖ := _root_.norm_fst_le (y - x n)
    obtain ⟨a, ha, ha', ha''⟩ := h₂ _ hxn (by linarith)
    obtain ⟨b, hb, hb', hb''⟩ := h₂ _ hy (by
      linarith [norm_sub_le_norm_sub_add_norm_sub y.1 (x n).1 (K₀ 0 s₀)])
    have hm {ρ : ℝ} (hρ : min ε r₁ ≤ ρ) := closedBall_subset_closedBall (x := s₀) hρ
    refine ⟨a, hm (min_le_left _ _) ha, b, hm (min_le_left _ _) hb, ha', ha'', hb', hb'', ?_⟩
    have h5 := h₁ a (hm (min_le_right _ _) ha) b (hm (min_le_right _ _) hb)
    have h6 := norm_le_norm_add_norm_sub (K n 0 b - K n 0 a) ((b - a) • v₀)
    rw [norm_smul, Real.norm_eq_abs] at h6
    rw [ha', hb'] at h5 h6
    rw [hν, div_mul_eq_mul_div, le_div_iff₀ hv]
    linarith
  constructor
  · intro ε hε
    set w := iteratedDeriv 2 (K₀ 0) s₀
    set D := ‖w‖ + 1 + 2 * ‖x₀.2‖ with hD
    have hD0 : 0 < D := by positivity
    set E := 2 * ν + ν * (1 + D * ν) with hE
    have hE0 : 0 < E := by positivity
    obtain ⟨κ, hκ, hκ1, hκv, hκE⟩ : ∃ κ > 0, κ ≤ 1 ∧ κ ≤ ‖v₀‖ / 2 ∧ κ * E ≤ ε :=
      ⟨min (min 1 (‖v₀‖ / 2)) (ε / E), by positivity,
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (le_div_iff₀ hE0).1 (min_le_right _ _)⟩
    obtain ⟨r₁, hr₁, h₁⟩ := hK.exists_near s₀ (half_pos hκ)
    obtain ⟨r₂, hr₂, h₂⟩ := hK₀.exists_near s₀ (half_pos hκ)
    obtain ⟨-, h₂⟩ := h₂.exists
    obtain ⟨r₃, hr₃, h₃⟩ := hpar (lt_min hr₁ (half_pos hr₂))
    have he : 0 < ‖x₀.2‖ := norm_pos_iff.2 he₀
    refine ⟨min r₃ (‖x₀.2‖ / (2 * (1 + ε))), by positivity, ?_⟩
    filter_upwards [h₁, h₃, hlim.eventually (closedBall_mem_nhds x₀ hκ)] with n h₁ h₃ hxr y hy hyr
    obtain ⟨a, ha, b, hb, ha', ha'', hb', hb'', hab⟩ := h₃ y hy (hyr.trans (min_le_left _ _))
    have hm {a : ℝ} (ha : a ∈ closedBall s₀ (min r₁ (r₂ / 2))) : a ∈ closedBall s₀ r₁ :=
      closedBall_subset_closedBall (min_le_left _ _) ha
    have hδ : s₀ + (b - a) ∈ closedBall s₀ r₂ := by
      have h4 : |a - s₀| ≤ r₂ / 2 := ha.trans (min_le_right _ _)
      have h5 : |b - s₀| ≤ r₂ / 2 := hb.trans (min_le_right _ _)
      rw [mem_closedBall, Real.dist_eq]
      rw [abs_le] at *
      constructor <;> linarith
    obtain ⟨g₁, g₂, g₃⟩ := h₁ a (hm ha) b (hm hb)
    obtain ⟨l₁, l₂, l₃⟩ := h₂ s₀ (mem_closedBall_self hr₂.le) _ hδ
    rw [add_sub_cancel_left] at l₁ l₂
    set δ := b - a
    set V := deriv (K₀ 0) (s₀ + δ)
    have hd : κ / 2 * |δ| ≤ κ * |δ| := by gcongr; linarith
    have hVn : ‖v₀‖ / 2 ≤ ‖V‖ := by
      have h4 := norm_le_norm_add_norm_sub V v₀
      linarith
    have hV0 : 0 < ‖V‖ := by linarith
    set g := y.2 - (x n).2 + x₀.2 with hg
    have hgV : |⟪g, V⟫| ≤ κ * (‖y.2 - (x n).2‖ + D * |δ|) := by
      refine abs_inner_le_of_near hp₀ ha'' hb'' (g₂.trans hd) (l₂.trans hd) ?_ ?_ hκ1
      · have h4 := norm_sub_le_norm_sub_add_norm_sub V v₀ (deriv (K n 0) b)
        rw [norm_sub_rev v₀] at h4
        linarith
      · rw [norm_sub_rev]
        rw [dist_eq_norm] at hxr
        exact (_root_.norm_snd_le (x n - x₀)).trans hxr
    have h4 : ‖y.1 - (x n).1‖ ≤ ‖y - x n‖ := _root_.norm_fst_le (y - x n)
    have h5 : ‖y.2 - (x n).2‖ ≤ ‖y - x n‖ := _root_.norm_snd_le (y - x n)
    set N := ‖y - x n‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    have hE1 : κ * |δ| ≤ ε * N := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hκE hN0)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hab.trans ?_) hκ.le
      gcongr
      have h6 : 0 ≤ ν * (1 + D * ν) := by positivity
      linarith
    have hE2 : ‖(⟪g, V⟫ / ‖V‖ ^ 2) • V‖ ≤ ε * N := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hκE hN0)
      rw [norm_smul, norm_div, norm_pow, norm_norm, Real.norm_eq_abs, sq, ← div_div,
        div_mul_cancel₀ _ hV0.ne']
      calc |⟪g, V⟫| / ‖V‖ ≤ κ * (N + D * (ν * N)) / (‖v₀‖ / 2) := by
            gcongr
            exact hgV.trans (by gcongr)
        _ = κ * (ν * (1 + D * ν)) * N := by rw [hν]; field_simp
        _ ≤ κ * E * N := by gcongr; linarith
    have hz : ‖y - x n - ((K₀ 0 (s₀ + δ), g - (⟪g, V⟫ / ‖V‖ ^ 2) • V) - x₀)‖ ≤ ε * N := by
      refine max_le ?_ ?_
      · have h6 := (norm_sub_le _ _).trans (add_le_add g₁ l₁)
        rw [sub_sub_sub_cancel_right, ha', hb', hs₀, ← add_mul, add_halves] at h6
        exact h6.trans hE1
      · refine (congrArg norm ?_).trans_le hE2
        simp only [Prod.snd_sub, hg]
        abel
    refine ⟨_, ⟨fun h6 => ?_, s₀ + δ, rfl, ?_⟩, hz⟩
    · have h7 := (_root_.norm_snd_le _).trans hz
      have h8 := (le_div_iff₀ (by positivity)).1 (hyr.trans (min_le_right _ _))
      simp only [Prod.snd_sub] at h7 h6
      rw [h6, zero_sub, sub_neg_eq_add] at h7
      have h9 := norm_le_norm_add_norm_sub' x₀.2 (-(y.2 - (x n).2))
      rw [norm_neg, sub_neg_eq_add, add_comm x₀.2] at h9
      linarith
    · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (by positivity), sub_self]
  · obtain ⟨M, r₁, hM, hr₁, h₁⟩ := hK.exists_norm_sub_smul_le s₀
    obtain ⟨r₂, hr₂, h₂⟩ := hpar hr₁
    refine ⟨(‖x₀.2‖ + 2) * M * ν ^ 2, min 1 r₂, by positivity, ?_⟩
    filter_upwards [h₁, h₂, hlim.eventually (closedBall_mem_nhds x₀ one_pos)]
      with n h₁ h₂ hxr y hy hyr
    obtain ⟨a, ha, b, hb, ha', -, hb', hb'', hab⟩ := h₂ y hy (hyr.trans (min_le_right _ _))
    have h3 := h₁ a ha b hb
    rw [ha', hb'] at h3
    have h4 : ⟪y.1 - (x n).1, y.2⟫ = ⟪y.1 - (x n).1 - (b - a) • deriv (K n 0) b, y.2⟫ := by
      rw [inner_sub_left _ ((b - a) • _), real_inner_smul_left,
        real_inner_comm y.2 (deriv (K n 0) b), hb'', mul_zero, sub_zero]
    have h5 : ‖y.2‖ ≤ ‖x₀.2‖ + 2 := by
      rw [dist_eq_norm] at hxr
      have h6 := (_root_.norm_snd_le (y - x n)).trans (hyr.trans (min_le_left _ _))
      have h7 := (_root_.norm_snd_le (x n - x₀)).trans hxr
      have h8 := norm_le_norm_add_norm_sub x₀.2 y.2
      have h9 := norm_sub_le_norm_sub_add_norm_sub y.2 (x n).2 x₀.2
      rw [norm_sub_rev] at h8
      rw [Prod.snd_sub] at h6 h7
      linarith
    rw [h4]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ M * (ν * ‖y - x n‖) ^ 2 * (‖x₀.2‖ + 2) := by gcongr; exact h3.trans (by gcongr)
      _ = _ := by ring

/-- The cones over converging points converge. -/
theorem coneTendsto_fibreCone {x : ℕ → Phase} {x₀ : Phase} (hx₀ : x₀ ∈ fibreCone p₀)
    (hx : ∀ᶠ n in atTop, x n ∈ fibreCone (p n)) :
    ConeTendsto (fun n => fibreCone (p n)) x (fibreCone p₀) x₀ where
  near ε hε := by
    have he : 0 < ‖x₀.2‖ := norm_pos_iff.2 hx₀.2
    refine ⟨‖x₀.2‖ / 2, half_pos he, hx.mono fun n hn y hy hyr =>
      ⟨(p₀, y.2 - (x n).2 + x₀.2), ⟨rfl, fun h => ?_⟩, ?_⟩⟩
    · have h1 := (_root_.norm_snd_le (y - x n)).trans hyr
      rw [Prod.snd_sub, eq_neg_of_add_eq_zero_left h, norm_neg] at h1
      linarith
    · rw [show y - x n - ((p₀, y.2 - (x n).2 + x₀.2) - x₀) = 0 from
        Prod.ext (by simp [hy.1, hn.1, hx₀.1]) (by simp), norm_zero]
      positivity
  inner_le := ⟨0, 1, one_pos, hx.mono fun n hn y hy _ => by simp [hy.1, hn.1]⟩

theorem ConeTendsto.mono {L L' : ℕ → Set Phase} {x : ℕ → Phase} {L₀ L₀' : Set Phase} {x₀ : Phase}
    (h : ConeTendsto L x L₀ x₀) {r : ℝ} (hr : 0 < r)
    (hL : ∀ᶠ n in atTop, ∀ y ∈ L' n, ‖y - x n‖ ≤ r → y ∈ L n) (hL₀ : L₀ ⊆ L₀') :
    ConeTendsto L' x L₀' x₀ where
  near ε hε := by
    obtain ⟨r', hr', h'⟩ := h.near ε hε
    refine ⟨min r r', lt_min hr hr', ?_⟩
    filter_upwards [hL, h'] with n hL h' y hy hyr
    obtain ⟨z, hz, hzy⟩ := h' y (hL y hy (hyr.trans (min_le_left _ _)))
      (hyr.trans (min_le_right _ _))
    exact ⟨z, hL₀ hz, hzy⟩
  inner_le := by
    obtain ⟨C, r', hr', h'⟩ := h.inner_le
    refine ⟨C, min r r', lt_min hr hr', ?_⟩
    filter_upwards [hL, h'] with n hL h' y hy hyr
    exact h' y (hL y hy (hyr.trans (min_le_left _ _))) (hyr.trans (min_le_right _ _))

/-- Converging knots stay away from a point off their limit. -/
theorem _root_.KnotContact.KnotTendsto.exists_lt_norm_sub (hK : KnotTendsto K K₀)
    (hp₀ : ∀ s, K₀ 0 s ≠ p₀) : ∃ r > 0, ∀ᶠ n in atTop, ∀ s, r < ‖K n 0 s - p₀‖ := by
  have h1 : IsCompact (range (K₀ 0)) := Function.Periodic.compact_of_continuous (K₀.periodic 0)
    Real.two_pi_pos.ne' (K₀.contDiff 0).continuous
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 (h1.isClosed.isOpen_compl.mem_nhds
    (show p₀ ∉ range (K₀ 0) from fun ⟨s, hs⟩ => hp₀ s hs))
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 (hK 0) (r / 2) (half_pos hr)] with n hn s
  simp only [iteratedDeriv_zero] at hn
  have h3 : r ≤ dist (K₀ 0 s) p₀ := not_lt.1 fun h => h2 h ⟨s, rfl⟩
  rw [← dist_eq_norm]
  linarith [dist_triangle (K₀ 0 s) (K n 0 s) p₀, hn s]

/-- **The cones over the links of converging knots and points converge.** -/
theorem coneTendsto_union (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (hp₀ : ∀ s, K₀ 0 s ≠ p₀) {x : ℕ → Phase} {x₀ : Phase}
    (hx₀ : x₀ ∈ conormalCone K₀ ∪ fibreCone p₀)
    (hx : ∀ n, x n ∈ conormalCone (K n) ∪ fibreCone (p n)) (hlim : Tendsto x atTop (𝓝 x₀)) :
    ConeTendsto (fun n => conormalCone (K n) ∪ fibreCone (p n)) x
      (conormalCone K₀ ∪ fibreCone p₀) x₀ := by
  have hsub {r : ℝ} {n : ℕ} {y : Phase} (hxr : x n ∈ ball x₀ (r / 2)) (hy : ‖y - x n‖ ≤ r / 2) :
      ‖y.1 - x₀.1‖ < r := by
    rw [mem_ball, dist_eq_norm] at hxr
    refine (_root_.norm_fst_le (y - x₀)).trans_lt ?_
    linarith [norm_sub_le_norm_sub_add_norm_sub y (x n) x₀]
  rcases hx₀ with hx₀ | hx₀
  · obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ᶠ n in atTop, r ≤ ‖p n - x₀.1‖ := by
      obtain ⟨-, s, hs, -⟩ := hx₀
      have h2 : 0 < ‖p₀ - x₀.1‖ := norm_sub_pos_iff.2 fun h => hp₀ s (hs.trans h.symm)
      exact ⟨_, half_pos h2, (hp.sub_const x₀.1).norm.eventually_const_le (half_lt_self h2)⟩
    have h2 : ∀ᶠ n in atTop, ∀ y ∈ conormalCone (K n) ∪ fibreCone (p n), ‖y - x n‖ ≤ r / 2 →
        y ∈ conormalCone (K n) := by
      filter_upwards [h1, hlim.eventually (ball_mem_nhds x₀ (half_pos hr))] with n h1 hxr y hy hyr
      exact hy.resolve_right fun h => h1.not_gt (h.1 ▸ hsub hxr hyr)
    have h3 := h2.mono fun n h => h _ (hx n) (by simpa using (half_pos hr).le)
    exact (coneTendsto_conormalCone hK hx₀ h3 hlim).mono (half_pos hr) h2 subset_union_left
  · obtain ⟨r, hr, h1⟩ := hK.exists_lt_norm_sub hp₀
    have h2 : ∀ᶠ n in atTop, ∀ y ∈ conormalCone (K n) ∪ fibreCone (p n), ‖y - x n‖ ≤ r / 2 →
        y ∈ fibreCone (p n) := by
      filter_upwards [h1, hlim.eventually (ball_mem_nhds x₀ (half_pos hr))] with n h1 hxr y hy hyr
      refine hy.resolve_left fun ⟨_, s, hs, _⟩ => (h1 s).not_gt ?_
      rw [hs, ← hx₀.1]
      exact hsub hxr hyr
    have h3 := h2.mono fun n h => h _ (hx n) (by simpa using (half_pos hr).le)
    exact (coneTendsto_fibreCone hx₀ h3).mono (half_pos hr) h2 subset_union_right

end KnotContact.Compactness
