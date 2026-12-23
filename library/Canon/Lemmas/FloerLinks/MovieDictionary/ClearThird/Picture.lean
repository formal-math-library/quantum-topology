/-
Three strands near a triple point.
-/
import Canon.Lemmas.Diagram.Detour
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Axes
import Canon.Lemmas.Knot.Perturbation

/-!
# Three strands near a triple point

Seen from near by, three branches through one point are three straight lines, and this stays so for
a while when the link moves.

## Main definitions

* `FloerLinks.ClearThird.IsPicture`: near a point a link projects to three nearly straight
  strands.

## Main results

* `FloerLinks.ClearThird.exists_eventually_isPicture`: links near one with a triple point do so.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Diagram (planeDet SameParam vertProj vertProjL)
open Knot (Link)

namespace FloerLinks.ClearThird

variable {n : ℕ}

/-- The first coordinate of the projection of a point of space, from the point `x` on. -/
def Axes.fst (A : Axes) (x : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A.along (vertProj p - x)

/-- The second coordinate of the projection of a point of space, from the point `x` on. -/
def Axes.snd (A : Axes) (x : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A.across (vertProj p - x)

/-- In the coordinates `A` about the point `x` the projection of the link `L` in the box of size `B`
consists of three strands `on b` of slopes within `ε` of `σ b`, which pass the point `x` at a
distance at most `ε`.  The function `χ` of the height is `1` on the first strand and `0` on the two
others. -/
structure IsPicture (A : Axes) (x : EuclideanSpace ℝ (Fin 2)) (σ : Fin 3 → ℝ) (ε B : ℝ)
    (χ : ℝ → ℝ) (on : Fin 3 → Fin n → ℝ → Prop)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop where
  exists_on : ∀ l τ, |A.fst x (L l τ)| ≤ B → |A.snd x (L l τ)| ≤ B → ∃ b, on b l τ
  eq_one : ∀ l τ, on 0 l τ → χ (L l τ 2) = 1
  eq_zero : ∀ b l τ, b ≠ 0 → on b l τ → χ (L l τ 2) = 0
  abs_snd_sub_le : ∀ b l τ, on b l τ →
    |A.snd x (L l τ) - σ b * A.fst x (L l τ)| ≤ ε * (|A.fst x (L l τ)| + 1)
  slope : ∀ b l l' τ τ', on b l τ → on b l' τ' →
    |A.snd x (L l τ) - A.snd x (L l' τ') - σ b * (A.fst x (L l τ) - A.fst x (L l' τ'))| ≤
      ε * |A.fst x (L l τ) - A.fst x (L l' τ')|
  sameParam : ∀ b l l' τ τ', on b l τ → on b l' τ' → A.fst x (L l τ) = A.fst x (L l' τ') →
    SameParam l l' τ τ'
  velocity : ∀ b l τ, on b l τ → A.along (vertProj (deriv (L l) τ)) ≠ 0 ∧
    |A.across (vertProj (deriv (L l) τ)) - σ b * A.along (vertProj (deriv (L l) τ))| ≤
      ε * |A.along (vertProj (deriv (L l) τ))|
  arc : ∀ b l τ, on b l τ → ∃ s t, s ≤ τ ∧ τ ≤ t ∧ t - s < 2 * π ∧ (∀ τ' ∈ Icc s t, on b l τ') ∧
    B < |A.fst x (L l s)| ∧ B < |A.fst x (L l t)|

/-- Vectors close to multiples of one with slope `σ` have slopes close to `σ`. -/
theorem exists_cone (A : Axes) {v : EuclideanSpace ℝ (Fin 2)} {σ ε : ℝ} (hv : A.along v ≠ 0)
    (hσ : A.across v = σ * A.along v) (hε : 0 < ε) :
    ∃ c > 0, ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)), ‖u - t • v‖ ≤ c * |t| →
      |A.across u - σ * A.along u| ≤ ε * |A.along u| ∧
        |A.along v| / 2 * |t| ≤ |A.along u| := by
  let M : ℝ := ‖A.across - σ • A.along‖ + ‖A.along‖ + 1
  have hM₁ : ‖A.across - σ • A.along‖ ≤ M := by
    linarith [norm_nonneg A.along, show M = _ from rfl]
  have hM₂ : ‖A.along‖ ≤ M := by
    linarith [norm_nonneg (A.across - σ • A.along), show M = _ from rfl]
  have hM : 0 < M := by positivity
  have hα : 0 < |A.along v| := abs_pos.2 hv
  refine ⟨min 1 ε * (|A.along v| / (2 * M)), by positivity, fun t u hu => ?_⟩
  have h0 : ∀ f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ‖f‖ ≤ M →
      |f (u - t • v)| ≤ min 1 ε * (|A.along v| / 2 * |t|) := fun f hf => by
    refine (f.le_opNorm _).trans ((mul_le_mul hf hu (norm_nonneg _) hM.le).trans_eq ?_)
    field_simp
  have h1 : |A.along v| / 2 * |t| ≤ |A.along u| := by
    have h2 := h0 A.along hM₂
    have h3 : A.along (t • v) = A.along u - A.along (u - t • v) := by
      rw [map_sub, sub_sub_cancel]
    have h4 : |t| * |A.along v| ≤ |A.along u| + |A.along (u - t • v)| := by
      rw [← abs_mul, ← smul_eq_mul, ← map_smul, h3]
      exact abs_sub _ _
    have h5 : min 1 ε * (|A.along v| / 2 * |t|) ≤ |A.along v| / 2 * |t| :=
      mul_le_of_le_one_left (by positivity) (min_le_left _ _)
    linarith
  refine ⟨?_, h1⟩
  have h2 := h0 (A.across - σ • A.along) hM₁
  have h3 : (A.across - σ • A.along) (u - t • v) = A.across u - σ * A.along u := by
    show A.across (u - t • v) - σ * A.along (u - t • v) = _
    rw [map_sub, map_sub, map_smul, map_smul, hσ, smul_eq_mul, smul_eq_mul]
    ring
  rw [h3] at h2
  exact h2.trans (mul_le_mul (min_le_right _ _) h1 (by positivity) hε.le)

/-- **Three strands.**  Near a link three branches of which pass through one point, pairwise
independent and at different heights, all links of a family have a picture by strands. -/
theorem exists_eventually_isPicture
    {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {κ : Fin 3 → Fin n}
    {τ₀ : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ b, vertProj (F e (κ b) (τ₀ b)) = x)
    (honly : ∀ l τ, vertProj (F e l τ) = x → ∃ b, SameParam (κ b) l (τ₀ b) τ) (A : Axes)
    {σ : Fin 3 → ℝ} (hv : ∀ b, A.along (vertProj (deriv (F e (κ b)) (τ₀ b))) ≠ 0 ∧
      A.across (vertProj (deriv (F e (κ b)) (τ₀ b))) =
        σ b * A.along (vertProj (deriv (F e (κ b)) (τ₀ b)))) {χ : ℝ → ℝ}
    (h₁ : ∀ᶠ z in 𝓝 (F e (κ 0) (τ₀ 0) 2), χ z = 1)
    (h₀ : ∀ b, b ≠ 0 → ∀ᶠ z in 𝓝 (F e (κ b) (τ₀ b) 2), χ z = 0) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ (η : ℝ) (hη : η ≠ 0) (on : Fin 3 → Fin n → ℝ → Prop), 0 < η ∧
      ∀ᶠ u in 𝓝 e, IsPicture (A.scale hη) x σ ε B χ on (F u) := by
  have hpi : (0 : ℝ) < 2 * π := two_pi_pos
  set v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun b => vertProj (deriv (F e (κ b)) (τ₀ b))
  choose c hc hcone using fun b => exists_cone A (hv b).1 (hv b).2 hε
  obtain ⟨α, hα, hα'⟩ := Knot.Perturbation.exists_pos_le_of_finite (fun b => |A.along (v b)|)
    fun b => abs_pos.2 (hv b).1
  -- windows of the parameters in which the velocity is nearly constant
  have hvel : ∀ l, Continuous fun z : ℝ × ℝ => vertProj (deriv (F z.1 l) z.2) := fun l =>
    vertProjL.continuous.comp (Reidemeister.continuous_deriv_curve
      (h := fun p : ℝ × ℝ => F p.1 l p.2) ((hF l).of_le (by simp)))
  have hht : ∀ l, Continuous fun z : ℝ × ℝ => F z.1 l z.2 2 := fun l =>
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hF l).continuous
  have hwin : ∀ b, ∃ w > 0, ∀ u τ, |u - e| < w → |τ - τ₀ b| < w →
      ‖vertProj (deriv (F u (κ b)) τ) - v b‖ < c b ∧ (b = 0 → χ (F u (κ b) τ 2) = 1) ∧
        (b ≠ 0 → χ (F u (κ b) τ 2) = 0) := fun b => by
    obtain ⟨w₁, hw₁, h1⟩ := Diagram.exists_pos_forall_dist_lt_of_continuous (hvel (κ b)) e (τ₀ b)
      (hc b)
    have h2 : ∀ᶠ z in 𝓝 (F e (κ b) (τ₀ b) 2), (b = 0 → χ z = 1) ∧ (b ≠ 0 → χ z = 0) := by
      by_cases hb : b = 0
      · subst hb
        exact h₁.mono fun z hz => ⟨fun _ => hz, fun h => absurd rfl h⟩
      · exact (h₀ b hb).mono fun z hz => ⟨fun h => absurd h hb, fun _ => hz⟩
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h2
    obtain ⟨w₂, hw₂, h3⟩ := Diagram.exists_pos_forall_dist_lt_of_continuous (hht (κ b)) e (τ₀ b) hr
    refine ⟨min w₁ w₂, lt_min hw₁ hw₂, fun u τ hu hτ => ⟨?_, ?_⟩⟩
    · rw [← dist_eq_norm]
      exact h1 u τ (hu.trans_le (min_le_left _ _)) (hτ.trans_le (min_le_left _ _))
    · exact h2 (h3 u τ (hu.trans_le (min_le_right _ _)) (hτ.trans_le (min_le_right _ _)))
  choose w hw hwin using hwin
  obtain ⟨w₀, hw₀, hw₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite w hw
  obtain ⟨θ, hθ, hθw, hθpi⟩ : ∃ θ > 0, θ < w₀ ∧ 2 * θ < 2 * π :=
    ⟨min w₀ π / 2, by positivity, by linarith [min_le_left w₀ π, lt_min hw₀ pi_pos],
      by linarith [min_le_right w₀ π, pi_pos]⟩
  -- the points that project near `x` lie in the windows
  obtain ⟨R, hR, hnear⟩ := Diagram.exists_pos_forall_mem_closedBall_near
    (γ := fun l τ => vertProj (F e l τ))
    (fun l => vertProjL.continuous.comp ((F e).contDiff l).continuous)
    (fun l τ => congrArg vertProj ((F e).periodic l τ)) x κ τ₀ honly hθ
  obtain ⟨η, hη, hη₁, hη₂⟩ : ∃ η > 0, η * ((|B| + 1) * (‖A.e₁‖ + ‖A.e₂‖ + 1)) ≤ R / 2 ∧
      η * (|B| + 1) ≤ α * θ / 8 := by
    refine ⟨min (R / 2 / ((|B| + 1) * (‖A.e₁‖ + ‖A.e₂‖ + 1))) (α * θ / 8 / (|B| + 1)),
      by positivity, ?_, ?_⟩
    · rw [← le_div_iff₀ (by positivity)]
      exact min_le_left _ _
    · rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
  have hη' : η ≠ 0 := hη.ne'
  have hclose : ∀ᶠ u in 𝓝 e, ∀ l τ, dist (vertProj (F u l τ)) (vertProj (F e l τ)) < R / 2 :=
    eventually_all.2 fun l => Reidemeister.eventually_forall_dist_lt two_pi_pos
      (h := fun z : ℝ × ℝ => vertProj (F z.1 l z.2)) (vertProjL.continuous.comp (hF l).continuous)
      (fun u τ => congrArg vertProj ((F u).periodic l τ)) e (half_pos hR)
  have hbase : ∀ᶠ u in 𝓝 e, ∀ b,
      |A.across (vertProj (F u (κ b) (τ₀ b)) - x) -
          σ b * A.along (vertProj (F u (κ b) (τ₀ b)) - x)| <
        ε * η / 2 ∧ |A.along (vertProj (F u (κ b) (τ₀ b)) - x)| < min (η / 2) (α * θ / 8) := by
    refine eventually_all.2 fun b => ?_
    have hy : Continuous fun u => vertProj (F u (κ b) (τ₀ b)) - x :=
      (vertProjL.continuous.comp ((hF (κ b)).continuous.comp
        (continuous_id.prodMk continuous_const))).sub continuous_const
    have h1 : Continuous fun u => A.along (vertProj (F u (κ b) (τ₀ b)) - x) :=
      A.along.continuous.comp hy
    have h2 : Continuous fun u => A.across (vertProj (F u (κ b) (τ₀ b)) - x) :=
      A.across.continuous.comp hy
    refine ((h2.sub (continuous_const.mul h1)).abs.continuousAt.eventually_lt_const ?_).and
      (h1.abs.continuousAt.eventually_lt_const ?_)
    · show |A.across (vertProj (F e (κ b) (τ₀ b)) - x) -
        σ b * A.along (vertProj (F e (κ b) (τ₀ b)) - x)| < ε * η / 2
      rw [hx b, sub_self, map_zero, map_zero, mul_zero, sub_zero, abs_zero]
      positivity
    · show |A.along (vertProj (F e (κ b) (τ₀ b)) - x)| < _
      rw [hx b, sub_self, map_zero, abs_zero]
      positivity
  refine ⟨η, hη', fun b l τ => κ b = l ∧ ∃ z : ℤ, |τ + z * (2 * π) - τ₀ b| ≤ θ, hη, ?_⟩
  filter_upwards [hbase, hclose, Metric.ball_mem_nhds e hw₀] with u hb hcl hu
  have hu' : ∀ b, |u - e| < w b := fun b =>
    (Real.dist_eq u e ▸ Metric.mem_ball.1 hu).trans_le (hw₀' b)
  have hin : ∀ {b τ}, |τ - τ₀ b| ≤ θ → |τ - τ₀ b| < w b := fun {b τ} h =>
    h.trans_lt (hθw.trans_le (hw₀' b))
  have hFz : ∀ l τ (z : ℤ), F u l (τ + z * (2 * π)) = F u l τ := fun l τ z =>
    ((F u).periodic l).int_mul z τ
  have hDz : ∀ l τ (z : ℤ), deriv (F u l) (τ + z * (2 * π)) = deriv (F u l) τ := fun l τ z =>
    (Reidemeister.periodic_deriv ((F u).periodic l)).int_mul z τ
  -- differences on one strand
  have hdiff : ∀ b τ τ', |τ - τ₀ b| ≤ θ → |τ' - τ₀ b| ≤ θ →
      |A.across (vertProj (F u (κ b) τ) - vertProj (F u (κ b) τ')) -
        σ b * A.along (vertProj (F u (κ b) τ) - vertProj (F u (κ b) τ'))| ≤
          ε * |A.along (vertProj (F u (κ b) τ) - vertProj (F u (κ b) τ'))| ∧
        α / 2 * |τ - τ'| ≤ |A.along (vertProj (F u (κ b) τ) - vertProj (F u (κ b) τ'))| :=
    fun b τ τ' hτ hτ' => by
    have hd : Differentiable ℝ (F u (κ b)) := ((F u).contDiff (κ b)).differentiable (by simp)
    have hd' : ∀ τ, HasDerivAt (fun τ => vertProj (F u (κ b) τ) - τ • v b)
        (vertProj (deriv (F u (κ b)) τ) - v b) τ := fun τ => by
      have h1 : HasDerivAt (fun τ : ℝ => τ • v b) ((1 : ℝ) • v b) τ :=
        (hasDerivAt_id τ).smul_const (v b)
      rw [one_smul] at h1
      exact (vertProjL.hasFDerivAt.comp_hasDerivAt τ (hd τ).hasDerivAt).sub h1
    have h1 := (convex_Icc (τ₀ b - θ) (τ₀ b + θ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun τ => vertProj (F u (κ b) τ) - τ • v b) (C := c b) (x := τ') (y := τ)
      (fun y _ => (hd' y).differentiableAt) (fun y hy => by
        rw [(hd' y).deriv]
        refine (hwin b u y (hu' b) (hin ?_)).1.le
        rw [abs_le]
        constructor <;> linarith [hy.1, hy.2])
      (by rw [abs_le] at hτ'; constructor <;> linarith [hτ'.1, hτ'.2])
      (by rw [abs_le] at hτ; constructor <;> linarith [hτ.1, hτ.2])
    have h2 : vertProj (F u (κ b) τ) - τ • v b - (vertProj (F u (κ b) τ') - τ' • v b) =
        vertProj (F u (κ b) τ) - vertProj (F u (κ b) τ') - (τ - τ') • v b := by
      rw [sub_smul]
      abel
    rw [h2, Real.norm_eq_abs] at h1
    obtain ⟨h3, h4⟩ := hcone b (τ - τ') _ h1
    refine ⟨h3, le_trans ?_ h4⟩
    have := hα' b
    gcongr
  have hsub : ∀ (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (p q : EuclideanSpace ℝ (Fin 3)),
      f (vertProj p - vertProj q) = f (vertProj p - x) - f (vertProj q - x) := fun f p q => by
    rw [← map_sub, sub_sub_sub_cancel_right]
  have hsc : ∀ y : ℝ, |η⁻¹ * y| = η⁻¹ * |y| := fun y => by rw [abs_mul, abs_of_pos (inv_pos.2 hη)]
  have hB : η * |B| ≤ α * θ / 8 := by nlinarith [abs_nonneg B]
  refine ⟨fun l τ h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · replace h1 : |η⁻¹ * A.along (vertProj (F u l τ) - x)| ≤ |B| := h1.trans (le_abs_self B)
    replace h2 : |η⁻¹ * A.across (vertProj (F u l τ) - x)| ≤ |B| := h2.trans (le_abs_self B)
    rw [hsc, inv_mul_le_iff₀ hη] at h1 h2
    have h3 : ‖vertProj (F u l τ) - x‖ ≤ R / 2 := by
      refine (A.norm_le _).trans (le_trans ?_ hη₁)
      have a1 := mul_le_mul_of_nonneg_right h1 (norm_nonneg A.e₁)
      have a2 := mul_le_mul_of_nonneg_right h2 (norm_nonneg A.e₂)
      have a3 : η * |B| * ‖A.e₁‖ + η * |B| * ‖A.e₂‖ ≤
          η * ((|B| + 1) * (‖A.e₁‖ + ‖A.e₂‖ + 1)) := by
        have : 0 ≤ η * (‖A.e₁‖ + ‖A.e₂‖ + |B| + 1) := by positivity
        linarith
      linarith
    obtain ⟨b, hb, z, hz⟩ := hnear l τ (by
      rw [Metric.mem_closedBall]
      have h4 := dist_triangle_left (vertProj (F e l τ)) x (vertProj (F u l τ))
      rw [← dist_eq_norm] at h3
      linarith [hcl l τ])
    exact ⟨b, hb, z, hz.le⟩
  · rintro l τ ⟨rfl, z, hz⟩
    rw [← hFz (κ 0) τ z]
    exact (hwin 0 u _ (hu' 0) (hin hz)).2.1 rfl
  · rintro b l τ hb ⟨rfl, z, hz⟩
    rw [← hFz (κ b) τ z]
    exact (hwin b u _ (hu' b) (hin hz)).2.2 hb
  · rintro b l τ ⟨rfl, z, hz⟩
    rw [← hFz (κ b) τ z]
    generalize τ + z * (2 * π) = t at hz
    show |η⁻¹ * A.across (vertProj (F u (κ b) t) - x) -
      σ b * (η⁻¹ * A.along (vertProj (F u (κ b) t) - x))| ≤
        ε * (|η⁻¹ * A.along (vertProj (F u (κ b) t) - x)| + 1)
    obtain ⟨h1, -⟩ := hdiff b t (τ₀ b) hz (by rw [sub_self, abs_zero]; exact hθ.le)
    obtain ⟨h2, h3⟩ := hb b
    rw [hsub A.across, hsub A.along] at h1
    generalize A.across (vertProj (F u (κ b) t) - x) = m at h1 ⊢
    generalize A.along (vertProj (F u (κ b) t) - x) = l at h1 ⊢
    generalize A.across (vertProj (F u (κ b) (τ₀ b)) - x) = m₀ at h1 h2
    generalize A.along (vertProj (F u (κ b) (τ₀ b)) - x) = l₀ at h1 h2 h3
    have h4 : |l₀| < η / 2 := h3.trans_le (min_le_left _ _)
    rw [hsc, mul_left_comm, ← mul_sub, hsc, inv_mul_le_iff₀ hη]
    have h5 : η * (ε * (η⁻¹ * |l| + 1)) = ε * (|l| + η) := by field_simp
    rw [h5]
    have h6 : m - σ b * l = m - m₀ - σ b * (l - l₀) + (m₀ - σ b * l₀) := by ring
    rw [h6]
    have h7 := abs_add_le (m - m₀ - σ b * (l - l₀)) (m₀ - σ b * l₀)
    have h8 : ε * |l - l₀| ≤ ε * (|l| + |l₀|) := mul_le_mul_of_nonneg_left (abs_sub l l₀) hε.le
    nlinarith
  · rintro b l l' τ τ' ⟨rfl, z, hz⟩ ⟨hb', z', hz'⟩
    subst hb'
    rw [← hFz (κ b) τ z, ← hFz (κ b) τ' z']
    generalize τ + z * (2 * π) = t at hz
    generalize τ' + z' * (2 * π) = t' at hz'
    obtain ⟨h1, -⟩ := hdiff b t t' hz hz'
    rw [hsub A.across, hsub A.along] at h1
    show |η⁻¹ * A.across (vertProj (F u (κ b) t) - x) -
        η⁻¹ * A.across (vertProj (F u (κ b) t') - x) -
      σ b * (η⁻¹ * A.along (vertProj (F u (κ b) t) - x) -
        η⁻¹ * A.along (vertProj (F u (κ b) t') - x))| ≤
        ε * |η⁻¹ * A.along (vertProj (F u (κ b) t) - x) -
          η⁻¹ * A.along (vertProj (F u (κ b) t') - x)|
    rw [← mul_sub, ← mul_sub, mul_left_comm, ← mul_sub, hsc, hsc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (inv_pos.2 hη).le
  · rintro b l l' τ τ' ⟨rfl, z, hz⟩ ⟨hb', z', hz'⟩ h
    subst hb'
    rw [← hFz (κ b) τ z, ← hFz (κ b) τ' z'] at h
    obtain ⟨-, h1⟩ := hdiff b _ _ hz hz'
    have h2 : A.along (vertProj (F u (κ b) (τ + z * (2 * π))) - x) =
        A.along (vertProj (F u (κ b) (τ' + z' * (2 * π))) - x) :=
      mul_left_cancel₀ (inv_ne_zero hη') h
    rw [hsub A.along, h2, sub_self, abs_zero] at h1
    have h3 : |τ + z * (2 * π) - (τ' + z' * (2 * π))| ≤ 0 := by
      by_contra! h4
      nlinarith
    have h4 := abs_nonpos_iff.1 h3
    exact ⟨rfl, z' - z, by push_cast; linarith⟩
  · rintro b l τ ⟨rfl, z, hz⟩
    rw [← hDz (κ b) τ z]
    have h1 := (hwin b u _ (hu' b) (hin hz)).1
    obtain ⟨h2, h3⟩ := hcone b 1 (vertProj (deriv (F u (κ b)) (τ + z * (2 * π))))
      (by rw [one_smul, abs_one, mul_one]; exact h1.le)
    generalize vertProj (deriv (F u (κ b)) (τ + z * (2 * π))) = V at h2 h3 ⊢
    have h4 : 0 < |A.along V| := by
      refine lt_of_lt_of_le ?_ h3
      rw [abs_one, mul_one]
      exact half_pos (abs_pos.2 (hv b).1)
    refine ⟨mul_ne_zero (inv_ne_zero hη') (abs_pos.1 h4), ?_⟩
    show |η⁻¹ * A.across V - σ b * (η⁻¹ * A.along V)| ≤ ε * |η⁻¹ * A.along V|
    rw [mul_left_comm, ← mul_sub, hsc, hsc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 hη).le
  · rintro b l τ ⟨rfl, z, hz⟩
    have hend : ∀ t, |t - τ₀ b| = θ → B < |η⁻¹ * A.along (vertProj (F u (κ b) t) - x)| :=
      fun t ht => by
      obtain ⟨-, h1⟩ := hdiff b t (τ₀ b) ht.le (by rw [sub_self, abs_zero]; exact hθ.le)
      rw [hsub A.along, ht] at h1
      have h2 := (hb b).2.trans_le (min_le_right _ _)
      have h3 := abs_sub (A.along (vertProj (F u (κ b) t) - x))
        (A.along (vertProj (F u (κ b) (τ₀ b)) - x))
      refine (le_abs_self B).trans_lt ?_
      rw [hsc, lt_inv_mul_iff₀ hη]
      have : 0 < α * θ := by positivity
      linarith
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    refine ⟨τ₀ b - θ - z * (2 * π), τ₀ b + θ - z * (2 * π), by linarith, by linarith, by linarith,
      fun τ' hτ' => ⟨rfl, z, ?_⟩, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [hτ'.1, hτ'.2]
    · rw [← hFz (κ b) _ z]
      exact hend _ (by rw [sub_add_cancel, sub_sub_cancel_left, abs_neg, abs_of_pos hθ])
    · rw [← hFz (κ b) _ z]
      exact hend _ (by rw [sub_add_cancel, add_sub_cancel_left, abs_of_pos hθ])

end FloerLinks.ClearThird

end
