/-
A shortest bigon has no corners.
-/
import Canon.Lemmas.Geometry.CATZero.BigonMin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A shortest bigon has no corners

A bigon of local geodesics between unit points with least greater speed has equal speeds, and at
either end its two sides continue each other: the directions of the sides near an end have the
products of points at the sum of the angles. Otherwise cutting the corner and continuing gives a
shorter bigon.

## Main results

* `Metric.IsLocalGeodesicOn.exists_tube`: local geodesics near a given one.
* `Metric.RadialStructure.eq_of_min_bigon`: the speeds are equal.
* `Metric.RadialStructure.exists_inner_direction_end`: no corner at the second end.
-/

open Set Filter Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- A local geodesic run backwards. -/
theorem IsLocalGeodesicOn.reverse {γ : ℝ → X} {v : ℝ} (h : IsLocalGeodesicOn γ v (Icc 0 1)) :
    IsLocalGeodesicOn (fun s => γ (1 - s)) v (Icc 0 1) := by
  simpa [← sub_eq_add_neg] using h.comp_affine (p := 1) (q := -1) (J := Icc 0 1) fun s hs =>
    show (1 : ℝ) + -1 * s ∈ Icc 0 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Local geodesics from one point near a given one have distances below their chord and speeds
differing by at most the distance of the other ends. -/
theorem IsLocalGeodesicOn.exists_tube [ProperSpace X] {γ : ℝ → X} {v : ℝ}
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, IsCATZeroSet (ball (γ t) r))
    (hγ : IsLocalGeodesicOn γ v (Icc 0 1)) :
    ∃ ρ > 0, ∀ c₁ c₂ v₁ v₂, IsLocalGeodesicOn c₁ v₁ (Icc 0 1) →
      IsLocalGeodesicOn c₂ v₂ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, dist (c₁ t) (γ t) ≤ ρ) →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (c₂ t) (γ t) ≤ ρ) → c₁ 0 = c₂ 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (c₁ t) (c₂ t) ≤ t * dist (c₁ 1) (c₂ 1)) ∧
        |v₁ - v₂| ≤ dist (c₁ 1) (c₂ 1) := by
  obtain ⟨ρ, hρ, hball⟩ := exists_uniform_isCATZeroSet (forall_mem_image.2 hloc)
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn)
  refine ⟨ρ / 2, half_pos hρ, fun c₁ c₂ v₁ v₂ h₁ h₂ n₁ n₂ h0 => ?_⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, dist (c₁ t) (c₂ t) ≤ t * dist (c₁ 1) (c₂ 1) := fun t ht => by
    refine (h₁.dist_le_chord h₂ (fun τ hτ => ⟨closedBall (γ τ) ρ,
      hball _ (mem_image_of_mem _ (Ioo_subset_Icc_self hτ)), ?_⟩) ht).trans ?_
    · have hlim := tendsto_iff_dist_tendsto_zero.1
        (hγ.continuousOn.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
      filter_upwards [hlim.eventually (ge_mem_nhds (half_pos hρ)), Icc_mem_nhds hτ.1 hτ.2]
        with σ hσ hσI
      exact ⟨mem_closedBall.2 (by linarith [dist_triangle (c₁ σ) (γ σ) (γ τ), n₁ σ hσI]),
        mem_closedBall.2 (by linarith [dist_triangle (c₂ σ) (γ σ) (γ τ), n₂ σ hσI])⟩
    · rw [h0, dist_self, mul_zero, zero_add]
  refine ⟨key, ?_⟩
  obtain ⟨δ₁, hδ₁, e₁⟩ := h₁ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨δ₂, hδ₂, e₂⟩ := h₂ 0 (left_mem_Icc.2 zero_le_one)
  set t := min (min δ₁ δ₂) 1 / 2
  have ht : 0 < t := half_pos (lt_min (lt_min hδ₁ hδ₂) one_pos)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, by simp only [t]; linarith [min_le_right (min δ₁ δ₂) 1]⟩
  have hmem : ∀ δ, t < δ → t ∈ ball (0 : ℝ) δ := fun δ h => by
    rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  have hlt : t < min δ₁ δ₂ :=
    (half_lt_self (lt_min (lt_min hδ₁ hδ₂) one_pos)).trans_le (min_le_left _ _)
  have f₁ := e₁ 0 ⟨left_mem_Icc.2 zero_le_one, mem_ball_self hδ₁⟩ t
    ⟨htI, hmem _ (hlt.trans_le (min_le_left _ _))⟩
  have f₂ := e₂ 0 ⟨left_mem_Icc.2 zero_le_one, mem_ball_self hδ₂⟩ t
    ⟨htI, hmem _ (hlt.trans_le (min_le_right _ _))⟩
  rw [zero_sub, abs_neg, abs_of_pos ht] at f₁ f₂
  rw [h0] at f₁
  have := (abs_dist_sub_le (c₁ t) (c₂ t) (c₂ 0)).trans (key t htI)
  rw [dist_comm (c₁ t), dist_comm (c₂ t), f₁, f₂, ← sub_mul, abs_mul, abs_of_pos ht,
    mul_comm] at this
  exact le_of_mul_le_mul_left this ht

namespace RadialStructure

variable (R : RadialStructure X) {θ : ℝ}

/-- At the ends the directions are the ends. -/
theorem direction_zero_self (γ : ℝ → X) (hθ : 0 < θ) (hθ' : θ < Real.pi) :
    R.direction γ θ 0 = γ 0 ∧ R.direction γ θ θ = γ 1 := by
  have := (Real.sin_pos_of_pos_of_lt_pi hθ hθ').ne'
  constructor <;> simp [direction, angleFactor, angleTime, this, R.scale_one]

/-- The directions of the reversed curve are those at the complementary angles. -/
theorem direction_reverse (γ : ℝ → X) (hθ : 0 < θ) (hθ' : θ < Real.pi) {φ : ℝ}
    (hφ : φ ∈ Icc 0 θ) :
    R.direction (fun s => γ (1 - s)) θ φ = R.direction γ θ (θ - φ) := by
  obtain ⟨hf, -, -, -⟩ := angleFactor_mul_angleTime hφ hθ hθ'
  have hne : Real.sin φ + Real.sin (θ - φ) ≠ 0 := fun h => hf.ne' (by
    rw [angleFactor, h, zero_div])
  simp only [direction, angleFactor, angleTime, sub_sub_cancel]
  rw [one_sub_div hne, add_sub_cancel_left, add_comm (Real.sin (θ - φ))]

/-- **Parts of a local geodesic scaled to nearly unit ends stay near it.** -/
theorem exists_arc_near (hG : HasGeodesics X) {γ : ℝ → X} (hθ : 0 < θ) (hθ' : θ < Real.pi)
    (hγ : IsLocalGeodesicOn γ √(2 - 2 * Real.cos θ) (Icc 0 1))
    (h0 : dist R.origin (γ 0) = 1) (h1 : dist R.origin (γ 1) = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, η ≤ θ ∧ ∀ φ ∈ Icc (θ - η) θ, ∀ l, |l - 1| ≤ η → ∃ π : ℝ → X,
      IsLocalGeodesicOn π √(1 + l ^ 2 - 2 * l * Real.cos φ) (Icc 0 1) ∧ π 0 = γ 0 ∧
        π 1 = R.scale l (R.direction γ θ φ) ∧ ∀ τ ∈ Icc (0 : ℝ) 1, dist (π τ) (γ τ) ≤ ε := by
  set v := √(2 - 2 * Real.cos θ)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = 2 - 2 * Real.cos θ := Real.sq_sqrt (by linarith [Real.cos_le_one θ])
  set κ := min (1 / 2) (ε / (1 + 6 * v))
  have hκ : 0 < κ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hc₁ : ContinuousAt (fun p : ℝ × ℝ => p.2 * angleFactor θ p.1) (θ, 1) := by
    unfold angleFactor
    fun_prop
  have hc₂ : ContinuousAt (fun p : ℝ × ℝ => angleTime θ p.1) (θ, 1) := by
    unfold angleTime
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using (Real.sin_pos_of_pos_of_lt_pi hθ hθ').ne'
  obtain ⟨η₁, hη₁, k₁⟩ := Metric.continuousAt_iff.1 hc₁ κ hκ
  obtain ⟨η₂, hη₂, k₂⟩ := Metric.continuousAt_iff.1 hc₂ κ hκ
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ hθ').ne'
  have hone : (1 : ℝ) * angleFactor θ θ = 1 ∧ angleTime θ θ = 1 := by
    simp [angleFactor, angleTime, hsin]
  refine ⟨min (min η₁ η₂ / 2) (min θ (1 / 2)), lt_min (half_pos (lt_min hη₁ hη₂))
    (lt_min hθ (by norm_num)), (min_le_right _ _).trans (min_le_left _ _),
    fun φ hφ l hl => ?_⟩
  have hle₁ := min_le_left (min η₁ η₂ / 2) (min θ (1 / 2))
  have hle₂ := (min_le_right (min η₁ η₂ / 2) (min θ (1 / 2))).trans (min_le_left _ _)
  have hle₃ := (min_le_right (min η₁ η₂ / 2) (min θ (1 / 2))).trans (min_le_right _ _)
  have hφ0 : φ ∈ Icc 0 θ := ⟨by linarith [hφ.1], hφ.2⟩
  have hnear : dist (φ, l) (θ, (1 : ℝ)) < min η₁ η₂ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    have := half_lt_self (lt_min hη₁ hη₂)
    exact ⟨by rw [abs_lt]; constructor <;> linarith [hφ.1, hφ.2], by linarith⟩
  have m₁ := k₁ (hnear.trans_le (min_le_left _ _))
  have m₂ := k₂ (hnear.trans_le (min_le_right _ _))
  rw [Real.dist_eq, hone.1] at m₁
  rw [Real.dist_eq, hone.2] at m₂
  obtain ⟨hF, hT, u₁, u₂⟩ := angleFactor_mul_angleTime hφ0 hθ hθ'
  set T := angleTime θ φ
  set μ := l * angleFactor θ φ
  have hl0 : 0 < l := by linarith [(abs_le.1 hl).1]
  have hμ : 0 < μ := mul_pos hl0 hF
  have hκh : κ ≤ 1 / 2 := min_le_left _ _
  have hgeo : IsLocalGeodesicOn (fun s => γ (T * s)) (v * T) (Icc 0 1) := by
    have h : MapsTo (fun s => 0 + T * s) (Icc (0 : ℝ) 1) (Icc 0 1) := fun s hs =>
      ⟨by nlinarith [hs.1, hT.1], by nlinarith [hs.1, hs.2, hT.1, hT.2]⟩
    simpa [abs_of_nonneg hT.1] using hγ.comp_affine h
  obtain ⟨hπ, hπ0, hπ1⟩ := isLocalGeodesicOn_rescale (R := R) hG hgeo one_pos hμ
  simp only [mul_zero, mul_one, R.scale_one] at hπ0 hπ1
  refine ⟨_, ?_, hπ0, ?_, fun τ hτ => ?_⟩
  · have hb : dist R.origin (γ T) ^ 2 = 1 - T * (1 - T) * v ^ 2 := by
      rw [R.sq_norm_localGeodesic hv hγ hT, h0, h1]
      ring
    have hpoly : angleFactor θ φ * (1 - T) + angleFactor θ φ * T * Real.cos θ = Real.cos φ := by
      rw [u₁, u₂, Real.sin_sub]
      field_simp
      ring
    have hdir : angleFactor θ φ ^ 2 * (1 - T * (1 - T) * v ^ 2) = 1 := by
      rw [← hb, ← mul_pow, ← R.dist_origin_scale hF.le,
        show R.scale _ (γ T) = R.direction γ θ φ from rfl,
        (R.inner_direction hG hθ hθ' hγ h0 h1).1 φ hφ0, one_pow]
    convert hπ using 1
    simp only [rescaleSpeed, mul_zero, mul_one, h0, hb, one_pow, one_mul]
    congr 1
    simp only [μ]
    rw [hv2] at hdir ⊢
    linear_combination (-(l ^ 2)) * hdir + (-2 * l) * hpoly.symm +
      (-(l * angleFactor θ φ * T ^ 2)) * hv2
  · rw [hπ1, direction, R.scale_mul hl0.le hF.le]
  · set E := (1 - τ) * 1 + τ * μ
    have hE : |E - 1| ≤ κ := by
      rw [show E - 1 = τ * (μ - 1) by simp only [E]; ring, abs_mul, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans m₁.le
    have hE0 : 1 / 2 ≤ E := by linarith [(abs_le.1 hE).1]
    set s := τ * μ / E
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (mul_nonneg hτ.1 hμ.le) (by linarith),
      (div_le_one (by linarith)).2 (by simp only [E]; linarith [hτ.2])⟩
    have hTsI : T * s ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hT.1 hsI.1, (mul_le_of_le_one_left hsI.1 hT.2).trans hsI.2⟩
    have hs : |T * s - τ| ≤ 6 * κ := by
      have hμT : |μ * T - E| ≤ 3 * κ := by
        have a : |μ * T - 1| ≤ 2 * κ := by
          rw [show μ * T - 1 = (μ - 1) * T + (T - 1) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hT.1]
          linarith [mul_le_of_le_one_right (abs_nonneg (μ - 1)) hT.2]
        have := abs_sub_le (μ * T) 1 E
        rw [abs_sub_comm 1 E] at this
        linarith
      rw [show T * s - τ = τ * ((μ * T - E) / E) by simp only [s]; field_simp, abs_mul, abs_div,
        abs_of_nonneg hτ.1, abs_of_pos (show 0 < E by linarith)]
      refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (by linarith)) hτ.2).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hp := (le_sq_dist_origin hγ h0 h1 hTsI).2
    have d₁ : dist (R.scale E (γ (T * s))) (γ (T * s)) ≤ κ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero hκ.le ?_
      have e := R.sq_dist_scale hG (show 0 ≤ E by linarith) zero_le_one (γ (T * s)) (γ (T * s))
      rw [R.scale_one, inner, dist_self] at e
      rw [e, ← sq_abs κ, abs_of_pos hκ]
      calc _ = |E - 1| ^ 2 * dist R.origin (γ (T * s)) ^ 2 := by rw [sq_abs]; ring
        _ ≤ κ ^ 2 * 1 ^ 2 := by gcongr
        _ = κ ^ 2 := by ring
    have d₂ := (hγ.dist_le hTsI hτ).trans (mul_le_mul_of_nonneg_left hs hv)
    have hκε : κ * (1 + 6 * v) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    show dist (R.scale E (γ (T * s))) (γ τ) ≤ ε
    linarith [dist_triangle (R.scale E (γ (T * s))) (γ (T * s)) (γ τ)]

/-- **A corner can be cut.** -/
theorem exists_shorter_near [ProperSpace X] (hG : HasGeodesics X) {γ : ℝ → X} (hθ : 0 < θ)
    (hθ' : θ < Real.pi) (hγ : IsLocalGeodesicOn γ √(2 - 2 * Real.cos θ) (Icc 0 1))
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, IsCATZeroSet (ball (γ t) r))
    (h0 : dist R.origin (γ 0) = 1) (h1 : dist R.origin (γ 1) = 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ ψ ∈ Ico 0 ε, ∀ z, dist R.origin z = 1 →
      R.inner (R.direction γ θ (θ - ε)) z = Real.cos ψ →
        ∃ d u, IsLocalGeodesicOn d u (Icc 0 1) ∧ u < √(2 - 2 * Real.cos θ) ∧ d 0 = γ 0 ∧
          d 1 = z ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist (d t) (γ t) ≤ κ := by
  obtain ⟨ρ, hρ, htube⟩ := hγ.exists_tube hloc
  obtain ⟨η₀, hη₀, hnear⟩ := hγ.exists_near hloc
  set κ' := min (min ρ η₀) κ
  have hκ' : 0 < κ' := lt_min (lt_min hρ hη₀) hκ
  obtain ⟨η, hη, hηθ, harc⟩ := R.exists_arc_near hG hθ hθ' hγ h0 h1 hκ'
  have hc : ContinuousAt
      (fun p : ℝ × ℝ => Real.sin (p.1 + p.2) / (Real.sin p.1 + Real.sin p.2)) (θ, 0) := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using (Real.sin_pos_of_pos_of_lt_pi hθ hθ').ne'
  obtain ⟨η', hη', hlam⟩ := Metric.continuousAt_iff.1 hc η hη
  obtain ⟨δ, hδ, hend⟩ :=
    (R.inner_direction hG hθ hθ' hγ h0 h1).2 θ (right_mem_Icc.2 hθ.le)
  refine ⟨min (min η η') (min δ (κ' / 2)), lt_min (lt_min hη hη') (lt_min hδ (half_pos hκ')),
    fun ε hε ψ hψ z hz hqz => ?_⟩
  have hlt := hε.2
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hεη, hεη'⟩, hεδ, hεκ⟩ := hlt
  set A := θ - ε
  have hA : A ∈ Icc (θ - η) θ := ⟨by simp only [A]; linarith, by simp only [A]; linarith [hε.1]⟩
  have hA0 : 0 < A := by simp only [A]; linarith
  set l := Real.sin (A + ψ) / (Real.sin A + Real.sin ψ)
  have hl : |l - 1| ≤ η := by
    have h := hlam (show dist (A, ψ) (θ, 0) < η' by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
        show A - θ = -ε by simp only [A]; ring, abs_neg, abs_of_pos hε.1, sub_zero,
        abs_of_nonneg hψ.1]
      exact ⟨hεη', by linarith [hψ.2]⟩)
    rw [Real.dist_eq, add_zero, Real.sin_zero, add_zero,
      div_self (Real.sin_pos_of_pos_of_lt_pi hθ hθ').ne'] at h
    exact h.le
  have hAψ : A + ψ < θ := by simp only [A]; linarith [hψ.2]
  have hl0 : 0 ≤ l := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith))
    (add_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hA0.le (by linarith [hψ.1]))
      (Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith)))
  obtain ⟨π, hπ, hπ0, hπ1, hπn⟩ := harc A hA l hl
  obtain ⟨l₁, l₂, hl₁, hl₂, e₁, e₂, e₃⟩ := exists_collinear hA0 hψ.1 (hAψ.trans hθ')
  have hθI : θ - ε ∈ Icc 0 θ := ⟨hA0.le, hA.2⟩
  have hq := (R.inner_direction hG hθ hθ' hγ h0 h1).1 A hθI
  -- the new end is near the old one
  have hzy : dist z (γ 1) ≤ 2 * ε := by
    have b : ∀ {p q : X} {φ : ℝ}, dist R.origin p = 1 → dist R.origin q = 1 → |φ| ≤ ε →
        R.inner p q = Real.cos φ → dist p q ≤ ε := fun {p q φ} hp hq hφ h => by
      refine le_of_pow_le_pow_left₀ two_ne_zero hε.1.le ?_
      rw [R.sq_dist_eq, hp, hq, h]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := φ), sq_abs φ,
        pow_le_pow_left₀ (abs_nonneg φ) hφ 2]
    have a₁ := b hq hz (show |ψ| ≤ ε by rw [abs_of_nonneg hψ.1]; exact hψ.2.le) hqz
    have a₂ := b hq h1 (φ := A - θ)
      (by rw [show A - θ = -ε by simp only [A]; ring, abs_neg, abs_of_pos hε.1]) (by
        have := hend A ⟨hθI, by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;>
          simp only [A] <;> linarith [hε.1]⟩ θ ⟨right_mem_Icc.2 hθ.le, mem_ball_self hδ⟩
        rwa [(R.direction_zero_self γ hθ hθ').2] at this)
    linarith [dist_triangle_left z (γ 1) (R.direction γ θ A)]
  have hκρ : κ' ≤ ρ ∧ κ' ≤ η₀ ∧ κ' ≤ κ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨d, u, hd, hd0, hd1, hdn⟩ := hnear (γ 0) z (by rw [dist_self]; exact hη₀.le)
    (by linarith)
  have hdn' : ∀ t ∈ Icc (0 : ℝ) 1, dist (d t) (γ t) ≤ κ' := fun t ht =>
    (hdn t ht).trans (max_le (by rw [dist_self]; exact hκ'.le) (by linarith))
  refine ⟨d, u, hd, ?_, hd0, hd1, fun t ht => (hdn' t ht).trans hκρ.2.2⟩
  have hu := (htube d π u _ hd hπ (fun t ht => (hdn' t ht).trans hκρ.1)
    (fun t ht => (hπn t ht).trans hκρ.1) (hd0.trans hπ0.symm)).2
  have hdist : dist (d 1) (π 1) = l₂ := by
    refine (sq_eq_sq₀ dist_nonneg hl₂).1 ?_
    rw [hd1, hπ1, dist_comm, ← e₂, ← hqz]
    conv_lhs => rw [← R.scale_one z, R.sq_dist_scale hG hl0 zero_le_one, hq, hz]
    ring
  have hsq : √(1 + l ^ 2 - 2 * l * Real.cos A) = l₁ := by
    rw [e₁, Real.sqrt_sq hl₁]
  rw [hdist, hsq] at hu
  have hsum : l₁ + l₂ < √(2 - 2 * Real.cos θ) := by
    rw [← Real.sqrt_sq (add_nonneg hl₁ hl₂), e₃]
    refine Real.sqrt_lt_sqrt (by linarith [Real.cos_le_one (A + ψ)]) ?_
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hψ.1] : 0 ≤ A + ψ) hθ'.le hAψ]
  linarith [(abs_le.1 hu).2]

variable {R} {c c' : ℝ → X} {w w' : ℝ}

/-- A side of a bigon of speed below `2` keeps away from the origin. -/
theorem IsBigon.pos_dist_origin (hb : R.IsBigon c c' w w') (hw : w < 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < dist R.origin (c t) := by
  have h := (le_sq_dist_origin hb.geodesic hb.start_norm hb.end_norm ht).1
  have := hb.geodesic.speed_nonneg zero_lt_one
  rcases (dist_nonneg (x := R.origin) (y := c t)).eq_or_lt with e | e
  · rw [← e] at h
    nlinarith
  · exact e

/-- The angle subtended by a positive speed less than `2`. -/
theorem exists_angle {v : ℝ} (hv : 0 < v) (hv' : v < 2) :
    ∃ φ, 0 < φ ∧ φ < Real.pi ∧ v = √(2 - 2 * Real.cos φ) := by
  have hsq : v ^ 2 < 4 := by nlinarith
  have hpos : 0 < v ^ 2 := pow_pos hv 2
  refine ⟨Real.arccos (1 - v ^ 2 / 2), Real.arccos_pos.2 (by linarith),
    lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_, ?_⟩
  · linarith [Real.arccos_eq_pi.1 h]
  · rw [Real.cos_arccos (by linarith) (by linarith),
      show 2 - 2 * (1 - v ^ 2 / 2) = v ^ 2 by ring, Real.sqrt_sq hv.le]

variable [ProperSpace X]

/-- **The speeds of a shortest bigon are equal.** -/
theorem eq_of_min_bigon (hG : HasGeodesics X)
    (hloc : ∀ y, 0 < dist R.origin y → ∃ r > 0, IsCATZeroSet (ball y r))
    (hb : R.IsBigon c c' w w') (hw : w < 2) (hw' : w' < 2)
    (hmin : ∀ d d' u u', R.IsBigon d d' u u' → max w w' ≤ max u u') : w = w' := by
  wlog hle : w ≤ w' generalizing c c' w w'
  · exact (this hb.symm hw' hw (fun d d' u u' h => max_comm w w' ▸ hmin d d' u u' h)
      (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : w < w' := lt_of_le_of_ne hle hne
  obtain ⟨θ, hθ, hθ', hv⟩ := exists_angle ((hb.geodesic.speed_nonneg zero_lt_one).trans_lt hlt) hw'
  obtain ⟨t₀, ht₀, hne₀⟩ := hb.ne
  have hlocc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, IsCATZeroSet (ball (c t) r) := fun t ht =>
    hloc _ (hb.pos_dist_origin hw ht)
  obtain ⟨ρ, hρ, htube⟩ := hb.geodesic.exists_tube hlocc
  obtain ⟨η₀, hη₀, hnear⟩ := hb.geodesic.exists_near hlocc
  set κ := min (min ρ η₀) (min (dist (c t₀) (c' t₀) / 3) ((w' - w) / 2))
  have hκ : 0 < κ :=
    lt_min (lt_min hρ hη₀) (lt_min (by linarith) (by linarith))
  have hκ' : κ ≤ ρ ∧ κ ≤ η₀ ∧ κ ≤ dist (c t₀) (c' t₀) / 3 ∧ κ ≤ (w' - w) / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hg := hb.geodesic'
  rw [hv] at hg
  have n0 : dist R.origin (c' 0) = 1 := hb.start_eq ▸ hb.start_norm
  have n1 : dist R.origin (c' 1) = 1 := hb.end_eq ▸ hb.end_norm
  obtain ⟨η, hη, hηθ, harc⟩ := R.exists_arc_near hG hθ hθ' hg n0 n1 hκ
  obtain ⟨π, hπ, hπ0, hπ1, hπn⟩ := harc (θ - η) (left_mem_Icc.2 (by linarith)) 1 (by
    rw [sub_self, abs_zero]; exact hη.le)
  rw [R.scale_one] at hπ1
  have hz : dist R.origin (π 1) = 1 :=
    hπ1 ▸ (R.inner_direction hG hθ hθ' hg n0 n1).1 _ ⟨by linarith, by linarith⟩
  have hzy : dist (π 1) (c 1) ≤ κ := hb.end_eq ▸ hπn 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨d, u, hd, hd0, hd1, hdn⟩ := hnear (c 0) (π 1) (by rw [dist_self]; exact hη₀.le)
    (hzy.trans hκ'.2.1)
  have hdn' : ∀ t ∈ Icc (0 : ℝ) 1, dist (d t) (c t) ≤ κ := fun t ht =>
    (hdn t ht).trans (max_le (by rw [dist_self]; exact hκ.le) hzy)
  have hu := (htube d c u w hd hb.geodesic (fun t ht => (hdn' t ht).trans hκ'.1)
    (fun t _ => by rw [dist_self]; exact hρ.le) hd0).2
  rw [hd1] at hu
  have hπv : √(1 + (1 : ℝ) ^ 2 - 2 * 1 * Real.cos (θ - η)) < w' := by
    rw [hv]
    refine Real.sqrt_lt_sqrt (by linarith [Real.cos_le_one (θ - η)]) ?_
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ θ - η) hθ'.le
      (by linarith : θ - η < θ)]
  have hbig := hmin d π u _ ⟨hd, hπ, by rw [hd0, hπ0, hb.start_eq], by rw [hd1],
    hd0 ▸ hb.start_norm, hd1 ▸ hz, t₀, ht₀, by
      linarith [dist_triangle4 (c t₀) (d t₀) (π t₀) (c' t₀), hdn' t₀ ht₀, hπn t₀ ht₀,
        dist_comm (d t₀) (c t₀)]⟩
  rw [max_eq_right hle] at hbig
  exact not_lt.2 hbig (max_lt (by linarith [(abs_le.1 hu).2]) hπv)

variable (hG : HasGeodesics X) (hθ : 0 < θ) (hθ' : θ < Real.pi)
  (hloc : ∀ y, 0 < dist R.origin y → ∃ r > 0, IsCATZeroSet (ball y r))
  (hb : R.IsBigon c c' √(2 - 2 * Real.cos θ) √(2 - 2 * Real.cos θ))
  (hmin : ∀ d d' u u', R.IsBigon d d' u u' → √(2 - 2 * Real.cos θ) ≤ max u u')
include hG hθ hθ' hloc hb hmin

/-- **No corner at the second end of a shortest bigon.** -/
theorem exists_inner_direction_end : ∃ ε₀ > 0, ε₀ ≤ θ ∧ ∀ a ∈ Ioo 0 ε₀, ∀ b ∈ Ioo 0 ε₀,
    R.inner (R.direction c θ (θ - a)) (R.direction c' θ (θ - b)) = Real.cos (a + b) := by
  set v := √(2 - 2 * Real.cos θ)
  have hv : v < 2 := by
    rw [Real.sqrt_lt' two_pos]
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le le_rfl hθ', Real.cos_pi]
  have hb' := hb.symm
  obtain ⟨t₀, ht₀, hne⟩ := hb.ne
  set κ := dist (c t₀) (c' t₀) / 3
  have hκ : 0 < κ := by positivity
  obtain ⟨e₁, he₁, hcut₁⟩ := R.exists_shorter_near hG hθ hθ' hb.geodesic
    (fun t ht => hloc _ (hb.pos_dist_origin hv ht)) hb.start_norm hb.end_norm hκ
  obtain ⟨e₂, he₂, hcut₂⟩ := R.exists_shorter_near hG hθ hθ' hb.geodesic'
    (fun t ht => hloc _ (hb'.pos_dist_origin hv ht)) hb'.start_norm hb'.end_norm hκ
  obtain ⟨hn, hl⟩ := R.inner_direction hG hθ hθ' hb.geodesic hb.start_norm hb.end_norm
  obtain ⟨hn', hl'⟩ := R.inner_direction hG hθ hθ' hb.geodesic' hb'.start_norm hb'.end_norm
  obtain ⟨δ, hδ, hd⟩ := hl θ (right_mem_Icc.2 hθ.le)
  obtain ⟨δ', hδ', hd'⟩ := hl' θ (right_mem_Icc.2 hθ.le)
  set ε₀ := min (min e₁ e₂) (min (min δ δ') (θ / 4)) with hε₀
  have hε₀θ : ε₀ ≤ θ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₀, lt_min (lt_min he₁ he₂) (lt_min (lt_min hδ hδ') (by linarith)), by linarith, ?_⟩
  have mem : ∀ a ∈ Ico 0 ε₀, θ - a ∈ Icc 0 θ ∩ ball θ δ ∧ θ - a ∈ Icc 0 θ ∩ ball θ δ' :=
    fun a ha => by
      have hI : θ - a ∈ Icc 0 θ := ⟨by linarith [ha.2], by linarith [ha.1]⟩
      have hlt := ha.2
      simp only [hε₀, lt_min_iff] at hlt
      refine ⟨⟨hI, ?_⟩, hI, ?_⟩ <;>
        rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ha.1]
      exacts [hlt.2.1.1, hlt.2.1.2]
  have hsum : ∀ a ∈ Ico 0 ε₀, ∀ b ∈ Ico 0 ε₀, Real.cos (a + b) ≤
      R.inner (R.direction c θ (θ - a)) (R.direction c' θ (θ - b)) := fun a ha b hb₂ => by
    refine R.cos_add_le_inner hG (hn _ (mem a ha).1.1) (p := c 1) hb.end_norm
      (hn' _ (mem b hb₂).1.1) ha.1 hb₂.1 (by linarith [ha.2, hb₂.2]) ?_ ?_
    · have := hd _ (mem a ha).1 θ ⟨right_mem_Icc.2 hθ.le, mem_ball_self hδ⟩
      rw [(R.direction_zero_self c hθ hθ').2, sub_sub_cancel_left, Real.cos_neg] at this
      exact this.ge
    · have := hd' θ ⟨right_mem_Icc.2 hθ.le, mem_ball_self hδ'⟩ _ (mem b hb₂).2
      rw [(R.direction_zero_self c' hθ hθ').2, sub_sub_cancel, ← hb.end_eq] at this
      exact this.ge
  -- the points at equal angles
  have hdiag : ∀ e ∈ Ioo 0 ε₀,
      R.inner (R.direction c θ (θ - e)) (R.direction c' θ (θ - e)) = Real.cos (e + e) := by
    intro e he
    refine le_antisymm ?_ (hsum e (Ioo_subset_Ico_self he) e (Ioo_subset_Ico_self he))
    by_contra hlt
    rw [not_le] at hlt
    have heI := (mem e (Ioo_subset_Ico_self he)).1.1
    set p := R.direction c θ (θ - e)
    set q := R.direction c' θ (θ - e)
    have hp : dist R.origin p = 1 := hn _ heI
    have hq : dist R.origin q = 1 := hn' _ heI
    set i := R.inner p q with hi
    have hpq := R.sq_dist_eq p q
    rw [hp, hq, ← hi] at hpq
    have hi1 : i ≤ 1 := by nlinarith [sq_nonneg (dist p q)]
    have hi0 : -1 ≤ i := by linarith [Real.neg_one_le_cos (e + e)]
    set ψ := Real.arccos i / 2 with hψdef
    have h2ψ : Real.cos (ψ + ψ) = i := by
      rw [hψdef, add_halves, Real.cos_arccos hi0 hi1]
    have hψ0 : 0 ≤ ψ := div_nonneg (Real.arccos_nonneg _) zero_le_two
    have hψe : ψ < e := by
      by_contra h
      rw [not_lt] at h
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [he.1] : 0 ≤ e + e)
        (show ψ + ψ ≤ Real.pi by rw [hψdef, add_halves]; exact Real.arccos_le_pi _)
        (add_le_add h h)
      rw [h2ψ] at this
      linarith
    have hcψ : 0 < Real.cos ψ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [he.2, hθ']⟩
    have hcos : i = 2 * Real.cos ψ ^ 2 - 1 := by rw [← h2ψ, ← two_mul, Real.cos_two_mul]
    obtain ⟨g, hg0, hg1, hg⟩ := hG p q
    set m := g (1 / 2)
    have hm : dist R.origin m = Real.cos ψ := by
      refine (sq_eq_sq₀ dist_nonneg hcψ.le).1 ?_
      rw [R.sq_norm_localGeodesic dist_nonneg (isLocalGeodesicOn_of_forall hg)
        ⟨by norm_num, by norm_num⟩, hg0, hg1, hp, hq, hpq, hcos]
      ring
    have hpm : dist p m = dist p q / 2 ∧ dist m q = dist p q / 2 := by
      have := isMidpoint_of_dist_eq (c := g) zero_le_one hg
      rwa [zero_add, hg0, hg1] at this
    set z := R.scale (Real.cos ψ)⁻¹ m
    have hz : dist R.origin z = 1 := by
      rw [R.dist_origin_scale (inv_nonneg.2 hcψ.le), hm, inv_mul_cancel₀ hcψ.ne']
    have hzi : ∀ o, dist R.origin o = 1 → dist o m = dist p q / 2 →
        R.inner o z = Real.cos ψ := fun o ho hom => by
      conv_lhs => rw [← R.scale_one o]
      rw [R.inner_scale hG zero_le_one (inv_nonneg.2 hcψ.le), inner, ho, hm, hom, div_pow, hpq,
        hcos]
      field_simp
      ring
    have he' := he.2
    simp only [hε₀, lt_min_iff] at he'
    obtain ⟨d, u, hd₁, hu, hd0, hd1, hdn⟩ :=
      hcut₁ e ⟨he.1, he'.1.1⟩ ψ ⟨hψ0, hψe⟩ z hz (hzi p hp hpm.1)
    obtain ⟨d', u', hd₂, hu', hd0', hd1', hdn'⟩ := hcut₂ e ⟨he.1, he'.1.2⟩ ψ ⟨hψ0, hψe⟩ z hz
      (hzi q hq (by rw [dist_comm]; exact hpm.2))
    have hbig := hmin d d' u u' ⟨hd₁, hd₂, by rw [hd0, hd0', hb.start_eq], by rw [hd1, hd1'],
      hd0 ▸ hb.start_norm, hd1 ▸ hz, t₀, ht₀, by
        have h₁ := hdn t₀ ht₀
        have h₂ := hdn' t₀ ht₀
        simp only [κ] at h₁ h₂
        linarith [dist_triangle4 (c t₀) (d t₀) (d' t₀) (c' t₀), dist_comm (d t₀) (c t₀)]⟩
    exact not_lt.2 hbig (max_lt hu hu')
  intro a ha b hb₂
  refine le_antisymm ?_ (hsum a (Ioo_subset_Ico_self ha) b (Ioo_subset_Ico_self hb₂))
  by_contra hlt
  rw [not_le] at hlt
  have haI := (mem a (Ioo_subset_Ico_self ha)).1
  have hbI := (mem b (Ioo_subset_Ico_self hb₂)).2
  set i := R.inner (R.direction c θ (θ - a)) (R.direction c' θ (θ - b)) with hi
  have hi1 : i ≤ 1 := by
    have hpq := R.sq_dist_eq (R.direction c θ (θ - a)) (R.direction c' θ (θ - b))
    rw [hn _ haI.1, hn' _ hbI.1, ← hi] at hpq
    nlinarith [sq_nonneg (dist (R.direction c θ (θ - a)) (R.direction c' θ (θ - b)))]
  have hi0 : -1 ≤ i := by linarith [Real.neg_one_le_cos (a + b)]
  set C := Real.arccos i with hC
  have hCab : C < a + b := by
    by_contra h
    rw [not_lt] at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ha.1, hb₂.1] : 0 ≤ a + b)
      (Real.arccos_le_pi i) h
    rw [Real.cos_arccos hi0 hi1] at this
    linarith
  -- from the larger angle on one side through the smaller one
  rcases le_total a b with hab | hab
  · have hbI' := (mem b (Ioo_subset_Ico_self hb₂)).1
    have hstep := hd _ hbI' _ haI
    rw [show θ - b - (θ - a) = -(b - a) by ring, Real.cos_neg] at hstep
    have := R.cos_add_le_inner hG (hn _ hbI'.1) (hn _ haI.1) (hn' _ hbI.1)
      (by linarith : 0 ≤ b - a) (Real.arccos_nonneg i) (by linarith [hb₂.2])
      hstep.ge (by rw [Real.cos_arccos hi0 hi1])
    rw [hdiag b hb₂] at this
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg i] :
      0 ≤ b - a + C) (by linarith [hb₂.2] : b + b ≤ Real.pi) (by linarith)]
  · have haI' := (mem a (Ioo_subset_Ico_self ha)).2
    have hstep := hd' _ hbI _ haI'
    rw [show θ - b - (θ - a) = a - b by ring] at hstep
    have := R.cos_add_le_inner hG (hn _ haI.1) (hn' _ hbI.1) (hn' _ haI'.1)
      (Real.arccos_nonneg i) (by linarith : 0 ≤ a - b) (by linarith [ha.2])
      (by rw [Real.cos_arccos hi0 hi1]) hstep.ge
    rw [hdiag a ha] at this
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg i] :
      0 ≤ C + (a - b)) (by linarith [ha.2] : a + a ≤ Real.pi) (by linarith)]

end RadialStructure

end Metric
