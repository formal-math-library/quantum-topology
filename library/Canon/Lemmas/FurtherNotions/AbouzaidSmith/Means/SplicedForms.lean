/-
Functionals of the sections near two spliced discs.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedBall

/-!
# Functionals near two spliced pieces

Functionals that see a window in time normalise the equations at two pieces.  Moved to the two ends
of a long neck they normalise the equation near the spliced pieces.  If the functionals vary along a
segment, this holds for all long necks whatever the parameter.

## Main result

* `FurtherNotions.AbouzaidSmith.exists_forall_eq_zero_of_segment`.
-/

open scoped Topology ENNReal
open Set Filter Metric MeasureTheory FloerAnalysis

noncomputable section

namespace FurtherNotions.AbouzaidSmith

/-- If a map and a functional bound the distances in a ball, the derivative of the map and the
functional bound the vectors. -/
theorem norm_le_fderiv_of_norm_sub_le {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : W → V}
    {f : W →L[ℝ] G} {ξ ζ : W} {δ M : ℝ} (h : ∀ y ∈ closedBall ξ δ, ∀ y' ∈ closedBall ξ δ,
      ‖y - y'‖ ≤ M * (‖F y - F y'‖ + ‖f (y - y')‖)) (hζ : ζ ∈ ball ξ δ)
    (hF : DifferentiableAt ℝ F ζ) (v : W) : ‖v‖ ≤ M * (‖fderiv ℝ F ζ v‖ + ‖f v‖) := by
  refine ge_of_tendsto (((hF.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm.add_const
    ‖f v‖).const_mul M) ?_
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ζ + t • v ∈ ball ξ δ := by
    have : ContinuousAt (fun t : ℝ => ζ + t • v) 0 := by fun_prop
    exact this.eventually_mem (isOpen_ball.mem_nhds (by simpa using hζ))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin] with t ht ht0
  have h2 := h _ (ball_subset_closedBall ht) _ (ball_subset_closedBall hζ)
  have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht0
  rw [add_sub_cancel_left, map_smul, norm_smul, norm_smul] at h2
  rw [norm_smul, norm_inv]
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) ht'
  field_simp

/-- A smaller ball is controlled too. -/
theorem isControlledBall_mono {Ω V W G : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G] {J : GLUB.Jets μ p V W}
    {c : GLUB.Coefficients μ p V} {f : W →L[ℝ] G} {ξ : W} {δ δ' m M : ℝ}
    (h : GLUA.IsControlledBall J c f ξ δ m M) (hδ : δ' ≤ δ) :
    GLUA.IsControlledBall J c f ξ δ' m M := by
  have hs := closedBall_subset_closedBall (x := ξ) hδ
  exact ⟨fun y hy => h.inBall y (hs hy), fun y hy => h.hasFDerivAt y (hs hy),
    fun y hy => h.norm_deriv_sub_le y (hs hy), fun y hy => h.bijective y (hs hy),
    fun y hy y' hy' => h.norm_sub_le y (hs hy) y' (hs hy'), h.norm_sub_le_of_op_eq_zero⟩

/-- A functional of a segment is small where one nearby vanishes. -/
theorem norm_segment_le {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : W →L[ℝ] G} {C r s s₀ : ℝ} (hC : ‖g - f‖ ≤ C)
    (hr : |s - s₀| ≤ r) {v : W} (hv : ((1 - s) • f + s • g) v = 0) :
    ‖((1 - s₀) • f + s₀ • g) v‖ ≤ r * (C * ‖v‖) := by
  have h1 : ((1 - s₀) • f + s₀ • g) v = -((s - s₀) • (g - f) v) := by
    rw [eq_neg_iff_add_eq_zero, ← hv]
    simp only [add_apply, smul_apply, sub_apply]
    module
  rw [h1, norm_neg, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hr (((g - f).le_opNorm _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
    (norm_nonneg _) ((abs_nonneg _).trans hr)

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {hμ : GLUA.IsTimeInvariant μ}
  {W : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ} {hW : GLUA.IsJetSpace W hμ K} {k l : ℕ}

/-- The functional vanishes on the sections that vanish in a bounded window. -/
def SeesWindow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : W →L[ℝ] G) : Prop :=
  ∃ w : ℝ, ∀ ξ : W, (∀ᵐ q ∂μ, |q.2| ≤ w → (ξ : Lp (V × V × V) p μ) q = 0) → f ξ = 0

/-- The functionals of a segment see a window if its ends do. -/
theorem SeesWindow.segment {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : W →L[ℝ] G}
    (hf : SeesWindow f) (hg : SeesWindow g) (s : ℝ) : SeesWindow ((1 - s) • f + s • g) := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  refine ⟨max w w', fun ξ hξ => ?_⟩
  rw [add_apply, smul_apply, smul_apply,
    hw ξ (hξ.mono fun q h hq => h (hq.trans (le_max_left _ _))),
    hw' ξ (hξ.mono fun q h hq => h (hq.trans (le_max_right _ _))), smul_zero, smul_zero, add_zero]

/-- The functionals of two pieces control the vectors near the spliced pieces. -/
theorem exists_norm_le_of_seesWindow [CompleteSpace V] (hp' : p ≠ ⊤) {P₁ P₂ : GLUA.Piece hW}
    {R : ℝ} (hP : GLUA.IsJoined P₁ P₂ R) {f₁ : W →L[ℝ] Fin k → ℝ} {f₂ : W →L[ℝ] Fin l → ℝ}
    (hf₁ : SeesWindow f₁) (hf₂ : SeesWindow f₂)
    (hb₁ : Function.Bijective fun v => (P₁.coeff.deriv hW.jets P₁.inBall v, f₁ v))
    (hb₂ : Function.Bijective fun v => (P₂.coeff.deriv hW.jets P₂.inBall v, f₂ v)) :
    ∃ δ > 0, ∃ M : ℝ, ∀ᶠ T in atTop, ∀ ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ, ∀ v : W,
      ‖v‖ ≤ M * (‖fderiv ℝ ((GLUA.spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets) ζ v‖ +
        max ‖f₁ (hW.shift (-T) v)‖ ‖f₂ (hW.shift T v)‖) := by
  obtain ⟨w₁, hw₁⟩ := hf₁
  obtain ⟨w₂, hw₂⟩ := hf₂
  obtain ⟨δ, hδ, m, -, M, hball⟩ := GLUA.exists_isControlledBall_splicedSection hp'
    (P₁ := P₁.withFunctional _ w₁ hw₁ hb₁) (P₂ := P₂.withFunctional _ w₂ hw₂ hb₂)
    (hP.congr rfl rfl rfl rfl)
  exact ⟨δ, hδ, 2 * M, hball.mono fun T hT ζ hζ => norm_le_fderiv_of_norm_sub_le hT.norm_sub_le hζ
    (hT.hasFDerivAt ζ (ball_subset_closedBall hζ)).differentiableAt⟩

/-- **Functionals along a segment near two spliced pieces.**  Let two families of functionals, each
along a segment, normalise the equations at two joined pieces.  Then for long necks a vector of the
kernel near the spliced pieces is zero if the moved functionals of one parameter vanish on it. -/
theorem exists_forall_eq_zero_of_segment [CompleteSpace V] (hp' : p ≠ ⊤) {P₁ P₂ : GLUA.Piece hW}
    {R : ℝ} (hP : GLUA.IsJoined P₁ P₂ R) {f₁ g₁ : W →L[ℝ] Fin k → ℝ} {f₂ g₂ : W →L[ℝ] Fin l → ℝ}
    (hf₁ : SeesWindow f₁) (hg₁ : SeesWindow g₁) (hf₂ : SeesWindow f₂) (hg₂ : SeesWindow g₂)
    (hb₁ : ∀ s ∈ Icc (0 : ℝ) 1, Function.Bijective fun v =>
      (P₁.coeff.deriv hW.jets P₁.inBall v, ((1 - s) • f₁ + s • g₁) v))
    (hb₂ : ∀ s ∈ Icc (0 : ℝ) 1, Function.Bijective fun v =>
      (P₂.coeff.deriv hW.jets P₂.inBall v, ((1 - s) • f₂ + s • g₂) v)) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ v : W, fderiv ℝ ((GLUA.spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets) ζ v = 0 →
        ((1 - s) • f₁ + s • g₁) (hW.shift (-T) v) = 0 →
        ((1 - s) • f₂ + s • g₂) (hW.shift T v) = 0 → v = 0 := by
  refine isCompact_Icc.induction_on (p := fun A => ∃ δ > 0, ∀ᶠ T in atTop,
    ∀ ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ, ∀ s ∈ A,
      ∀ v : W, fderiv ℝ ((GLUA.spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets) ζ v = 0 →
        ((1 - s) • f₁ + s • g₁) (hW.shift (-T) v) = 0 →
        ((1 - s) • f₂ + s • g₂) (hW.shift T v) = 0 → v = 0)
    ⟨1, one_pos, .of_forall fun _ _ _ _ h => h.elim⟩ ?_ ?_ fun s₀ hs₀ => ?_
  · rintro A A' hA ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, h.mono fun T h ζ hζ s hs => h ζ hζ s (hA hs)⟩
  · rintro A A' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', (h.and h').mono fun T h ζ hζ s hs => ?_⟩
    rcases hs with hs | hs
    · exact h.1 ζ (ball_subset_ball (min_le_left _ _) hζ) s hs
    · exact h.2 ζ (ball_subset_ball (min_le_right _ _) hζ) s hs
  obtain ⟨δ, hδ, M, hball⟩ := exists_norm_le_of_seesWindow hp' hP (hf₁.segment hg₁ s₀)
    (hf₂.segment hg₂ s₀) (hb₁ s₀ hs₀) (hb₂ s₀ hs₀)
  obtain ⟨C, hC₁, hC₂⟩ : ∃ C, ‖g₁ - f₁‖ ≤ C ∧ ‖g₂ - f₂‖ ≤ C :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hC : 0 ≤ C := le_trans (norm_nonneg (g₁ - f₁)) hC₁
  obtain ⟨r, hr, hrC⟩ : ∃ r > 0, r * (|M| * C) < 1 :=
    ⟨(|M| * C + 1)⁻¹, by positivity, by
      rw [inv_mul_lt_one₀ (by positivity)]
      exact lt_add_one _⟩
  refine ⟨ball s₀ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr), δ, hδ,
    hball.mono fun T hT ζ hζ s hs v hv h₁ h₂ => ?_⟩
  have hs' : |s - s₀| ≤ r := by simpa [Real.dist_eq] using (mem_ball.1 hs).le
  have k₁ := norm_segment_le hC₁ hs' h₁
  have k₂ := norm_segment_le hC₂ hs' h₂
  rw [hW.norm_shift] at k₁ k₂
  have h3 := hT ζ hζ v
  rw [hv, norm_zero, zero_add] at h3
  by_contra hv0
  have hv1 : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h4 : ‖v‖ ≤ |M| * (r * (C * ‖v‖)) := h3.trans
    (mul_le_mul (le_abs_self M) (max_le k₁ k₂) (by positivity) (by positivity))
  nlinarith

end FurtherNotions.AbouzaidSmith
