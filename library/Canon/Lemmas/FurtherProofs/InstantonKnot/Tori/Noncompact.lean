/-
Functions of loops as limits of cylinder functions, on manifolds which need not be compact.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TubeLimit
import Canon.Lemmas.InstantonFloer.Closed.PerturbationDense
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LoopVariation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.ThinTori

/-!
# Functions of loops as limits of cylinder functions

The transports round the loops of thin tori tend to those along the curves, uniformly in the point
of the disc.  So the derivatives of the cylinder functions tend to the derivative of the function
of the transports, with one bound, and the cylinder functions are constant near each connection
near whose transports the function is.  The manifold need not be compact.

## Main results

* `FurtherProofs.InstantonKnot.IsTorusSequence.tendsto_discData`: the limit of the transports.
* `FurtherProofs.InstantonKnot.exists_seq_cylinderData`: the cylinder functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed Metric FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Functions that tend to `c` along all sequences of points of a set do so uniformly. -/
theorem eventually_forall_mem_of_tendsto_seq {X Y : Type*} [TopologicalSpace Y] {s : Set X}
    {f : ℕ → X → Y} {c : Y}
    (h : ∀ x : ℕ → X, (∀ n, x n ∈ s) → Tendsto (fun n => f n (x n)) atTop (𝓝 c)) {V : Set Y}
    (hV : V ∈ 𝓝 c) : ∀ᶠ n in atTop, ∀ x ∈ s, f n x ∈ V := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let x : ℕ → X := fun n => if h : ∃ x ∈ s, f n x ∉ V then h.choose else x₀
  have hx : ∀ n, x n ∈ s := fun n => by
    by_cases h : ∃ x ∈ s, f n x ∉ V
    · simpa only [x, dif_pos h] using h.choose_spec.1
    · simpa only [x, dif_neg h] using hx₀
  filter_upwards [h x hx hV] with n hn
  by_contra! hbad
  refine hbad.choose_spec.2 ?_
  have hn' : f n (x n) ∈ V := hn
  simpa only [x, dif_pos hbad] using hn'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **The transports and variations converge** along curves on whose velocities the values of the
two forms converge with a bound. -/
theorem tendsto_curveTransport_of_alongCurve {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    {cn : ℕ → ℝ → M} (hcn : ∀ n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (cn n)) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ F : Form M, IsConnection F → (∀ τ,
      Tendsto (fun n => alongCurve e F (cn n) τ) atTop (𝓝 (alongCurve e F c τ))) ∧
        ∃ B, ∀ n, ∀ τ ∈ Icc 0 L, ‖alongCurve e F (cn n) τ‖ ≤ B)
    {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    Tendsto (fun n => (curveTransport e A (cn n) L, curveVariation e A b (cn n) L)) atTop
      (𝓝 (curveTransport e A c L, curveVariation e A b c L)) := by
  obtain ⟨hAt, BA, hBA⟩ := h A hA
  obtain ⟨hbt, Bb, hBb⟩ := h b hb
  have hsub : ∀ {τ : ℝ}, τ ∈ Icc 0 L → ∀ σ ∈ uIoc 0 τ, σ ∈ Icc 0 L := fun {τ} hτ σ hσ => by
    rw [uIoc_of_le hτ.1] at hσ
    exact ⟨hσ.1.le, hσ.2.trans hτ.2⟩
  have hT : ∀ τ ∈ Icc 0 L,
      Tendsto (fun n => curveTransport e A (cn n) τ) atTop (𝓝 (curveTransport e A c τ)) := by
    intro τ hτ
    have h0 : Tendsto (fun n => ∫ σ in (0 : ℝ)..τ,
        ‖alongCurve e A (cn n) σ - alongCurve e A c σ‖) atTop (𝓝 (∫ _σ in (0 : ℝ)..τ, (0 : ℝ))) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun σ => BA + ‖alongCurve e A c σ‖)
        (Eventually.of_forall fun n => ((contDiff_alongCurve e (hcn n) hA).continuous.sub
          (contDiff_alongCurve e hc hA).continuous).norm.aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun σ hσ => by
          rw [norm_norm]
          exact (norm_sub_le _ _).trans (add_le_add_left (hBA n σ (hsub hτ σ hσ)) _))
        ((continuous_const.add (contDiff_alongCurve e hc hA).continuous.norm).intervalIntegrable
          _ _)
        (ae_of_all _ fun σ _ => by simpa using ((hAt σ).sub_const (alongCurve e A c σ)).norm)
    rw [intervalIntegral.integral_zero] at h0
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_curveTransport_sub_le e hc (hcn n) hA hA hτ.1) h0)
  refine (hT L ⟨hL, le_rfl⟩).prodMk_nhds ?_
  simp only [curveVariation]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Bb)
    (Eventually.of_forall fun n =>
      (continuous_variationIntegrand e (hcn n) hA hb).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun σ hσ => ?_)
    intervalIntegrable_const (ae_of_all _ fun σ hσ => ?_)
  · simp only [norm_mul, norm_star, norm_curveTransport e (hcn n) hA, one_mul, mul_one]
    exact hBb n σ (hsub ⟨hL, le_rfl⟩ σ hσ)
  · exact (((hT σ (hsub ⟨hL, le_rfl⟩ σ hσ)).star).mul (hbt σ)).mul (hT σ (hsub ⟨hL, le_rfl⟩ σ hσ))

namespace IsTorusSequence

variable {e} {l : ℕ} {γ : Fin l → ℝ → M} {q : ℕ → Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → M}
  (hq : IsTorusSequence e γ q)

include hq

/-- The loops of thin tori are smooth. -/
theorem contMDiff_line (n : ℕ) (j : Fin l) (y : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ => q n j τ y :=
  (hq.contMDiff n j).comp (contDiff_id.prodMk contDiff_const).contMDiff

/-- **The transports round the loops of thin tori, and their derivatives, tend to those along the
curves**, at whichever points of the discs. -/
theorem tendsto_discData (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ j)) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) {y : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ n, ‖y n‖ ≤ 1) :
    Tendsto (fun n => discData e A b (q n) (y n)) atTop
      (𝓝 (fun j => curveTransport e A (γ j) (2 * Real.pi),
        fun j => -(curveTransport e A (γ j) (2 * Real.pi) *
          curveVariation e A b (γ j) (2 * Real.pi)))) := by
  have h := fun j => tendsto_curveTransport_of_alongCurve e (hγ j)
    (fun n => hq.contMDiff_line n j (y n)) Real.two_pi_pos.le (fun F hF =>
      ⟨fun τ => hq.tendsto F hF j τ y hy, (hq.bound F hF).imp fun B hB n τ hτ =>
        hB n j τ hτ (y n) (hy n)⟩) hA hb
  exact (tendsto_pi_nhds.2 fun j => (h j).fst_nhds).prodMk_nhds
    (tendsto_pi_nhds.2 fun j => ((h j).fst_nhds.mul (h j).snd_nhds).neg)

/-- The values of forms on the velocities of the loops have one bound. -/
theorem exists_norm_alongCurve_le : ∃ C, 0 ≤ C ∧ ∀ n (b : Form M) (R : ℝ),
    (∀ a x, ‖b a x‖ ≤ R) → ∀ j y, ‖y‖ ≤ 1 → ∀ τ ∈ Icc 0 (2 * Real.pi),
      ‖alongCurve e b (fun r => q n j r y) τ‖ ≤ C * R := by
  obtain ⟨C, hC0, hC⟩ := hq.speed
  refine ⟨3 * C, by positivity, fun n b R hR j y hy τ hτ => ?_⟩
  rw [alongCurve_eq_frameSpeed]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum
    (g := fun _ => C * R) fun a _ => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul]
    exact mul_le_mul ((norm_le_pi_norm (frameSpeed e (fun r => q n j r y) τ 1) a).trans
      (hC n j τ hτ y hy)) (hR a _) (norm_nonneg _) hC0
  · simp
    ring

/-- The cylinder data on the thin tori with the function `h` and the density of `D`. -/
def data (D : CylinderData M) {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (g : ℍ[ℝ]) (v : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * v j * star g) = h v)
    (n : ℕ) : CylinderData M where
  l := l
  q := q n
  h := h
  μ := D.μ
  contMDiff_q := hq.contMDiff n
  periodic_q := hq.periodic n
  immersion_q := hq.immersion n
  base_q := hq.base n
  contDiff_h := hh
  invariant_h := hinv
  contDiff_μ := D.contDiff_μ
  nonneg_μ := D.nonneg_μ
  support_μ := D.support_μ
  integral_μ := D.integral_μ

variable (D : CylinderData M) {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h)
  (hinv : ∀ (g : ℍ[ℝ]) (v : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * v j * star g) = h v)

/-- **The derivatives of the cylinder functions tend to that of the function of the transports.** -/
theorem tendsto_deriv_eval (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ j)) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) :
    Tendsto (fun n => deriv (fun s : ℝ => (hq.data D hh hinv n).eval e (A + s • b)) 0) atTop
      (𝓝 (fderiv ℝ h (fun j => curveTransport e A (γ j) (2 * Real.pi)) fun j =>
        -(curveTransport e A (γ j) (2 * Real.pi) *
          curveVariation e A b (γ j) (2 * Real.pi)))) := by
  simp only [fun n => (hasDerivAt_eval_discVariation e (hq.data D hh hinv n) hA hb).deriv]
  set c := fderiv ℝ h (fun j => curveTransport e A (γ j) (2 * Real.pi)) fun j =>
    -(curveTransport e A (γ j) (2 * Real.pi) * curveVariation e A b (γ j) (2 * Real.pi))
  have hfc : Continuous fun z : (Fin l → ℍ[ℝ]) × (Fin l → ℍ[ℝ]) => fderiv ℝ h z.1 z.2 :=
    ((hh.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  have hu := fun {V : Set ℝ} => eventually_forall_mem_of_tendsto_seq (V := V)
    (s := {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1})
    (f := fun n y => discVariation e A b (hq.data D hh hinv n) y) (c := c) fun y hy =>
      (hfc.tendsto _).comp (hq.tendsto_discData hγ hA hb hy)
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hu (Metric.closedBall_mem_nhds c (half_pos hε)))
  refine ⟨k, fun n hn => ?_⟩
  set f := discVariation e A b (hq.data D hh hinv n)
  have hint : Integrable fun y => f y * D.μ y :=
    ((continuous_discVariation e (hq.data D hh hinv n) hA hb).mul
      D.contDiff_μ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => by
        rw [Pi.mul_apply, density_eq_zero D fun h => hy (mem_closedBall_zero_iff.2 h), mul_zero])
  have h1 : (∫ y, f y * D.μ y) - c = ∫ y, (f y - c) * D.μ y := by
    simp only [sub_mul]
    rw [integral_sub hint ((integrable_density D).const_mul c), integral_const_mul, D.integral_μ,
      mul_one]
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_eq (congrArg _ h1)) ?_
  refine (norm_integral_le_of_norm_le ((integrable_density D).const_mul (ε / 2))
    (ae_of_all _ fun y => ?_)).trans_lt ?_
  · by_cases hy : ‖y‖ ≤ 1
    · rw [norm_mul, Real.norm_of_nonneg (D.nonneg_μ y), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hk n hn.le y hy) (D.nonneg_μ y)
    · simp [density_eq_zero D hy]
  · rw [integral_const_mul, D.integral_μ, mul_one]
    exact half_lt_self hε

/-- **The derivatives of the cylinder functions have one bound.** -/
theorem exists_abs_deriv_eval_le : ∃ K, ∀ n (A b : Form M) (R : ℝ), IsConnection A →
    IsConnection b → 0 ≤ R → (∀ a x, ‖b a x‖ ≤ R) →
      |deriv (fun s : ℝ => (hq.data D hh hinv n).eval e (A + s • b)) 0| ≤ K * R := by
  obtain ⟨C, hC0, hC⟩ := hq.exists_norm_alongCurve_le
  obtain ⟨H, hH⟩ := (isCompact_closedBall (0 : Fin l → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    (hh.continuous_fderiv (by simp)).continuousOn
  refine ⟨|H| * (2 * Real.pi * C), fun n A b R hA hb hR0 hR => ?_⟩
  rw [(hasDerivAt_eval_discVariation e (hq.data D hh hinv n) hA hb).deriv, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_density D).const_mul
    (|H| * (2 * Real.pi * C) * R)) (ae_of_all _ fun y => ?_)).trans (le_of_eq ?_)
  · by_cases hy : ‖y‖ ≤ 1
    · have hn := fun j => norm_curveTransport e (hq.contMDiff_line n j y) hA
      have hv : ∀ j, ‖(discData e A b (q n) y).2 j‖ ≤ 2 * Real.pi * C * R := fun j => by
        simp only [discData, norm_neg, norm_mul, hn, one_mul]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * R)
          fun σ hσ => ?_).trans (le_of_eq ?_)
        · rw [uIoc_of_le Real.two_pi_pos.le] at hσ
          rw [norm_mul, norm_mul, norm_star, hn, one_mul, mul_one]
          exact hC n b R hR j y hy σ ⟨hσ.1.le, hσ.2⟩
        · rw [sub_zero, abs_of_nonneg Real.two_pi_pos.le]
          ring
      rw [norm_mul, show ‖(hq.data D hh hinv n).μ y‖ = D.μ y from
        Real.norm_of_nonneg (D.nonneg_μ y)]
      refine mul_le_mul_of_nonneg_right ?_ (D.nonneg_μ y)
      rw [mul_assoc]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hH _
        (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
          (hn j _).le))).trans (le_abs_self H))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 hv) (norm_nonneg _) (abs_nonneg H))
    · simp [density_eq_zero D hy, density_eq_zero (hq.data D hh hinv n) hy]
  · rw [integral_const_mul, D.integral_μ, mul_one]

/-- **The cylinder functions are constant near each connection near whose transports the function
is.** -/
theorem exists_eval_eq (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ j)) {A₀ : Form M}
    (hA₀ : IsConnection A₀) {r : ℝ}
    (h0 : ∀ᶠ v in 𝓝 fun j => curveTransport e A₀ (γ j) (2 * Real.pi), h v = r) :
    ∃ ε > 0, ∀ᶠ n in atTop, ∀ A : Form M, IsConnection A → (∀ a x, ‖(A - A₀) a x‖ ≤ ε) →
      (hq.data D hh hinv n).eval e A = r := by
  obtain ⟨δ, hδ, hδ0⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨C, hC0, hC⟩ := hq.exists_norm_alongCurve_le
  have hu := eventually_forall_mem_of_tendsto_seq
    (s := {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1}) (f := fun n y => (discData e A₀ A₀ (q n) y).1)
    (fun y hy => (hq.tendsto_discData hγ hA₀ hA₀ hy).fst_nhds)
    (Metric.ball_mem_nhds _ (half_pos hδ))
  refine ⟨δ / 2 / (2 * Real.pi * C + 1), by positivity, ?_⟩
  filter_upwards [hu] with n hn A hA hAε
  rw [CylinderData.eval_eq_loopHolonomy e _ 0 hA]
  refine (integral_congr_ae (g := fun y => r * D.μ y) (ae_of_all _ fun y => ?_)).trans
    (by rw [integral_const_mul, D.integral_μ, mul_one])
  by_cases hy : ‖y‖ ≤ 1
  swap
  · show _ * D.μ y = r * D.μ y
    rw [density_eq_zero D hy, mul_zero, mul_zero]
  refine congrArg (· * D.μ y) ?_
  rw [(loopHolonomy_eq e (hq.data D hh hinv n) hA hA y).1]
  refine hδ0 ((dist_triangle _ (discData e A₀ A₀ (q n) y).1 _).trans_lt ?_)
  have h1 : dist (discData e A A (q n) y).1 (discData e A₀ A₀ (q n) y).1 ≤ δ / 2 := by
    refine (dist_pi_le_iff (half_pos hδ).le).2 fun j => ?_
    rw [dist_eq_norm]
    refine (norm_curveTransport_sub_le e (hq.contMDiff_line n j y) (hq.contMDiff_line n j y) hA₀ hA
      Real.two_pi_pos.le).trans ?_
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((contDiff_alongCurve e (hq.contMDiff_line n j y) hA).continuous.sub
        (contDiff_alongCurve e (hq.contMDiff_line n j y) hA₀).continuous).norm.intervalIntegrable
          _ _) intervalIntegrable_const
      (g := fun _ => C * (δ / 2 / (2 * Real.pi * C + 1))) fun σ hσ => ?_).trans ?_
    · have h2 := hC n (A - A₀) _ hAε j y hy σ hσ
      simpa [alongCurve, smul_sub, Finset.sum_sub_distrib] using h2
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith [half_pos hδ, mul_nonneg Real.two_pi_pos.le hC0]
  have h3 := hn y hy
  rw [mem_ball] at h3
  exact (add_lt_add_of_le_of_lt h1 h3).trans_eq (add_halves δ)

end IsTorusSequence

/-- **Thin tori on manifolds which need not be compact.**  For flat loops and an invariant function
`h` of as many quaternions there are cylinder functions whose derivatives tend to that of `h` of the
transports, at all connections and in all directions, with one bound.  They are constant at last
near each connection near whose transports `h` is constant. -/
theorem exists_seq_cylinderData [T2Space M] [SigmaCompactSpace M] {l : ℕ} {x₀ : M}
    {c : Fin l → ℝ → M} (hc : ∀ j, IsFlatPath x₀ x₀ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (q : ℍ[ℝ]) (v : Fin l → ℍ[ℝ]), ‖q‖ = 1 → h (fun j => q * v j * star q) = h v) :
    ∃ D : ℕ → CylinderData M,
      (∀ B b, IsConnection B → IsConnection b →
        Tendsto (fun n => deriv (fun s : ℝ => (D n).eval e (B + s • b)) 0) atTop
          (𝓝 (loopVariation e h c B b))) ∧
      (∃ K : ℝ, ∀ n B b (R : ℝ), IsConnection B → IsConnection b → 0 ≤ R →
        (∀ a x, ‖b a x‖ ≤ R) → |deriv (fun s : ℝ => (D n).eval e (B + s • b)) 0| ≤ K * R) ∧
      ∀ B₀, IsConnection B₀ → ∀ {r : ℝ},
        (∀ᶠ v in 𝓝 fun j => curveTransport e B₀ (c j) 1, h v = r) →
          ∃ ε > 0, ∀ᶠ n in atTop, ∀ B, IsConnection B → (∀ a x, ‖(B - B₀) a x‖ ≤ ε) →
            (D n).eval e B = r := by
  choose γ hγ hper hrest hγc using fun j => exists_periodic_eq_flatLoop e (hc j)
  obtain ⟨q, hq⟩ := exists_isTorusSequence e hγ hper
    ⟨1, one_pos, fun j j' τ hτ => by rw [hrest j τ hτ, hrest j' τ hτ]⟩
  obtain ⟨D₀⟩ := nonempty_cylinderData (M := M)
  refine ⟨hq.data D₀ hh hinv, fun B b hB hb => ?_, hq.exists_abs_deriv_eval_le D₀ hh hinv,
    fun B₀ hB₀ r h0 => hq.exists_eval_eq D₀ hh hinv hγ hB₀ ?_⟩
  · have h1 := hq.tendsto_deriv_eval D₀ hh hinv hγ hB hb
    simp only [fun j => (hγc j B b hB hb).1, fun j => (hγc j B b hB hb).2] at h1
    exact h1
  · simpa only [fun j => (hγc j B₀ B₀ hB₀ hB₀).1] using h0

end FurtherProofs.InstantonKnot
