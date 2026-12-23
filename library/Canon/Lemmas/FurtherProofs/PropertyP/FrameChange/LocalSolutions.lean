/-
Epsilon-regularity for solutions on small balls, with coefficients that depend on parameters.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Coefficients
import Canon.Lemmas.Gauge.CurvatureEstimates.EpsilonRegularity

/-!
# Solutions on small balls

The threshold of epsilon-regularity does not depend on the ball on which a solution is defined.  So
a single threshold serves for all solutions of a system on small balls, with coefficients that
depend smoothly on parameters in a compact set.

## Main results

* `FurtherProofs.PropertyP.unifSmooth_of_isCompact_prod`: coefficients with parameters.
* `FurtherProofs.PropertyP.exists_local_energy_threshold`: solutions on small balls.
-/

open scoped ContDiff
open Set Metric MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

section Parameters

variable {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ω : Set (P × Space n)}
  {F : P × Space n → ℝ}

/-- The partial derivatives of a family of functions which is smooth in the parameters. -/
theorem contDiffOn_pd_family (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun z => pd i (fun y => F (z.1, y)) z.2) Ω := by
  refine ((hF.fderiv_of_isOpen hΩ (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : P), basisVec i)))).congr fun z hz => ?_
  have h1 : HasFDerivAt (fun y : Space n => (z.1, y)) (ContinuousLinearMap.inr ℝ P (Space n)) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have h2 : HasFDerivAt F (fderiv ℝ F z) (z.1, z.2) :=
    ((hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact (DFunLike.congr_fun (h2.comp z.2 h1).fderiv (basisVec i)).trans (by simp)

/-- **Coefficients which depend smoothly on parameters in a compact set are uniformly smooth** on
relatively compact domains. -/
theorem unifSmooth_of_isCompact_prod (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω) {T : Set P}
    {K U : Set (Space n)} (hT : IsCompact T) (hK : IsCompact K) (hUK : U ⊆ K)
    (hTK : T ×ˢ K ⊆ Ω) : UnifSmooth U fun (t : T) y => F (t, y) := by
  have hs : ∀ t : T, IsOpen {y | ((t : P), y) ∈ Ω} := fun t =>
    hΩ.preimage (continuous_const.prodMk continuous_id)
  refine ⟨fun t => hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
    hTK ⟨t.2, hUK hy⟩, fun l => ?_⟩
  obtain ⟨F', hF', h⟩ : ∃ F' : P × Space n → ℝ, ContDiffOn ℝ ∞ F' Ω ∧
      ∀ z ∈ Ω, pdList l (fun y => F (z.1, y)) z.2 = F' z := by
    induction l generalizing F with
    | nil => exact ⟨F, hF, fun z _ => rfl⟩
    | cons i l ih =>
      exact ih (contDiffOn_pd_family hΩ hF i)
  obtain ⟨C, hC⟩ := (hT.prod hK).exists_bound_of_continuousOn (hF'.continuousOn.mono hTK)
  exact ⟨C, fun t y hy => (congrArg abs (h (t, y) (hTK ⟨t.2, hUK hy⟩))).trans_le
    (hC (t, y) ⟨t.2, hUK hy⟩)⟩

end Parameters

section Solutions

variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {β : InvariantBracket V} {U : Set (Space 4)}
  {G : ι → Fin 4 → Fin 4 → Space 4 → ℝ} {b : ι → Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ}
  {a₀ : ι → Fin 4 → Space 4 → V} {μ : ℝ}

/-- **Epsilon-regularity for solutions on small balls.**  For every `δ > 0`, if a form solves an
equation of the system on a ball of radius `σ ≤ 1` and its energy on the concentric ball with half
the radius is below a threshold, then its curvature is at most `δ / σ²` on that with a quarter. -/
theorem exists_local_energy_threshold (hs : IsSystem β U G b a₀ μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ c x₀ σ, 0 < σ → σ ≤ 1 → ball x₀ σ ⊆ U → ∀ a : Fin 4 → Space 4 → V,
      (∀ i, ContDiffOn ℝ ∞ (a i) (ball x₀ σ)) →
      (∀ k, ∀ x ∈ ball x₀ σ, ∑ i, ∑ l, G c i l x • covD β a l (curv β a i k) x =
        ∑ p, ∑ q, b c k p q x • curv β a p q x) →
      ∫ x in ball x₀ (σ / 2), covNormSq β a 0 x ≤ ε →
      ∀ x ∈ ball x₀ (σ / 4), σ ^ 2 * √(covNormSq β a 0 x) ≤ δ := by
  -- the solutions, carried to the unit ball
  let κ := {q : ι × Space 4 × ℝ × (Fin 4 → Space 4 → V) // (0 < q.2.2.1 ∧ q.2.2.1 ≤ 1 ∧
    ball q.2.1 q.2.2.1 ⊆ U) ∧ IsSystem β (ball q.2.1 q.2.2.1) (fun _ : Unit => G q.1)
      (fun _ => b q.1) (fun _ => q.2.2.2) μ}
  let z : κ → IsSystem.Zoom ι U := fun q => ⟨(q.1.1, q.1.2.1, q.1.2.2.1), q.2.1⟩
  let w : (q : κ) → IsSystem.Zoom Unit (ball q.1.2.1 q.1.2.2.1) := fun q =>
    ⟨((), q.1.2.1, q.1.2.2.1), q.2.1.1, q.2.1.2.1, Subset.rfl⟩
  have hsys : IsSystem β (ball 0 1) (fun (q : κ) i l y => G q.1.1 i l (zoom q.1.2.1 q.1.2.2.1 y))
      (fun q k i l y => q.1.2.2.1 * b q.1.1 k i l (zoom q.1.2.1 q.1.2.2.1 y))
      (fun q => rescaledForm q.1.2.2.2 q.1.2.1 q.1.2.2.1) μ :=
    have h1 := hs.rescale
    ⟨isOpen_ball, fun q => q.2.2.rescale.smooth (w q),
      fun i l => ⟨fun q => (h1.unifG i l).1 (z q), fun L =>
        ((h1.unifG i l).2 L).imp fun C hC q => hC (z q)⟩,
      fun k i l => ⟨fun q => (h1.unifb k i l).1 (z q), fun L =>
        ((h1.unifb k i l).2 L).imp fun C hC q => hC (z q)⟩,
      fun q => h1.symm (z q), hs.pos, fun q => h1.elliptic (z q),
      fun q => q.2.2.rescale.divEq (w q)⟩
  obtain ⟨ε, hε, h⟩ := hsys.exists_energy_threshold (δ := δ / 16) (by positivity)
  refine ⟨ε, hε, fun c x₀ σ hσ hσ1 hsub a ha heq hE x hx => ?_⟩
  have h1 : IsSystem β (ball x₀ σ) (fun _ : Unit => G c) (fun _ => b c) (fun _ => a) μ :=
    ⟨isOpen_ball, fun _ => ha,
      fun i l => ⟨fun _ => ((hs.unifG i l).1 c).mono hsub, fun L =>
        ((hs.unifG i l).2 L).imp fun C hC _ y hy => hC c y (hsub hy)⟩,
      fun k i l => ⟨fun _ => ((hs.unifb k i l).1 c).mono hsub, fun L =>
        ((hs.unifb k i l).2 L).imp fun C hC _ y hy => hC c y (hsub hy)⟩,
      fun _ i l y hy => hs.symm c i l y (hsub hy), hs.pos, fun _ y hy => hs.elliptic c y (hsub hy),
      fun _ => heq⟩
  let q : κ := ⟨(c, x₀, σ, a), ⟨hσ, hσ1, hsub⟩, h1⟩
  have hhalf : ball (0 : Space 4) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hE' : ∫ y in ball 0 (1 / 2), covNormSq β (rescaledForm a x₀ σ) 0 y ≤ ε := by
    have h2 : rescaledForm (rescaledForm a x₀ σ) 0 (1 / 2) = rescaledForm a x₀ (σ / 2) := by
      funext i y
      simp only [rescaledForm, zoom, zero_add, smul_smul]
      ring_nf
    rw [← setIntegral_covNormSq_rescaledForm isOpen_ball (hsys.smooth q) (by norm_num) hhalf, h2,
      setIntegral_covNormSq_rescaledForm isOpen_ball ha (by positivity)
        (ball_subset_ball (by linarith))]
    exact hE
  -- the point in the unit ball
  set y : Space 4 := σ⁻¹ • (x - x₀)
  have hy : zoom x₀ σ y = x := by simp [zoom, y, smul_smul, hσ.ne']
  have hy4 : ‖y‖ ≤ 1 / 4 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hσ, ← dist_eq_norm,
      inv_mul_le_iff₀ hσ]
    linarith [mem_ball.1 hx]
  have h2 := h q 0 (1 / 2) (by norm_num) (by norm_num) (closedBall_subset_ball (by norm_num)) hE' y
    (mem_closedBall_zero_iff.2 (by linarith))
  have h3 : covNormSq β (rescaledForm a x₀ σ) 0 y = σ ^ 4 * covNormSq β a 0 x := by
    rw [covNormSq_rescaledForm isOpen_ball ha (by
      rw [hy]
      exact ball_subset_ball (by linarith) hx), hy]
  have h4 : √(covNormSq β (rescaledForm a x₀ σ) 0 y) = σ ^ 2 * √(covNormSq β a 0 x) := by
    rw [h3, Real.sqrt_mul (by positivity), show σ ^ 4 = (σ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have h5 : (1 / 4 : ℝ) ^ 2 ≤ (1 / 2 - dist y 0) ^ 2 := by
    rw [dist_zero_right]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h6 : (1 / 4 : ℝ) ^ 2 * √(covNormSq β (rescaledForm a x₀ σ) 0 y) ≤ δ / 16 :=
    (mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)).trans h2
  rw [h4] at h6
  linarith

end Solutions

end FurtherProofs.PropertyP

end
