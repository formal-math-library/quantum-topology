/-
The tubes of an open book after a half twist make a screw box.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TwistTubes

/-!
# Thin tubes after a half twist

* `HalfTwist.IsTwistBox.exists_screwTube`: thin tubes about the new binding for which the screw of
  the half twist is a screw box.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε θ : ℝ} {χ a : ℝ → ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The rotation of a tube that follows a strand is the rotation about the strand. -/
theorem turningVelocity_eq_strandRotation {Ψ : ℝ × ℂ → M} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {i : Fin n}
    {t v δ : ℝ} (hδ : 0 < δ)
    (h : ∀ w, T i (t, w) = Ψ (screwCoord σ (v, OpenPartialHomeomorph.univBall 0 δ w))) {w w' : ℂ}
    (hw : OpenPartialHomeomorph.univBall 0 δ w = w') (hw' : ‖w'‖ < 1)
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ (screwCoord σ (v, w'))) :
    turningVelocity T i (t, w) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ (screwCoord σ (v, w'))
      (strandRotation (screwCoord σ (v, w')).2) := by
  have h1 : turningCurve T i (t, w) =
      Ψ ∘ fun u : ℝ => screwCoord σ (v, Complex.exp (u * Complex.I) * w') := funext fun u => by
    rw [turningCurve, h, comp_apply, ← hw, univBall_apply hδ, univBall_apply hδ, norm_mul,
      Circle.norm_coe, one_mul, Circle.coe_exp]
    congr 3
    simp only [Complex.real_smul]
    ring
  have h2 := hasDerivAt_screwCoord hσ v hw'
  have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ
      (screwCoord σ (v, Complex.exp ((0 : ℝ) * Complex.I) * w'))
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ (screwCoord σ (v, w'))) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    exact hΨ.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun u : ℝ => screwCoord σ (v, Complex.exp (u * Complex.I) * w')) 0
      ((ContinuousLinearMap.toSpanSingleton ℝ (strandRotation (screwCoord σ (v, w')).2).1).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (strandRotation (screwCoord σ (v, w')).2).2)) :=
    (HasDerivAt.hasFDerivAt h2.fst).hasMFDerivAt.prodMk
      (HasDerivAt.hasFDerivAt h2.snd).hasMFDerivAt
  rw [turningVelocity, h1]
  refine (congrArg (· (1 : ℝ)) (h3.comp 0 h4).mfderiv).trans ?_
  exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Ψ (screwCoord σ (v, w')))
    (Prod.ext (one_smul ℝ _) (one_smul ℝ _))

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The turned angle of a function is the angle of the turned function. -/
theorem pageFunction_div (θ : ℝ) (F : M → ℂ) (x : M) :
    pageFunction θ (fun x => F x / (‖F x‖ : ℂ)) x =
      pageFunction θ F x / (‖pageFunction θ F x‖ : ℂ) := by
  have h1 : ‖pageFunction θ F x‖ = ‖F x‖ := by
    rw [pageFunction, norm_neg, norm_mul, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h1, pageFunction, pageFunction]
  ring

/-- **Thin tubes after a half twist.** -/
theorem IsTwistBox.exists_screwTube [CompactSpace M] [T2Space M] (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist 1 ε χ a) (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hT : T.PreservesOrientation o)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) {Ψ : ℝ × ℂ → M}
    (hΨ : IsPageScrew o (twist χ a s Φ ε) Φ ε θ Ψ) {κ : Type*} [Finite κ] {j : κ → Fin n}
    {t c : κ → ℝ} (hc : ∀ k, 0 < c k)
    (hL : ∀ k l, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      L (j k) (t k + c k * u) = L (j l) (t l + c l * v) → k = l ∧ u = v)
    (hdisj : ∀ k, ∀ u ∈ Icc (-1 : ℝ) 1, L (j k) (t k + c k * u) ∉ Φ '' box ε) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l < 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (δ : ℝ), 0 < δ ∧ δ < δ₀ ∧
      L'.carrier = {x | twist χ a s Φ ε x = 0} ∧ T'.PreservesOrientation o ∧
      (∀ i p, ∃ c : ℝ, 0 < c ∧ pageFunction θ (twist χ a s Φ ε) (T' i p) = c • p.2) ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ (i : Fin n') (t' c' : ℝ), 0 < c' ∧
        ∀ u ∈ Icc (-(Real.pi + θ) - 3 * ε / 4) (Real.pi - θ + 3 * ε / 4), ∀ w,
          T' i (t' + c' * u, w) = Ψ (screwCoord σ (u, OpenPartialHomeomorph.univBall 0 δ w))) ∧
      (∀ k, ∃ (i : Fin n') (t' c' : ℝ), 0 < c' ∧ ∀ u ∈ Icc (-1 : ℝ) 1, ∀ w,
        T' i (t' + c' * u, w) = T (j k) (t k + c k * u, OpenPartialHomeomorph.univBall 0 δ w)) ∧
      IsScrewBox (pageFunction θ fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ)) T' Ψ l
        (-(Real.pi + θ) - ε / 2) (Real.pi - θ + ε / 2) := by
  have hε := hΦ.pos
  obtain ⟨r, hr, htube⟩ := hΦ.exists_twistTube h hs hT hρ hΨ hc hL hdisj
  obtain ⟨δ₁, hδ₁, hle⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ min (min δ₀ r) (min (ε / 16) ((1 - l) / 2)) :=
    ⟨_, lt_min (lt_min hδ₀ hr) (lt_min (by linarith) (by linarith)), le_rfl⟩
  rw [le_min_iff, le_min_iff, le_min_iff] at hle
  obtain ⟨n', L', T', δ, hδ, hδ', hL', hT', hs', hstrand, hold⟩ := htube δ₁ hδ₁
  refine ⟨n', L', T', δ, hδ, hδ'.trans_le hle.1.1, hL', hT', fun i p => (hs' i p).1,
    fun σ hσ => ?_, hold, ?_⟩
  · obtain ⟨i, t', c', hc', h1⟩ := hstrand σ hσ
    exact ⟨i, t', c', hc', fun u hu => (h1 u hu).1⟩
  have hsub : screwRegion (-(Real.pi + θ) - ε / 2) (Real.pi - θ + ε / 2) 3 ⊆
      screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3 := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  -- the points of the tubes in the screw
  have key : ∀ i p, ∀ q ∈ screwRegion (-(Real.pi + θ) - ε / 2) (Real.pi - θ + ε / 2) 3,
      T' i p = Ψ q → ∃ (σ : ℝ) (q' : ℝ × ℂ), (σ = 1 ∨ σ = -1) ∧ screwCoord σ q' = q ∧
        ‖q'.2‖ < δ₁ ∧ q'.1 ∈ Icc (-(Real.pi + θ) - 3 * ε / 4) (Real.pi - θ + 3 * ε / 4) := by
    intro i p q hq hiq
    have h1 := (hs' i p).2
    rw [hiq, hΨ.apply_eq q (hsub hq), norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at h1
    obtain ⟨σ, q', hσ, he, h2, h3⟩ := exists_screwCoord_eq (q := q) (by linarith)
    have h4 := abs_le.1 h3
    exact ⟨σ, q', hσ, he, h2.trans_lt h1, by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have hloc : ∀ q ∈ screwRegion (-(Real.pi + θ) - ε / 2) (Real.pi - θ + ε / 2) 3,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ q := fun q hq => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΨ.isLocalDiffeomorphAt q (hsub hq)
  constructor
  · exact hloc
  · exact hΨ.injOn.mono hsub
  · intro q hq hq1
    have h1 := hΨ.apply_eq q (hsub hq)
    rw [hq1, sub_self, mul_zero, pageFunction, neg_eq_zero, mul_eq_zero,
      or_iff_right (Complex.exp_ne_zero _)] at h1
    exact hL'.ge h1
  · intro q hq u hu _
    rw [pageFunction_div, pageFunction_div, hΨ.apply_eq q (hsub hq), hΨ.apply_eq _ (hsub hu),
      norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Circle.coe_exp, ← mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
    congr 4
    push_cast
    ring
  · intro i p _ q hq hiq
    obtain ⟨σ, ⟨v, w⟩, hσ, rfl, hw, hv⟩ := key i p q hq hiq
    have h0 := norm_nonneg w
    have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have h2 : ‖w‖ < δ₁ := hw
    have h3 : 0 ≤ (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) := div_nonneg (by nlinarith) (by positivity)
    rw [latitude_screwCoord hσ v (by linarith), abs_mul, h1, one_mul, abs_of_nonneg h3,
      lt_div_iff₀ (by positivity)]
    nlinarith
  · intro i p _ q hq hiq
    obtain ⟨σ, ⟨v, w⟩, hσ, rfl, hw, hv⟩ := key i p q hq hiq
    obtain ⟨i', t', c', hc', h1⟩ := hstrand σ hσ
    obtain ⟨h2, h3⟩ := h1 v hv
    have h4 := h3 w (mem_closedBall_zero_iff.2 (hw.le.trans hle.1.2)) i p hiq
    have h5 : T' i p = T' i' (t' + c' * v, p.2) := by rw [hiq, h2, ← h4]
    rw [turningVelocity_congr T' h5]
    exact turningVelocity_eq_strandRotation hσ hδ h2 h4.symm (by linarith)
      ((hloc _ hq).mdifferentiableAt (by simp))

end FurtherProofs.ContactClass.HalfTwist
