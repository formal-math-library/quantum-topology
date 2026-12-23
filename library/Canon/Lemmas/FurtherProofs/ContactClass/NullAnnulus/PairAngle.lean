/-
The angle of an open book with two more binding circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairBinding
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.RoundMap

/-!
# The angle with two more binding circles

The angle of an open book is multiplied by that of the pair function, in coordinates about a point
of the binding.

## Main definitions

* `FurtherProofs.ContactClass.pairAngle T j t₀ σ ρ`: the new angle.

## Main results

* `FurtherProofs.ContactClass.isLocalDiffeomorphAt_roundMap`: the coordinates are local
  diffeomorphisms.
* `FurtherProofs.ContactClass.contMDiffAt_pairAngle`: the new angle is smooth off the new binding.
* `FurtherProofs.ContactClass.pairAngle_roundMap`, `pairAngle_pairPoint`, `pairAngle_eq`,
  `pairAngle_turn`: its values.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- The pair function is smooth. -/
theorem contDiff_pairFunction : ContDiff ℝ ∞ pairFunction := by
  have h1 : ContDiff ℝ ∞ fun ζ : ℂ => ‖ζ‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun ζ : ℂ => ((‖ζ‖ ^ 2 - 1 : ℝ) : ℂ) +
      ((2 * Real.smoothTransition (5 - ‖ζ‖ ^ 2 / 4) * ζ.re : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (h1.sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (h1.div_const 4)))).mul Complex.reCLM.contDiff)).mul contDiff_const)
  have h3 : pairFunction = _ := funext fun ζ => Complex.mk_eq_add_mul_I _ _
  exact h3 ▸ h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {j : Fin n} {t₀ σ : ℝ}

/-- Off the binding the coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_roundMap (hσ : σ ≠ 0) {p : ℂ × ℝ} (hp : -40 < p.1.im) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun p : ℂ × ℝ => roundMap T j t₀ σ p.1 p.2) p := by
  have h : Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun p : ℂ × ℝ => roundMap T j t₀ σ p.1 p.2) p) :=
    injective_mfderiv_roundMap hσ hasFDerivAt_fst hasFDerivAt_snd hp fun v h1 h2 => Prod.ext h1 h2
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun q => contMDiff_roundMap q) ⟨h, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show (ℂ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3)
      (fun p : ℂ × ℝ => roundMap T j t₀ σ p.1 p.2) p).toLinearMap)) ?_).1 h
  simp [Complex.finrank_real_complex]

open Classical in
/-- The angle of the open book with two more binding circles. -/
def pairAngle (T : Knot.Tube L) (j : Fin n) (t₀ σ : ℝ) (ρ : M → ℂ) (x : M) : ℂ :=
  if h : x ∈ roundImage T j t₀ σ (ball 0 36) then
    ρ x * pairFunction h.choose / (‖pairFunction h.choose‖ : ℂ)
  else ρ x

variable {ρ : M → ℂ} {o : Manifold.Orientation (𝓡 3) M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- A point of a disc lies in the box. -/
theorem mem_pairBox {ζ : ℂ} (h : ‖ζ‖ < 36) : |ζ.re| ≤ 36 ∧ -40 < ζ.im :=
  ⟨(Complex.abs_re_le_norm ζ).trans h.le,
    by linarith [(abs_le.1 (Complex.abs_im_le_norm ζ)).1]⟩

/-- The angle in the coordinates. -/
theorem pairAngle_roundMap (h : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ : ℂ}
    (hζ : ‖ζ‖ < 36) (θ : ℝ) : pairAngle T j t₀ σ ρ (roundMap T j t₀ σ ζ θ) =
      Complex.exp (θ * Complex.I) * pairFunction ζ / (‖pairFunction ζ‖ : ℂ) := by
  have h1 : roundMap T j t₀ σ ζ θ ∈ roundImage T j t₀ σ (ball 0 36) :=
    ⟨ζ, mem_ball_zero_iff.2 hζ, θ, rfl⟩
  obtain ⟨h2, θ', h3⟩ := h1.choose_spec
  have h4 := mem_pairBox (mem_ball_zero_iff.1 h2)
  have h5 := mem_pairBox hζ
  rw [pairAngle, dif_pos h1, ((roundMap_eq_iff hσ hσ1 h4.1 h5.1 h4.2 h5.2).1 h3).1,
    h.angle_roundMap hσ h5.2]

/-- Far from the two new circles the angle does not change. -/
theorem pairAngle_eq (h : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {x : M}
    (hx : x ∉ roundImage T j t₀ σ (closedBall 0 (9 / 2))) : pairAngle T j t₀ σ ρ x = ρ x := by
  by_cases h1 : x ∈ roundImage T j t₀ σ (ball 0 36)
  · obtain ⟨ζ, hζ, θ, rfl⟩ := h1
    rw [mem_ball_zero_iff] at hζ
    have h2 : 9 / 2 < ‖ζ‖ := by
      by_contra! h3
      exact hx ⟨ζ, mem_closedBall_zero_iff.2 h3, θ, rfl⟩
    have h3 : 0 < ‖ζ‖ ^ 2 - 1 := by nlinarith
    rw [pairAngle_roundMap h hσ hσ1 hζ, h.angle_roundMap hσ (mem_pairBox hζ).2,
      pairFunction_of_le h2.le, Complex.norm_of_nonneg h3.le,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 h3.ne')]
  · exact dif_neg h1

/-- Off the new binding the angle is smooth and a point of the circle. -/
theorem contMDiffAt_pairAngle [T2Space M] (h : IsTurnedBook o T ρ H) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) {x : M} (hx : x ∉ L.carrier)
    (hx' : x ∉ roundImage T j t₀ σ {Complex.I, -Complex.I}) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (pairAngle T j t₀ σ ρ) x ∧ ‖pairAngle T j t₀ σ ρ x‖ = 1 := by
  by_cases h1 : x ∈ roundImage T j t₀ σ (ball 0 36)
  · obtain ⟨ζ, hζ, θ, rfl⟩ := h1
    have hζ' := mem_ball_zero_iff.1 hζ
    have h0 : pairFunction ζ ≠ 0 := fun h0 => hx' ⟨ζ, pairFunction_eq_zero_iff.1 h0, θ, rfl⟩
    constructor
    · have hΦ := isLocalDiffeomorphAt_roundMap (T := T) (j := j) (t₀ := t₀) (p := (ζ, θ)) hσ.ne'
        (mem_pairBox hζ').2
      have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => Complex.exp (p.2 * Complex.I) * pairFunction p.1 *
          (‖pairFunction p.1‖ : ℂ)⁻¹) (ζ, θ) := by
        have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => pairFunction p.1) (ζ, θ) :=
          contDiff_pairFunction.contDiffAt.comp _ contDiffAt_fst
        exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp (ζ, θ) contDiffAt_snd).mul
          contDiffAt_const).cexp.mul h3).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
            (h3.norm ℝ h0)).inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)))
      have h4 := hΦ.localInverse_left_inv hΦ.localInverse_mem_target
      have h5 := hΦ.localInverse_contMDiffAt
      refine (h2.contMDiffAt.comp_of_eq h5 h4).congr_of_eventuallyEq ?_
      have h6 : ∀ᶠ y in 𝓝 (roundMap T j t₀ σ ζ θ), (hΦ.localInverse y).1 ∈ ball (0 : ℂ) 36 :=
        (continuous_fst.continuousAt.comp h5.continuousAt).eventually_mem
          (isOpen_ball.mem_nhds (by rw [comp_apply, h4]; exact hζ))
      filter_upwards [h6, hΦ.localInverse_eventuallyEq_right] with y hy hy'
      conv_lhs => rw [← show roundMap T j t₀ σ _ _ = y from hy']
      exact pairAngle_roundMap h hσ hσ1 (mem_ball_zero_iff.1 hy) _
    · rw [pairAngle_roundMap h hσ hσ1 hζ', norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  · have h2 : x ∉ roundImage T j t₀ σ (closedBall 0 (9 / 2)) := fun ⟨ζ, hζ, θ, he⟩ =>
      h1 ⟨ζ, closedBall_subset_ball (by norm_num) hζ, θ, he⟩
    have h3 := (isCompact_roundImage T j t₀ σ (isCompact_closedBall (0 : ℂ) (9 / 2))).isClosed
    refine ⟨(h.contMDiffAt_angle x hx).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [h3.isOpen_compl.mem_nhds h2] with y hy
      exact pairAngle_eq h hσ hσ1 hy
    · rw [pairAngle_eq h hσ hσ1 h2]
      exact h.norm_angle x hx

/-- The turn of the pages keeps the points over a set. -/
theorem turn_mem_roundImage (h : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {O : Set ℂ}
    (hO : ∀ ζ ∈ O, ‖ζ‖ ≤ 36) (u : ℝ) {x : M} :
    H u x ∈ roundImage T j t₀ σ O ↔ x ∈ roundImage T j t₀ σ O := by
  have h1 : ∀ u x, x ∈ roundImage T j t₀ σ O → H u x ∈ roundImage T j t₀ σ O := by
    rintro u _ ⟨ζ, hζ, θ, rfl⟩
    have h2 := abs_le.1 ((Complex.abs_im_le_norm ζ).trans (hO ζ hζ))
    exact ⟨ζ, hζ, θ + u, (h.turn_roundMap hσ hσ1 (le_trans (by norm_num) h2.1) h2.2 u θ).symm⟩
  refine ⟨fun h2 => ?_, h1 u x⟩
  have h3 := h1 (-u) _ h2
  rwa [← h.map_add, neg_add_cancel, h.turn_zero] at h3

/-- The new angle grows with the time of the old turn. -/
theorem pairAngle_turn (h : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) (u : ℝ) {x : M}
    (hx : x ∉ L.carrier) : pairAngle T j t₀ σ ρ (H u x) =
      Complex.exp (u * Complex.I) * pairAngle T j t₀ σ ρ x := by
  by_cases h1 : x ∈ roundImage T j t₀ σ (ball 0 36)
  · obtain ⟨ζ, hζ, θ, rfl⟩ := h1
    rw [mem_ball_zero_iff] at hζ
    have h2 := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ.le)
    rw [h.turn_roundMap hσ hσ1 (le_trans (by norm_num) h2.1) h2.2, pairAngle_roundMap h hσ hσ1 hζ,
      pairAngle_roundMap h hσ hσ1 hζ, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  · have h2 := (turn_mem_roundImage h hσ hσ1
      (fun ζ hζ => (mem_ball_zero_iff.1 hζ).le) u).not.2 h1
    rw [pairAngle, dif_neg h2, pairAngle, dif_neg h1, h.angle_turn u hx, Circle.coe_exp]

/-- The new angle between the two new circles. -/
theorem pairAngle_pairPoint (h : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {m : ℂ}
    (hm : m ≠ 1) (h4 : ‖pairPoint m‖ ≤ 4) (θ : ℝ) :
    pairAngle T j t₀ σ ρ (roundMap T j t₀ σ (pairPoint m) θ) =
      Complex.exp (θ * Complex.I) * (m / (‖m‖ : ℂ)) := by
  have h1 : ‖pairPoint m - Complex.I‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (pairPoint_ne_I hm)))
  rw [pairAngle_roundMap h hσ hσ1 (h4.trans_lt (by norm_num)), pairFunction_pairPoint hm h4,
    norm_mul, Complex.norm_of_nonneg (sq_nonneg _), Complex.ofReal_mul, mul_div_assoc,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 h1)]

end FurtherProofs.ContactClass
