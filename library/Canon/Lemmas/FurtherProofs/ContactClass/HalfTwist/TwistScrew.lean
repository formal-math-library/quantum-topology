/-
Half twists as a screw between the two strands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Zeros
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Half twists as a screw

After `m` half twists the function is `exp (i τ) (z ^ 2 - 1)` in new coordinates of the box, with
times `τ` from below `0` to beyond `2 π m`: the pages make a screw about the two new strands.

## Main results

* `HalfTwist.IsTwistBox.exists_screw`: the new coordinates.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

namespace IsTwist

variable {m : ℕ} {ε : ℝ} {χ a : ℝ → ℝ} (h : IsTwist m ε χ a)

include h

/-- The angle of the new strands grows with the time. -/
theorem exists_homeomorph : ∃ b : ℝ ≃ₜ ℝ, (∀ t, b t = t + a t) ∧ ContDiff ℝ ∞ b.symm := by
  have hd : ∀ t, HasDerivAt (fun t => t + a t) (1 + deriv a t) t := fun t =>
    (hasDerivAt_id t).add (h.contDiff_angle.differentiable (by simp) t).hasDerivAt
  have hs : StrictMono fun t => t + a t := strictMono_id.add_monotone h.monotone_angle
  have hc : Continuous fun t => t + a t := continuous_id.add h.contDiff_angle.continuous
  have ha : ∀ t, 0 ≤ a t ∧ a t ≤ m * (2 * Real.pi) := fun t => by
    constructor
    · rw [← h.angle_eq_zero _ (min_le_right t (-(ε / 2)))]
      exact h.monotone_angle (min_le_left _ _)
    · rw [← h.angle_eq _ (le_max_right t (ε / 2))]
      exact h.monotone_angle (le_max_left _ _)
  have hsur : Surjective fun t => t + a t := hc.surjective
    (tendsto_atTop_mono (fun t => le_add_of_nonneg_right (ha t).1) tendsto_id)
    (tendsto_atBot_mono (fun t => add_le_add_right (ha t).2 t)
      (tendsto_atBot_add_const_right _ _ tendsto_id))
  let b : ℝ ≃ₜ ℝ := (hs.orderIsoOfSurjective _ hsur).toHomeomorph
  exact ⟨b, fun t => rfl, b.contDiff_symm_deriv (f' := fun t => 1 + deriv a t)
    (fun t => by linarith [h.monotone_angle.deriv_nonneg (x := t)]) hd
    (contDiff_id.add h.contDiff_angle)⟩

/-- **The screw coordinates.** -/
theorem exists_screwDiffeomorph : ∃ S : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ),
    ∀ p, S (p.1 + a p.1, p.2) = strandTurn a p := by
  obtain ⟨b, hb, hbs⟩ := h.exists_homeomorph
  have he : ∀ c : ℝ, ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((c * a t : ℝ) * Complex.I) := fun c =>
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h.contDiff_angle)).mul
      contDiff_const).cexp
  have hinv : ∀ t : ℝ, Complex.exp ((1 / 2 * a t : ℝ) * Complex.I) *
      Complex.exp ((-1 / 2 * a t : ℝ) * Complex.I) = 1 := fun t => by
    rw [← Complex.exp_add, Complex.exp_eq_one_iff]
    exact ⟨0, by push_cast; ring⟩
  refine ⟨{ toFun := fun q =>
              (b.symm q.1, q.2 * Complex.exp ((1 / 2 * a (b.symm q.1) : ℝ) * Complex.I))
            invFun := fun p => (b p.1, p.2 * Complex.exp ((-1 / 2 * a p.1 : ℝ) * Complex.I))
            left_inv := fun q => ?_
            right_inv := fun p => ?_
            contMDiff_toFun := ?_
            contMDiff_invFun := ?_ }, fun p => ?_⟩
  · refine Prod.ext (b.apply_symm_apply _) ?_
    dsimp only
    rw [mul_assoc, hinv, mul_one]
  · refine Prod.ext (b.symm_apply_apply _) ?_
    dsimp only
    rw [b.symm_apply_apply, mul_assoc, mul_comm (Complex.exp _), hinv, mul_one]
  · exact ((hbs.comp contDiff_fst).prodMk
      (contDiff_snd.mul ((he _).comp (hbs.comp contDiff_fst)))).contMDiff
  · have hbs' : ContDiff ℝ ∞ b := by
      rw [show ⇑b = fun t => t + a t from funext hb]
      exact contDiff_id.add h.contDiff_angle
    exact ((hbs'.comp contDiff_fst).prodMk (contDiff_snd.mul ((he _).comp contDiff_fst))).contMDiff
  · have h1 : b.symm (p.1 + a p.1) = p.1 := by rw [← hb, b.symm_apply_apply]
    show (b.symm (p.1 + a p.1), p.2 * Complex.exp ((1 / 2 * a (b.symm (p.1 + a p.1)) : ℝ) *
      Complex.I)) = strandTurn a p
    rw [h1, strandTurn, one_div_mul_eq_div]

end IsTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε : ℝ} {χ a : ℝ → ℝ}

/-- **Half twists make a screw.**  In suitable coordinates the function after `m` half twists is
`exp (i τ) (z ^ 2 - 1)` for times from `-ε` to `2 π m + ε`. -/
theorem IsTwistBox.exists_screw (hΦ : IsTwistBox o s Φ ε) (h : IsTwist m ε χ a) :
    ∃ Ψ : ℝ × ℂ → M, (∀ p, Ψ (p.1 + a p.1, p.2) = Φ (strandTurn a p)) ∧
      (∀ q ∈ Ioo (-ε) (m * (2 * Real.pi) + ε) ×ˢ {z : ℂ | ‖z ^ 2 - 1‖ < 3},
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ q ∧
          twist χ a s Φ ε (Ψ q) = Complex.exp (q.1 * Complex.I) * (q.2 ^ 2 - 1)) ∧
      InjOn Ψ (Ioo (-ε) (m * (2 * Real.pi) + ε) ×ˢ {z : ℂ | ‖z ^ 2 - 1‖ < 3}) := by
  obtain ⟨S, hS⟩ := h.exists_screwDiffeomorph
  obtain ⟨b, hb, -⟩ := h.exists_homeomorph
  have key : ∀ q ∈ Ioo (-ε) (m * (2 * Real.pi) + ε) ×ˢ {z : ℂ | ‖z ^ 2 - 1‖ < 3},
      S q ∈ box ε ∧ twistModel χ a (S q) = Complex.exp (q.1 * Complex.I) * (q.2 ^ 2 - 1) := by
    rintro ⟨τ, z⟩ ⟨hτ, hz : ‖z ^ 2 - 1‖ < 3⟩
    obtain ⟨t, rfl⟩ : ∃ t, t + a t = τ := ⟨b.symm τ, by rw [← hb, b.apply_symm_apply]⟩
    have hε := hΦ.pos
    have ht : t ∈ Ioo (-ε) ε := by
      constructor
      · by_contra! h1
        have := h.angle_eq_zero t (h1.trans (neg_le_neg (half_le_self hε.le)))
        exact hτ.1.not_ge (add_le_of_le_of_nonpos h1 this.le)
      · by_contra! h1
        have := h.angle_eq t ((half_le_self hε.le).trans h1)
        linarith [hτ.2]
    have hz4 : ‖z‖ < 4 := by
      have h1 := norm_add_le (z ^ 2 - 1) 1
      rw [sub_add_cancel, norm_one, norm_pow] at h1
      nlinarith [norm_nonneg z]
    have hS' : S (t + a t, z) = strandTurn a (t, z) := hS (t, z)
    have hsq : (strandTurn a (t, z)).2 ^ 2 = z ^ 2 * Complex.exp (a t * Complex.I) := by
      rw [strandTurn, mul_pow, exp_half_sq]
    refine ⟨hS' ▸ strandTurn_mem_box a ⟨ht, mem_ball_zero_iff.2 hz4⟩, ?_⟩
    have h5 : ‖(strandTurn a (t, z)).2 ^ 2 - 1‖ ≤ 5 := by
      have h1 : z ^ 2 * Complex.exp (a t * Complex.I) - 1 =
          (z ^ 2 - 1) * Complex.exp (a t * Complex.I) + Complex.exp (a t * Complex.I) - 1 := by ring
      have h2 : ‖Complex.exp (a t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [hsq, h1]
      refine (norm_sub_le _ _).trans ?_
      have h3 := norm_add_le ((z ^ 2 - 1) * Complex.exp (a t * Complex.I))
        (Complex.exp (a t * Complex.I))
      rw [norm_mul, h2, mul_one] at h3
      rw [norm_one]
      linarith
    rw [hS', h.twistModel_eq h5, hsq]
    show Complex.exp (t * Complex.I) * (z ^ 2 * Complex.exp (a t * Complex.I) -
      Complex.exp (a t * Complex.I)) = Complex.exp ((t + a t : ℝ) * Complex.I) * (z ^ 2 - 1)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  refine ⟨Φ ∘ S, fun p => congrArg Φ (hS p), fun q hq => ?_, fun q hq q' hq' he => ?_⟩
  · obtain ⟨h1, h2⟩ := key q hq
    exact ⟨(S.isLocalDiffeomorph q).comp _ _ (hΦ.isLocalDiffeomorphAt _ h1),
      (hΦ.twist_apply χ a h1).trans h2⟩
  · exact S.injective (hΦ.injOn (key q hq).1 (key q' hq').1 he)

end FurtherProofs.ContactClass.HalfTwist
