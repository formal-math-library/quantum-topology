/-
The cobordism of two discs with half-twisted bands and the critical points of the time on it.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.EulerSquareRoot
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Boundary
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Pages
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RisingCurves

/-!
# Two discs with bands as a link cobordism

The surface of two discs with an odd number `k` of half-twisted bands is a cobordism from the empty
link to a torus knot.  The time on it has no local maximum.

## Main results

* `FurtherProofs.HaydenSundberg.exists_bandCobordism`.
* `FurtherProofs.HaydenSundberg.hasPosHessian_of_isBandSurface`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Asymptotics Lasagna.GlTwo AlgebraicTopology
open Braid.ClosedBraid (cyl contDiff_cyl)

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ}

/-- The level `-4` is empty. -/
theorem isLevelLink_empty (hk0 : k ≠ 0) {n : ℕ} [IsEmpty (Fin n)] (E : Knot.Link 𝓘(ℝ, E3) E3 n) :
    (bandFamily hk0).IsLevelLink (-4) ⟨n, E⟩ := by
  refine ⟨?_, fun _ _ _ i => isEmptyElim (α := Fin n) i⟩
  have h1 : ∀ x : E3, bandEq k (-4, x) ≠ 0 := fun x h => by
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_pageCoord_le_one h))).2
    have h3 : x 0 ^ 2 + x 1 ^ 2 - -4 ≤ 1 := h2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h2 : E.carrier = ∅ := iUnion_of_empty _
  rw [h2]
  exact (eq_empty_of_forall_notMem h1).symm

/-- The points of a cobordism are those of two discs with `k` bands. -/
def IsBandSurface (k : ℕ) {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, E3) E3 n₀}
    {L₁ : Knot.Link 𝓘(ℝ, E3) E3 n₁} (S : Knot.LinkCobordism L₀ L₁) : Prop :=
  ∀ x t, (x, t) ∈ S.carrier ↔ bandEq k (levelTime t, x) = 0

/-- **The surface of two discs with `k` half-twisted bands.** -/
theorem exists_bandCobordism (hk : Odd k) {n : ℕ} [IsEmpty (Fin n)]
    (E : Knot.Link 𝓘(ℝ, E3) E3 n) :
    ∃ S : Knot.LinkCobordism E (bandKnot hk), IsBandSurface k S := by
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism (isTransversal_levelTime hk.pos.ne')
    (L := ⟨n, E⟩) (M := ⟨1, bandKnot hk⟩) (levelTime_zero ▸ isLevelLink_empty hk.pos.ne' E)
    (levelTime_one ▸ isLevelLink_bandKnot hk hk.pos.ne')
  exact ⟨S, fun x t => by rw [hS.1]; rfl⟩

theorem differentiable_levelTime : Differentiable ℝ levelTime :=
  contDiff_levelTime.differentiable (by simp)

theorem differentiable_bandRoot (θ : ℝ) : Differentiable ℝ fun t => bandRoot k t θ :=
  ((Complex.ofRealCLM.differentiable.comp ((contDiff_restTime.differentiable (by simp)).comp
    (differentiable_levelTime.sub_const 2))).mul_const _).sub_const 1

/-- A differentiable function changes by `O(τ²)` along `t + τ²`. -/
theorem isBigO_comp_add_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : Differentiable ℝ f) (t : ℝ) :
    (fun τ : ℝ => f (t + τ ^ 2) - f t) =O[𝓝[>] 0] fun τ => τ ^ 2 := by
  have h : Tendsto (fun τ : ℝ => t + τ ^ 2) (𝓝[>] 0) (𝓝 t) := by
    have : Tendsto (fun τ : ℝ => t + τ ^ 2) (𝓝 0) (𝓝 (t + 0 ^ 2)) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact ((hf t).hasFDerivAt.isBigO_sub.comp_tendsto h).congr_right fun τ => add_sub_cancel_left _ _

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Knot.Link 𝓘(ℝ, E3) E3 n₁}
  {S : Knot.LinkCobordism L₀ L₁}

/-- **The time has no local maximum on two discs with bands.** -/
theorem hasPosHessian_of_isBandSurface (hS : IsBandSurface k S) : S.HasPosHessian := by
  refine hasPosHessian_of_forall_rising fun ⟨x, t⟩ hp => ?_
  obtain ⟨ht, θ, -, ζ, hζ, rfl⟩ := exists_pagePoint_eq ((hS _ _).1 hp)
  choose ζ' hζ' hle using fun τ : ℝ => exists_sq_eq_norm_sub_sq_le (bandRoot k (t + τ ^ 2) θ) ζ
  have ht' : ∀ τ : ℝ, 1 / 2 ≤ t + τ ^ 2 := fun τ => by nlinarith [sq_nonneg τ]
  refine ⟨fun τ => (pagePoint (t + τ ^ 2) θ (ζ' τ), t + τ ^ 2), ?_,
    .of_forall fun τ => ⟨(hS _ _).2 (bandEq_pagePoint (ht' τ) (hζ' τ)), le_rfl⟩⟩
  have hsq : (fun τ : ℝ => τ ^ 2) =O[𝓝[>] 0] fun τ => τ := by
    simpa using ((isLittleO_pow_id (𝕜 := ℝ) one_lt_two).isBigO).mono nhdsWithin_le_nhds
  have hlevel := isBigO_comp_add_sq differentiable_levelTime t
  have hroot : (fun τ => ζ' τ - ζ) =O[𝓝[>] 0] fun τ => τ := by
    refine IsBigO.of_norm_left (IsBigO.of_pow two_ne_zero ?_)
    refine IsBigO.trans (IsBigO.of_bound 1 (.of_forall fun τ => ?_))
      (isBigO_comp_add_sq (differentiable_bandRoot (k := k) θ) t)
    rw [Pi.pow_apply, norm_pow, norm_norm, one_mul, ← hζ]
    exact hle τ
  have hre : (fun τ => (ζ' τ).re - ζ.re) =O[𝓝[>] 0] fun τ => τ :=
    (IsBigO.of_bound 1 (.of_forall fun τ => by
      rw [one_mul, ← Complex.sub_re]; exact Complex.abs_re_le_norm _)).trans hroot
  have him : (fun τ => -(ζ' τ).im - -ζ.im) =O[𝓝[>] 0] fun τ => τ :=
    (IsBigO.of_bound 1 (.of_forall fun τ => by
      rw [one_mul, ← neg_sub', norm_neg, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _)).trans hroot
  have hrad : (fun τ => √(levelTime (t + τ ^ 2) + (ζ' τ).re) - √(levelTime t + ζ.re))
      =O[𝓝[>] 0] fun τ => τ := by
    have hsum : (fun τ => levelTime (t + τ ^ 2) + (ζ' τ).re - (levelTime t + ζ.re))
        =O[𝓝[>] 0] fun τ => τ := ((hlevel.trans hsq).add hre).congr_left fun τ => by ring
    obtain ⟨h0, h1⟩ := levelTime_add_re_nonneg ht hζ
    rcases h0.eq_or_lt with h0 | h0
    · have hl := h1 h0.symm
      rw [← h0, Real.sqrt_zero]
      simp only [sub_zero]
      refine IsBigO.of_pow two_ne_zero (hlevel.congr' ?_ .rfl)
      have hlt : ∀ᶠ τ : ℝ in 𝓝[>] 0, levelTime (t + τ ^ 2) < 2 := by
        have : Tendsto (fun τ : ℝ => levelTime (t + τ ^ 2)) (𝓝 0) (𝓝 (levelTime (t + 0 ^ 2))) :=
          Continuous.tendsto (contDiff_levelTime.continuous.comp (by fun_prop)) 0
        rw [zero_pow two_ne_zero, add_zero, hl] at this
        exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds two_pos))
      filter_upwards [hlt] with τ hτ
      rw [Pi.pow_apply, re_eq_zero_of_sq_eq_neg_one ((hζ' τ).trans (bandRoot_of_levelTime_le hτ.le)),
        add_zero, Real.sq_sqrt (levelTime_nonneg (ht' τ)), hl, sub_zero]
    · have ht : Tendsto (fun τ => levelTime (t + τ ^ 2) + (ζ' τ).re) (𝓝[>] 0)
          (𝓝 (levelTime t + ζ.re)) := by
        simpa using (hsum.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const
          (levelTime t + ζ.re)
      exact ((Real.hasDerivAt_sqrt h0.ne').hasFDerivAt.isBigO_sub.comp_tendsto ht).trans hsum
  have hpair := hrad.prod_left him
  have htend : Tendsto (fun τ => (√(levelTime (t + τ ^ 2) + (ζ' τ).re), -(ζ' τ).im)) (𝓝[>] 0)
      (𝓝 (√(levelTime t + ζ.re), -ζ.im)) := by
    simpa using (hpair.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const
      (√(levelTime t + ζ.re), -ζ.im)
  have hcyl : Differentiable ℝ fun p : ℝ × ℝ => cyl p θ :=
    (contDiff_cyl contDiff_id contDiff_const).differentiable (by simp)
  exact (((hcyl _).hasFDerivAt.isBigO_sub.comp_tendsto htend).trans hpair).prod_left
    (hsq.congr_left fun τ => (add_sub_cancel_left _ _).symm)

end FurtherProofs.HaydenSundberg

end
