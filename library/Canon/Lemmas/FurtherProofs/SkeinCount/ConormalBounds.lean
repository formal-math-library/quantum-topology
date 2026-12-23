/-
The derivatives of a shifted conormal, in the coordinates of the end.
-/
import Canon.Lemmas.Geometry.Conifold.Conormal
import Canon.Lemmas.Geometry.Conifold.EndCoordinates

/-!
# The end of a shifted conormal

The point `(θ, exp (s + iφ))` of a shifted conormal, moved back by the Liouville flow for the time
`s`, tends to a unit conormal, with all derivatives in `(θ, φ, s)`.

## Main results

* `SkeinCount.derivBoundOn_unitConormalTorus`: the derivatives of the limit are bounded.
* `SkeinCount.derivBoundOn_deviation`: those of the difference decay.
* `SkeinCount.tendsto_end`: tori that come close to the shifted conormal have the same limit.
-/

open ConifoldTransition Filter Real Set
open scoped ContDiff Topology

noncomputable section

namespace SkeinCount

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- The derivatives of a smooth function of two angles are bounded. -/
theorem derivBoundOn_of_periodic {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ × ℝ → W} (hf : ContDiff ℝ ∞ f) (h1 : Function.Periodic f (2 * π, 0, 0))
    (h2 : Function.Periodic f (0, 2 * π, 0)) (h3 : ∀ t, Function.Periodic f (0, 0, t)) (N : ℕ) :
    DerivBoundOn N (fun _ => 1) f univ := by
  have hI (t : ℝ) : t - toIcoDiv two_pi_pos 0 t * (2 * π) ∈ Icc 0 (2 * π) := by
    have h := toIcoMod_mem_Ico two_pi_pos 0 t
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
    exact Ico_subset_Icc_self h
  exact DerivBoundOn.of_invariant isOpen_univ hf.contDiffOn (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_singleton))
    (subset_univ (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π) ×ˢ {(0 : ℝ)})) fun x _ =>
      ⟨_, ⟨by simpa using hI x.1, by simpa using hI x.2.1, by simp⟩,
        ((h1.zsmul (toIcoDiv two_pi_pos 0 x.1)).add_period
          (h2.zsmul (toIcoDiv two_pi_pos 0 x.2.1))).add_period (h3 x.2.2)⟩

variable (hF : IsKnotFrame γ T e₁ e₂)

include hF

/-- The derivatives of the unit conormal are bounded. -/
theorem derivBoundOn_unitConormalTorus (N : ℕ) : DerivBoundOn N (fun _ => 1)
    (fun x : ℝ × ℝ × ℝ => unitConormalTorus γ e₁ e₂ (x.1, x.2.1)) univ := by
  have h := hF.unitConormalTorus_facts.1
  exact derivBoundOn_of_periodic
    (hF.contDiff_unitConormalTorus.comp (contDiff_fst.prodMk contDiff_snd.fst))
    (fun x => by simpa using (h x.1 x.2.1).1) (fun x => by simpa using (h x.1 x.2.1).2)
    (fun t x => by simp) N

/-- The deviation of the shifted conormal from the unit conormal decays. -/
theorem derivBoundOn_deviation (c : ℝ) (N : ℕ) : DerivBoundOn N (fun x => exp (-x.2.2))
    (fun x : ℝ × ℝ × ℝ => exp (-x.2.2) • ((0 : EuclideanSpace ℝ (Fin 4)), c • T x.1)) univ := by
  let ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((0 : EuclideanSpace ℝ (Fin 4)), c • T x.1) :=
    contDiff_const.prodMk ((hF.contDiff_tangent.comp contDiff_fst).const_smul c)
  have h := (DerivBoundOn.exp_clm ℓ N univ).bilinear isOpen_univ subset_rfl
    (ContinuousLinearMap.lsmul ℝ ℝ) ℓ.contDiff.exp.contDiffOn hT.contDiffOn
    (fun x _ => (exp_pos _).le) (fun _ _ => zero_le_one)
    (derivBoundOn_of_periodic hT (fun x => by simp [hF.periodic_tangent x.1]) (fun x => by simp)
      (fun t x => by simp) N)
  simpa [ℓ] using h

omit hF in
/-- The end of a torus that comes close to a shifted conormal: moved back by the Liouville flow, it
tends to the unit conormal. -/
theorem tendsto_end {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    {c δ C θ φ : ℝ} (hδ : 0 < δ) (hG : ∀ s : ℝ, 0 ≤ s →
      ‖liouvilleFlow (-s) (G (θ, Complex.exp (s + φ * Complex.I)) -
        displacedTorus γ T e₁ e₂ c (θ, Complex.exp (s + φ * Complex.I)))‖ ≤ C * exp (-δ * s)) :
    Tendsto (fun s : ℝ => liouvilleFlow (-s) (G (θ, Complex.exp (s + φ * Complex.I)))) atTop
      (𝓝 (unitConormalTorus γ e₁ e₂ (θ, φ))) := by
  have h1 : Tendsto (fun s : ℝ => C * exp (-δ * s)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos hδ))).const_mul C
  have h2 : Tendsto (fun s : ℝ => exp (-s) • ((0 : EuclideanSpace ℝ (Fin 4)), c • T θ)) atTop
      (𝓝 0) := by
    rw [← zero_smul ℝ ((0 : EuclideanSpace ℝ (Fin 4)), c • T θ)]
    exact (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const _
  have h3 := ((squeeze_zero_norm' ((eventually_ge_atTop 0).mono hG) h1).add h2).add_const
    (unitConormalTorus γ e₁ e₂ (θ, φ))
  have hl (s : ℝ) (a b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      liouvilleFlow s (a - b) = liouvilleFlow s a - liouvilleFlow s b := by
    simp [liouvilleFlow, smul_sub]
  rw [zero_add, zero_add] at h3
  refine h3.congr fun s => ?_
  rw [hl, ← IsKnotFrame.displacedTorus_deviation (γ := γ) (e₁ := e₁) (e₂ := e₂) c θ φ s,
    sub_add_sub_cancel, sub_add_cancel]

end SkeinCount
