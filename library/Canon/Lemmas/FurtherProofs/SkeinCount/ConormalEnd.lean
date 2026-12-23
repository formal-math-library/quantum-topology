/-
The ends of the deformed conormals of a knot.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalFrame
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusPoint

/-!
# The ends of the Lagrangians of a knot

## Main results

* `Supplements.IsTorusDeformation.tendsto_liouvilleFlow`: the limits at infinity.
* `Supplements.IsTorusDeformation.exists_pos_le_norm`: the tori stay away from the sphere.
* `SkeinCount.IsKnotLagrangian.eq_curve`: the Lagrangian determines its knot.
-/

open ConifoldTransition Filter Supplements Real Set SkeinCount
open scoped ContDiff Topology

noncomputable section

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ w T N N' : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {u : ℝ}

namespace Supplements.IsTorusDeformation

variable (h : IsTorusDeformation η γ δ C F)

include h

/-- The frame of the knot of a deformation. -/
theorem exists_isKnotFrame : ∃ (T N N' : ℝ → EuclideanSpace ℝ (Fin 4)) (c : ℝ), 0 < c ∧
    IsKnotFrame γ T N N' ∧
      (∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, N t, N' t]) ∧
      F 0 = displacedTorus γ T N N' c :=
  h.isShiftedConormal.exists_isKnotFrame

/-- The tori of the deformation approach the conormal exponentially. -/
theorem norm_sub_le (hu : u ∈ Icc (0 : ℝ) 1) (θ φ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖liouvilleFlow (-s) (F u (θ, Complex.exp (s + φ * Complex.I)) -
      F 0 (θ, Complex.exp (s + φ * Complex.I)))‖ ≤ C 0 * exp (-δ * s) := by
  simpa only [norm_iteratedFDeriv_zero] using h.norm_le 0 u hu θ φ s hs

/-- Moved back by the Liouville flow, the end of each torus tends to the unit conormal. -/
theorem tendsto_liouvilleFlow (hu : u ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (h0 : F 0 = displacedTorus γ T N N' c) (θ φ : ℝ) :
    Tendsto (fun s : ℝ => liouvilleFlow (-s) (F u (θ, Complex.exp (s + φ * Complex.I)))) atTop
      (𝓝 (γ θ, cos φ • N θ + sin φ • N' θ)) :=
  tendsto_end h.rate_pos fun _ hs => h0 ▸ h.norm_sub_le hu θ φ hs

/-- The base points of the end tend to the knot. -/
theorem tendsto_fst (hu : u ∈ Icc (0 : ℝ) 1) (θ φ : ℝ) :
    Tendsto (fun s : ℝ => (F u (θ, Complex.exp (s + φ * Complex.I))).1) atTop (𝓝 (γ θ)) := by
  obtain ⟨T, N, N', c, -, -, -, h0⟩ := h.exists_isKnotFrame
  exact (h.tendsto_liouvilleFlow hu h0 θ φ).fst_nhds

/-- **All tori of a deformation stay away from the sphere.** -/
theorem exists_pos_le_norm : ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ε ≤ ‖(F u x).2‖ := by
  obtain ⟨T, N, N', c, -, hF, -, h0⟩ := h.exists_isKnotFrame
  obtain ⟨S, hS0, hS⟩ : ∃ S, 0 ≤ S ∧ ∀ s ≥ S, C 0 * exp (-δ * s) ≤ 1 / 2 := by
    have ht : Tendsto (fun s => C 0 * exp (-δ * s)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_neg_of_pos h.rate_pos))).const_mul (C 0)
    obtain ⟨S, hS⟩ := eventually_atTop.1 (ht.eventually_le_const one_half_pos)
    exact ⟨max S 0, le_max_right _ _, fun s hs => hS s (le_of_max_le_left hs)⟩
  obtain ⟨y, hyK, hy⟩ := (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_closedBall (0 : ℂ) (exp S)))).exists_isMinOn (s := Icc (0 : ℝ) 1 ×ˢ
      Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall (0 : ℂ) (exp S))
    ⟨(0, 0, 0), by simp [two_pi_pos.le, (exp_pos S).le]⟩ h.contDiff.continuous.snd.norm.continuousOn
  refine ⟨min (1 / 2) ‖(F y.1 y.2).2‖, lt_min one_half_pos
    (norm_pos_iff.2 (h.mem_cotangentSphere _ hyK.1 _).2), fun u hu ⟨t, v⟩ => ?_⟩
  by_cases hv : ‖v‖ ≤ exp S
  · refine (min_le_right _ _).trans ?_
    have hp : Function.Periodic (fun t => F u (t, v)) (2 * π) :=
      fun t => (h.isProperSolidTorus u hu).2.1 t v
    obtain ⟨t', ht, ht'⟩ := hp.exists_mem_Ico₀ two_pi_pos t
    have h1 := isMinOn_iff.1 hy (u, t', v) ⟨hu, Ico_subset_Icc_self ht, by simpa using hv⟩
    exact h1.trans_eq (congrArg (fun a => ‖a.2‖) ht').symm
  · refine (min_le_left _ _).trans ?_
    have hv0 : v ≠ 0 := fun h => hv (by simp [h, (exp_pos S).le])
    have hs : S ≤ log ‖v‖ := (le_log_iff_exp_le (norm_pos_iff.2 hv0)).2 (not_le.1 hv).le
    have he : Complex.exp (log ‖v‖ + Complex.arg v * Complex.I) = v := Complex.exp_log hv0
    have h1 := (norm_snd_le _).trans ((h.norm_sub_le hu t (Complex.arg v) (hS0.trans hs)).trans
      (hS _ hs))
    rw [he] at h1
    have h2 : ‖v‖ ≤ ‖(F 0 (t, v)).2‖ := by
      have h3 := hF.norm_sq_displacedTorus_snd c (t, v)
      rw [h0]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (h3 ▸ le_add_of_nonneg_left (sq_nonneg c))
    have h4 : ‖(F u (t, v)).2 - (F 0 (t, v)).2‖ ≤ ‖v‖ / 2 := by
      have h5 : ‖v‖ = exp (log ‖v‖) := (exp_log (norm_pos_iff.2 hv0)).symm
      have h6 : ‖exp (-log ‖v‖) • ((F u (t, v)).2 - (F 0 (t, v)).2)‖ ≤ 1 / 2 := h1
      rw [norm_smul, norm_of_nonneg (exp_pos _).le, exp_neg, ← h5, inv_mul_le_iff₀
        (norm_pos_iff.2 hv0)] at h6
      linarith
    have h7 := norm_sub_norm_le (F 0 (t, v)).2 (F u (t, v)).2
    rw [norm_sub_rev] at h7
    have h8 : 1 ≤ ‖v‖ := (one_le_exp hS0).trans (not_le.1 hv).le
    linarith

end Supplements.IsTorusDeformation

namespace SkeinCount

/-- The last torus of a deformation is the Lagrangian of its knot, for the framings that its
coordinates belong to. -/
theorem IsConormalDeformation.exists_isKnotLagrangian (h : IsConormalDeformation η γ δ C F)
    (hη : IsKahlerForm η) (hinf : IsAsymptoticToConeForm η)
    (hw : ∀ t, ∃ r b : ℝ, 0 < r ∧
      w t = r • ((F 0 (t, 1)).2 - (F 0 (t, 0)).2) + b • deriv γ t) :
    ∃ i, IsKnotLagrangian η γ w i := by
  refine ⟨fun m => conifoldMap (F 1 (torusCoord 0 m)), hη, hinf, δ, C, F, h, hw, fun x => ?_⟩
  obtain ⟨k, hk⟩ := torusPoint_eq_iff.1 (torusPoint_torusCoord 0 (torusPoint x)).symm
  have hp : Function.Periodic (fun t => F 1 (t, x.2)) (2 * π) :=
    fun t => (h.isProperSolidTorus 1 (by simp)).2.1 t x.2
  show _ = conifoldMap (F 1 (torusCoord 0 (torusPoint x)))
  rw [hk]
  exact congrArg conifoldMap (by simpa [Prod.add_def] using (hp.int_mul k x.1).symm)

namespace IsKnotLagrangian

variable {i : thickening Homfly.Annulus.region → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
  (h : IsKnotLagrangian η γ w i)

include h

/-- The points of the Lagrangian lie in the resolved conifold, off the zero section. -/
theorem mem (m : thickening Homfly.Annulus.region) : i m ∈ resolvedConifold \ zeroSection := by
  obtain ⟨-, -, δ, C, F, h, -, hi⟩ := h
  obtain ⟨x, rfl⟩ := torusPoint_surjective m
  have hm := h.mem_cotangentSphere 1 (by simp) x
  exact hi x ▸ conifoldMap_mem hm.1 hm.2

/-- The Lagrangian is a properly embedded solid torus. -/
theorem isProperSolidTorus : IsProperSolidTorus fun x => i (torusPoint x) := by
  obtain ⟨-, -, δ, C, F, h, -, hi⟩ := h
  exact (funext hi : _ = fun x => i (torusPoint x)) ▸ isProperSolidTorus_conifoldMap
    (h.isProperSolidTorus 1 (by simp)) (h.mem_cotangentSphere 1 (by simp))

/-- The solid torus is an immersed Lagrangian. -/
theorem isLagrangianImmersion :
    IsLagrangianImmersion resolvedConifoldTangent η fun x => i (torusPoint x) := by
  obtain ⟨hη, -, δ, C, F, h, -, hi⟩ := h
  exact (funext hi : _ = fun x => i (torusPoint x)) ▸ isLagrangianImmersion_conifoldMap
    hη (by simpa using h.isLagrangianImmersion 1 (by simp)) (h.mem_cotangentSphere 1 (by simp))

/-- The Lagrangian is asymptotic to the unit conormal of its knot. -/
theorem isAsymptoticToConeInConifold :
    IsAsymptoticToConeInConifold (unitConormal γ) fun x => i (torusPoint x) := by
  obtain ⟨-, -, δ, C, F, h, -, hi⟩ := h
  exact ⟨F 1, (IsTorusDeformation.of_isConormalDeformation h).isAsymptoticToCone (by simp), 0,
    fun x _ => hi x⟩

/-- **The Lagrangian determines its framed knot**, up to the length and the tangential part of the
framing. -/
theorem eq_curve {η' : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {γ' w' : ℝ → EuclideanSpace ℝ (Fin 4)} (h' : IsKnotLagrangian η' γ' w' i) :
    γ = γ' ∧ ∀ t, ∃ r b : ℝ, 0 < r ∧ w t = r • w' t + b • deriv γ t := by
  obtain ⟨-, -, δ, C, F, h, hw, hi⟩ := h
  obtain ⟨-, -, δ', C', F', h', hw', hi'⟩ := h'
  replace h := IsTorusDeformation.of_isConormalDeformation h
  replace h' := IsTorusDeformation.of_isConormalDeformation h'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have he : F 1 = F' 1 := funext fun x => injOn_conifoldMap (h.mem_cotangentSphere 1 h1 x)
    (h'.mem_cotangentSphere 1 h1 x) ((hi x).trans (hi' x).symm)
  obtain ⟨T, N, N', c, -, -, -, h0⟩ := h.exists_isKnotFrame
  obtain ⟨T', M, M', c', -, -, -, h0'⟩ := h'.exists_isKnotFrame
  have hγ : γ = γ' := funext fun t =>
    tendsto_nhds_unique (h.tendsto_fst h1 t 0) (he ▸ h'.tendsto_fst h1 t 0)
  subst hγ
  refine ⟨rfl, fun t => ?_⟩
  have hM := h'.tendsto_liouvilleFlow h1 h0' t 0
  rw [← he] at hM
  have hN : N t = M t := by simpa using tendsto_nhds_unique (h.tendsto_liouvilleFlow h1 h0 t 0) hM
  obtain ⟨r, b, hr, h2⟩ := hw t
  obtain ⟨r', b', hr', h3⟩ := hw' t
  refine ⟨r / r', b - r / r' * b', div_pos hr hr', ?_⟩
  rw [h2, h3, h0, h0']
  simp only [displacedTorus, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    one_smul, zero_smul, add_zero, add_sub_cancel_left, hN]
  match_scalars
  · field_simp
  · ring

end IsKnotLagrangian

end SkeinCount
