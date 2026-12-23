/-
Charts of a surface around a plane disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CurveChart

/-!
# Charts around a disc

A surface is the middle plane of a chart of a cylinder.  Then a chart of all of three-space which
straightens the surface shows the inner part of the middle disc inside the unit ball.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isSurfaceChart_disc`: the chart.
-/

open Set Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Three-space as a plane times a line, stretched by `a` and `b`. -/
private def cylinderAxes {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (⟨a * v 0, a * v 1⟩, b * v 2)
      invFun := fun q => !₂[a⁻¹ * q.1.re, a⁻¹ * q.1.im, b⁻¹ * q.2]
      map_add' := fun v w => Prod.ext (Complex.ext (by simp [mul_add]) (by simp [mul_add]))
        (by simp [mul_add])
      map_smul' := fun c v => Prod.ext (Complex.ext (by simp [mul_left_comm])
        (by simp [mul_left_comm])) (by simp [mul_left_comm])
      left_inv := fun v => by ext i; fin_cases i <;> simp [ha, hb]
      right_inv := fun q => Prod.ext (Complex.ext (by simp [ha]) (by simp [ha])) (by simp [hb]) }

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {k : M → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) M} {R δ : ℝ}

/-- **A chart around a disc of a surface.** -/
theorem exists_isSurfaceChart_disc (o : Manifold.Orientation (𝓡 3) M)
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hs : ∀ q ∈ e.source, SignType.sign (k (e q)) = SignType.sign q.2) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hsub : closedBall (0 : ℂ) (R + δ) ×ˢ closedBall (0 : ℝ) δ ⊆ e.source) :
    ∃ χ, IsSurfaceChart o k χ ∧ χ 0 = e 0 ∧
      range χ ⊆ e '' (closedBall 0 (R + δ) ×ˢ closedBall 0 δ) ∧
        ∀ z ∈ closedBall (0 : ℂ) R, e (z, 0) ∈ χ '' ball 0 1 := by
  have ha : 0 < R + δ := by linarith
  let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  let B := cylinderAxes ha.ne' hδ.ne'
  have hu (v) : u v = (√(1 + ‖v‖ ^ 2))⁻¹ • v := by
    simp [u, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall]
  have hut : u.target = ball 0 1 := OpenPartialHomeomorph.univBall_target _ one_pos
  have hu1 (v) : ‖u v‖ < 1 := by
    have := u.map_source (x := v) (by simp [u])
    rwa [hut, mem_ball_zero_iff] at this
  have hRδ : R / (R + δ) < 1 := (div_lt_one ha).2 (by linarith)
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R / (R + δ)),
      ‖u.symm w‖ ≤ N :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (u.continuousOn_symm.mono (hut ▸ closedBall_subset_ball hRδ))
  let c : ℝ := |N| + 1
  have hc : 0 < c := by positivity
  -- the chart
  let T : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun v => B (u (c • v))
  have hT (v) : T v ∈ closedBall (0 : ℂ) (R + δ) ×ˢ closedBall (0 : ℝ) δ := by
    have h1 := pow_lt_one₀ (norm_nonneg _) (hu1 (c • v)) two_ne_zero
    set w := u (c • v)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
    refine ⟨mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ ha.le).2,
      mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq ?_ hδ.le)⟩
    · rw [Complex.sq_norm, Complex.normSq_apply]
      change (R + δ) * w 0 * ((R + δ) * w 0) + (R + δ) * w 1 * ((R + δ) * w 1) ≤ _
      nlinarith [sq_nonneg (w 2), sq_nonneg (R + δ)]
    · change (δ * w 2) ^ 2 ≤ δ ^ 2
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg δ]
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ T) := fun v => by
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c • · : EuclideanSpace ℝ (Fin 3) → _) v :=
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 3))
        (Units.mk0 c hc.ne')).toDiffeomorph.isLocalDiffeomorph v
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ u (c • v) :=
      (Manifold.partialDiffeomorphUnivBall 0 one_pos).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (by simp [Manifold.partialDiffeomorphUnivBall])
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e (T v) :=
      ⟨{ toPartialEquiv := e.toPartialEquiv
         open_source := e.open_source
         open_target := e.open_target
         contMDiffOn_toFun := he
         contMDiffOn_invFun := he' }, hsub (hT v), fun _ _ => rfl⟩
    exact IsLocalDiffeomorphAt.comp _ M (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp (𝓡 3) _ h1 h2) (B.toDiffeomorph.isLocalDiffeomorph _)) h3
  have hinj : Function.Injective (e ∘ T) := fun v w hvw => by
    have h1 : T v = T w := e.injOn (hsub (hT v)) (hsub (hT w)) hvw
    exact smul_right_injective _ hc.ne' (u.injOn (by simp [u]) (by simp [u]) (B.injective h1))
  obtain ⟨s, S, -, hS, ho⟩ := exists_reflection_preserves o hloc
  refine ⟨e ∘ T ∘ S, ⟨hloc.contMDiff.comp S.toContinuousLinearEquiv.contDiff.contMDiff,
    hinj.comp S.injective, ho, fun v => ?_⟩, ?_, ?_, fun z hz => ?_⟩
  · refine (hs _ (hsub (hT _))).trans ?_
    have h1 : (T (S v)).2 = δ * ((√(1 + ‖c • S v‖ ^ 2))⁻¹ * (c * v 2)) := by
      rw [← (hS v).2.2]
      exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => δ * w 2) (hu (c • S v))
    rw [h1, sign_mul, sign_mul, sign_mul, sign_pos hδ, sign_pos (by positivity), sign_pos hc,
      one_mul, one_mul, one_mul]
  · refine congrArg e ?_
    change B (u (c • S 0)) = 0
    rw [map_zero, smul_zero, hu, smul_zero, map_zero]
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, hT _, rfl⟩
  · set w := B.symm (z, 0) with hw
    have h1 : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R / (R + δ)) := by
      have h2 : ‖w‖ ^ 2 = ((R + δ)⁻¹ * ‖z‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow, Complex.sq_norm,
          Complex.normSq_apply]
        change ((R + δ)⁻¹ * z.re) ^ 2 + ((R + δ)⁻¹ * z.im) ^ 2 + (δ⁻¹ * 0) ^ 2 = _
        ring
      rw [mem_closedBall_zero_iff, (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (by positivity)
    have h2 : w ∈ u.target := hut ▸ closedBall_subset_ball hRδ h1
    refine ⟨S.symm (c⁻¹ • u.symm w), ?_, congrArg e ?_⟩
    · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_smul, norm_inv,
        Real.norm_of_nonneg hc.le, inv_mul_lt_one₀ hc]
      exact (hN w h1).trans_lt ((le_abs_self N).trans_lt (lt_add_one _))
    · change B (u (c • S (S.symm _))) = (z, 0)
      rw [S.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, u.right_inv h2, hw,
        B.apply_symm_apply]

end FurtherProofs.KuperbergFramed

end
