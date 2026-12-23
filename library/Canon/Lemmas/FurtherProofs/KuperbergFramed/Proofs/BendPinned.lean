/-
The form of a framing on the surface after a bend.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendCircle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendCutFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendZeros

/-!
# The form of a framing after a bend

A Heegaard surface is bent in a chart in which the framing is constant. One new point of the surface
appears at which the first vector of the framing is normal to the surface and points down, and it
lies on the new circle.

## Main results

* `IsSidePinned.bend`: the framing has the form which belongs to the old circles and the new one.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open Canon.BirthModel (Space height)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M} {ψ : OpenPartialHomeomorph M Space} {d δ : ℝ}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Off a smaller ball the sides of the surface have not changed either. -/
theorem IsBentSurface.sign_eq_sign (hb : IsBentSurface h h' ψ) {p : M}
    (hp : p ∉ ψ.symm '' closedBall 0 60) : SignType.sign (h' p) = SignType.sign (h p) := by
  by_cases h1 : p ∈ ψ.symm '' closedBall 0 64
  · obtain ⟨y, hy, rfl⟩ := h1
    have hy1 : ‖y‖ ≤ 64 := mem_closedBall_zero_iff.1 hy
    have hy2 : 60 < ‖y‖ := not_le.1 fun h2 => hp ⟨y, mem_closedBall_zero_iff.2 h2, rfl⟩
    have hy3 : y ∈ closedBall (0 : Space) 128 := mem_closedBall_zero_iff.2 (by linarith)
    rw [hb.sign_bent y hy3, hb.sign_eq y hy3, height_eq_flat (by linarith)]
  · exact hb.sign_out p h1

/-- **The form of a framing on the surface after a bend** in a chart in which it is constant. -/
theorem IsSidePinned.bend (hp : IsSidePinned h (-1) γ χ δ F) (hb : IsBentSurface h h' ψ)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 60, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hγ : ∀ j, h (γ j 1) = 0) (hγψ : ∀ j, γ j 1 ∉ ψ.symm '' closedBall 0 60) (hd : d = 1 ∨ d = -1) :
    IsSidePinned h' (-1) (Fin.cons (fun z => ψ.symm (bendOval d z)) γ) χ (min δ π) F := by
  have hclosed : IsClosed (ψ.symm '' closedBall (0 : Space) 60) :=
    ((isCompact_closedBall (0 : Space) 60).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset))).isClosed
  have hgrad : ∀ p ∉ ψ.symm '' closedBall 0 60, h p = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ i, frameGradient F h' p i = r * frameGradient F h p i := fun p h1 h0 => by
    obtain ⟨r, hr, e⟩ := exists_pos_smul_mfderiv (hb.contMDiff.mdifferentiableAt (by simp))
      (hb.contMDiff_bent.mdifferentiableAt (by simp))
      ((hclosed.isOpen_compl.eventually_mem h1).mono fun q => hb.sign_eq_sign) h0 (hb.regular p h0)
      (hb.regular_bent p (by rw [← sign_eq_zero_iff, hb.sign_eq_sign h1, h0, sign_zero]))
    exact ⟨r, hr, fun i => by rw [frameGradient, e]; rfl⟩
  have hgradψ : ∀ y : Space, ‖y‖ ≤ 60 → height 1 (-1) 0 y = 0 → ∃ r : ℝ, 0 < r ∧
      frameGradient F h' (ψ.symm y) 0 =
        r * fderiv ℝ (height 1 (-1) 0) y (EuclideanSpace.single 1 1) ∧
      frameGradient F h' (ψ.symm y) 1 =
        r * fderiv ℝ (height 1 (-1) 0) y (EuclideanSpace.single 2 1) ∧
      frameGradient F h' (ψ.symm y) 2 =
        r * fderiv ℝ (height 1 (-1) 0) y (EuclideanSpace.single 0 1) := fun y hy h0 => by
    have hy1 : ‖y‖ < 128 := by linarith
    have hy2 : y ∈ closedBall (0 : Space) 128 := mem_closedBall_zero_iff.2 hy1.le
    exact exists_frameGradient_chart hb.mem_maximalAtlas (hb.closedBall_subset hy2)
      (hFψ y (mem_closedBall_zero_iff.2 hy))
      (hb.contMDiff_bent.mdifferentiableAt (by simp)) (hb.regular_bent _ (by
        rw [← sign_eq_zero_iff, hb.sign_bent y hy2, h0, sign_zero]))
      (contDiff_height.differentiable (by simp) y) (fderiv_height_ne_zero hy h0)
      ((continuous_norm.continuousAt.eventually (gt_mem_nhds hy1)).mono fun z hz =>
        hb.sign_bent z (mem_closedBall_zero_iff.2 (le_of_lt hz))) h0
  have hd1 : ‖bendOval d 1‖ < 3 := Circle.exp_zero ▸ norm_bendOval_lt hd 0
  refine ⟨fun j => ?_, fun j τ hτ => ?_, hp.model, hp.vertical, fun p h0 hz hpos => ?_⟩
  · cases j using Fin.cases with
    | zero =>
      obtain ⟨r, hr, e0, e1, e2⟩ := hgradψ (bendOval d 1) (by linarith)
        (Circle.exp_zero ▸ height_bendOval hd 0)
      obtain ⟨L, hL, hLv⟩ := hasFDerivAt_height hd1
      simp only [Fin.cons_zero, IsCombingZero]
      rw [e0, e1, e2, hL.fderiv, hLv, hLv, hLv, bendOval_one]
      simp [hr]
    | succ j =>
      obtain ⟨r, hr, e⟩ := hgrad _ (hγψ j) (hγ j)
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp.zero j
      simp only [Fin.cons_succ, IsCombingZero]
      rw [e, e, e, h1, h2]
      exact ⟨⟨mul_zero r, mul_zero r⟩, by linarith [mul_pos hr h3]⟩
  · cases j using Fin.cases with
    | zero =>
      have key : ∀ s, √(3 / 2) * frameVelocity F (fun z => ψ.symm (bendOval d z)) s 0 =
          Real.sin s := fun s => by
          obtain ⟨L, v, -, hv, -, hv1, -, -⟩ := exists_velocity_bendOval hd s
          have h1 : bendOval d (Circle.exp s) ∈ closedBall (0 : Space) 128 :=
            mem_closedBall_zero_iff.2 (by linarith [norm_bendOval_lt hd s])
          have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm (bendOval d (Circle.exp s)) :=
            (Manifold.isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas
              (hb.closedBall_subset h1)).mdifferentiableAt (by simp)
          have h3 : frameVelocity F (fun z => ψ.symm (bendOval d z)) s = !₂[v 1, v 2, v 0] := by
            rw [frameVelocity, LinearEquiv.symm_apply_eq, hFψ _ (mem_closedBall_zero_iff.2 (by
              linarith [norm_bendOval_lt hd s]))]
            refine (mfderiv_comp_apply (g := ψ.symm) (f := fun s : ℝ => bendOval d (Circle.exp s)) s
              h2 hv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (1 : ℝ)).trans ?_
            rw [hv.hasFDerivAt.hasMFDerivAt.mfderiv]
            refine congrArg (mfderiv (𝓡 3) (𝓡 3) ψ.symm (bendOval d (Circle.exp s))) ?_
            refine (one_smul ℝ v).trans ?_
            ext i
            fin_cases i <;> rfl
          rw [h3, ← hv1]
          rfl
      have h32 : 0 < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
      have hs : 0 < Real.sin τ :=
        Real.sin_pos_of_pos_of_lt_pi hτ.1 (hτ.2.trans_le (min_le_right _ _))
      constructor
      · exact (mul_pos_iff_of_pos_left h32).1 ((key τ).symm ▸ hs)
      · refine lt_of_not_ge fun h1 => ?_
        have h2 := mul_nonneg h32.le h1
        rw [Fin.cons_zero, key, Real.sin_neg] at h2
        linarith
    | succ j => exact hp.leaves j τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  · by_cases h1 : p ∈ ψ.symm '' closedBall 0 60
    · obtain ⟨y, hy, rfl⟩ := h1
      have hy1 : ‖y‖ ≤ 60 := mem_closedBall_zero_iff.1 hy
      have hy0 : height 1 (-1) 0 y = 0 := by
        rw [← sign_eq_zero_iff, ← hb.sign_bent y (mem_closedBall_zero_iff.2 (by linarith)), h0,
          sign_zero]
      obtain ⟨r, hr, e0, e1, e2⟩ := hgradψ y hy1 hy0
      rw [IsCombingZero, e1, e2] at hz
      rw [e0] at hpos
      have h2 : bendTurn (0 * bendAngle y) (EuclideanSpace.single 1 1) =
          EuclideanSpace.single 2 1 := by
        ext i
        fin_cases i <;> simp [bendTurn]
      have h3 : bendTurn (0 * bendAngle y) (EuclideanSpace.single 0 1) =
          EuclideanSpace.single 1 1 := by
        ext i
        fin_cases i <;> simp [bendTurn]
      have h4 := eq_of_bendTurn hy0 (left_mem_Icc.2 zero_le_one)
        ((mul_eq_zero.1 hz.2).resolve_left hr.ne')
        (h2 ▸ (mul_eq_zero.1 hz.1).resolve_left hr.ne') (h3 ▸ lt_of_not_ge fun h5 => by
          linarith [mul_nonneg hr.le h5])
      exact .inl ⟨0, congrArg ψ.symm ((bendOval_one d).trans h4.symm)⟩
    · have hp0 : h p = 0 := by rw [← sign_eq_zero_iff, ← hb.sign_eq_sign h1, h0, sign_zero]
      obtain ⟨r, hr, e⟩ := hgrad p h1 hp0
      rw [IsCombingZero, e, e] at hz
      rw [e] at hpos
      rcases hp.mem p hp0 ⟨(mul_eq_zero.1 hz.1).resolve_left hr.ne',
        (mul_eq_zero.1 hz.2).resolve_left hr.ne'⟩ (lt_of_not_ge fun h2 => by
          linarith [mul_nonneg hr.le (show 0 ≤ frameGradient F h p 0 by linarith)])
        with ⟨j, hj⟩ | h2
      exacts [.inl ⟨j.succ, hj⟩, .inr h2]

end FurtherProofs.KuperbergFramed

end
