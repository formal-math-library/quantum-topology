/-
A push of the sphere that undoes a diffeomorphism near a point.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarChart
import Canon.Lemmas.FloerLinks.BallCoordinates.SphereCharts
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Push

/-!
# Germs of diffeomorphisms of the sphere

In the chart of the sphere less a point the disc theorem of `ℝ³` undoes a positive diffeomorphism
near a point by an isotopy of compact support.

## Main results

* `FloerLinks.Ball.exists_push_germ_sphere`: that push.
-/

open Set Function Metric Filter Module Manifold FoamCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

attribute [local instance] fact_finrank_four

/-- **A push that undoes a germ.** -/
theorem exists_push_germ_sphere (g : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃)
    (hg : (sphereOrientation 3).Preserves (sphereOrientation 3) g) (z : S₃) :
    ∃ Φ : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃, IsPush (sphereOrientation 3) univ Φ ∧
      ∀ᶠ y in 𝓝 z, Φ (g y) = y := by
  obtain ⟨q, hq⟩ : ∃ q : S₃, q ∉ ({z, g z} : Finset S₃) := by
    obtain ⟨τ₀, hτ₀⟩ := exists_isSphereChart z
    have : Infinite E₃ := Module.Free.infinite ℝ E₃
    obtain ⟨w, -, hw⟩ := (Set.infinite_range_of_injective hτ₀.2.1).exists_notMem_finset {z, g z}
    exact ⟨w, hw⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  obtain ⟨τ, hτ⟩ := exists_isSphereChart q
  set h : E₃ → E₃ := fun v => invFun τ (g (τ v))
  set O : Set E₃ := (fun v => g (τ v)) ⁻¹' {q}ᶜ
  have hgτ : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v => g (τ v) := g.contMDiff.comp hτ.1
  have hO : IsOpen O := (isOpen_compl_singleton (x := q)).preimage hgτ.continuous
  have hh : ∀ v ∈ O, τ (h v) = g (τ v) := fun v hv => apply_invFun_sphereChart hτ hv
  have hhs : ContDiffOn ℝ ∞ h O := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_invFun_sphereChart hτ).comp hgτ.contMDiffOn fun v hv => hv)
  have hhi : InjOn h O := fun v hv w hw e =>
    hτ.2.1 (g.injective (((hh v hv).symm.trans (congrArg τ e)).trans (hh w hw)))
  have hhdet : ∀ v ∈ O, 0 < LinearMap.det (fderiv ℝ h v).toLinearMap := fun v hv => by
    have hd := ((hhs.contDiffAt (hO.mem_nhds hv)).differentiableAt (by simp)).mdifferentiableAt
    refine Orientation.det_pos_of_preservesAt_euclidean
      ((hτ.2.2.2 (h v)).of_comp_left ?_ ((hτ.1 _).mdifferentiableAt (by simp)) hd)
    refine ((hg (τ v)).comp (hτ.2.2.2 v) ((g.contMDiff _).mdifferentiableAt (by simp))
      ((hτ.1 v).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hv] with w hw
    exact (hh w hw).symm
  set a : E₃ := invFun τ z
  have ha : τ a = z := apply_invFun_sphereChart hτ (Ne.symm hq.1)
  have haO : a ∈ O := show g (τ a) ≠ q by rw [ha]; exact Ne.symm hq.2
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO a haO
  set ε := r / 3
  have hε : 0 < ε := by positivity
  let σ : E₃ → E₃ := fun v => a + ε • v
  have hσd : ∀ v, HasFDerivAt σ (ε • ContinuousLinearMap.id ℝ E₃) v := fun v =>
    ((hasFDerivAt_id v).const_smul ε).const_add a
  have hσO : MapsTo σ (ball 0 2) O := fun v hv => hrO (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    rw [mem_ball_zero_iff] at hv
    calc ε * ‖v‖ ≤ ε * 2 := mul_le_mul_of_nonneg_left hv.le hε.le
      _ < r := by simp only [ε]; linarith)
  have hσi : Injective σ := fun v w e => smul_right_injective E₃ hε.ne' (add_left_cancel e)
  have hσb : ∀ v, Bijective (fderiv ℝ σ v) ∧ 0 < (fderiv ℝ σ v).det := fun v => by
    have hpos : 0 < (fderiv ℝ σ v).det := by
      rw [(hσd v).fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
      positivity
    exact ⟨((fderiv ℝ σ v : E₃ →ₗ[ℝ] E₃).equivOfDetNeZero hpos.ne').bijective, hpos⟩
  have hdd : ∀ v ∈ ball (0 : E₃) 2, fderiv ℝ (h ∘ σ) v =
      (fderiv ℝ h (σ v)).comp (fderiv ℝ σ v) := fun v hv =>
    fderiv_comp v ((hhs.contDiffAt (hO.mem_nhds (hσO hv))).differentiableAt (by simp))
      (hσd v).differentiableAt
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_id.const_smul ε)
  have hsub : closedBall (0 : E₃) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_supportedFamily_eqOn_ball isOpen_ball hsub
    (hhs.comp hσs.contDiffOn hσO)
    (hhi.comp hσi.injOn hσO)
    (fun v hv => by
      rw [hdd v hv]
      exact (((fderiv ℝ h (σ v) : E₃ →ₗ[ℝ] E₃).equivOfDetNeZero
        (hhdet _ (hσO hv)).ne').bijective).comp (hσb v).1)
    (by
      rw [hdd 0 (mem_ball_self two_pos)]
      exact (mul_pos (hhdet _ (hσO (mem_ball_self two_pos))) (hσb 0).2).trans_eq
        (LinearMap.det_comp _ _).symm)
  obtain ⟨Ξ, hΞ, hΞe⟩ := exists_supportedFamily_eqOn_ball (isOpen_univ (X := E₃))
    (subset_univ _) (ψ := σ) hσs.contDiffOn hσi.injOn
    (fun v _ => (hσb v).1) (hσb 0).2
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨Φ, hΦ, hΦe⟩ := (hΞ.comp hΘ').exists_isPush (o := sphereOrientation 3)
    _ isOpen_univ
    hτ.1.contMDiffOn (fun v _ => hτ.2.2.2 v) hτ.2.1.injOn
  refine ⟨Φ, hΦ.mono (subset_univ _), ?_⟩
  have hev : ∀ᶠ y in 𝓝 z, invFun τ y ∈ σ '' closedBall 0 1 ∧ y ≠ q := by
    have hn : σ '' closedBall 0 1 ∈ 𝓝 a := mem_of_superset (ball_mem_nhds a hε) fun w hw => by
      refine ⟨ε⁻¹ • (w - a), ?_, by simp [σ, hε.ne']⟩
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
        inv_mul_le_iff₀ hε, mul_one]
      exact hw.le
    exact Eventually.and (((contMDiffOn_invFun_sphereChart hτ).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds (Ne.symm hq.1))).preimage_mem_nhds hn)
        (isOpen_compl_singleton.mem_nhds (Ne.symm hq.1))
  filter_upwards [hev] with y hy
  obtain ⟨⟨v, hv, hve⟩, hyq⟩ := hy
  have hy' : τ (σ v) = y := by rw [hve]; exact apply_invFun_sphereChart hτ hyq
  have h1 : Θ 1 v = h (σ v) := hΘe.self_of_nhdsSet v hv
  have h2 : Ξ 1 v = σ v := hΞe.self_of_nhdsSet v hv
  rw [← hy', ← hh _ (hσO (hsub hv)), ← h1, hΦe _ (mem_univ _), (hinv 1 v).1, h2]

end FloerLinks.Ball

end
