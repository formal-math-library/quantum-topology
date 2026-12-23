/-
The disc theorem for balls embedded in the open unit ball of Euclidean space.
-/
import Canon.Lemmas.Manifold.BallIsotopyExtension
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Balls in the open ball

A closed ball embedded smoothly and positively in the open unit ball of `ℝⁿ` is the image of the
concentric ball of half the radius under a diffeomorphism of `ℝⁿ` with support in the open ball.

## Main results

* `FloerLinks.Ball.exists_diffeomorph_half_smul_eq`: that diffeomorphism.
* `FloerLinks.Ball.exists_extension_closedBall`: an embedding of the closed ball extends to the
  space, with values in any open set around the ball.
* `FloerLinks.Ball.isLocalDiffeomorph_of_bijective_fderiv`: a smooth map with bijective
  derivatives is a local diffeomorphism.
-/

open Set Function Metric Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- A smooth map of Euclidean space with bijective derivatives is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_bijective_fderiv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ x, Bijective (fderiv ℝ f x)) : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := fun x => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hf.contMDiff) ?_
  rw [mfderiv_eq_fderiv]
  exact hd x

/-- Bijective linear endomorphisms have non-zero determinant. -/
theorem det_ne_zero_of_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (h : Bijective A) :
    LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 :=
  (LinearEquiv.ofBijective (A : E →ₗ[ℝ] E) h).isUnit_det'.ne_zero

/-- A smooth map of the space with bijective derivatives has positive Jacobian everywhere if it
has at one point. -/
theorem det_fderiv_pos_of_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {S : Set E} (hS : IsPreconnected S)
    (hc : ContinuousOn (fderiv ℝ f) S) (hd : ∀ x ∈ S, Bijective (fderiv ℝ f x)) {x₀ : E}
    (hx₀ : x₀ ∈ S) (h0 : 0 < LinearMap.det (fderiv ℝ f x₀ : E →ₗ[ℝ] E)) {x : E} (hx : x ∈ S) :
    0 < LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) := by
  have hdet : ContinuousOn (fun y => LinearMap.det (fderiv ℝ f y : E →ₗ[ℝ] E)) S :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hc
  by_contra hle
  obtain ⟨y, hy, hy0⟩ := hS.intermediate_value hx hx₀ hdet ⟨not_lt.1 hle, h0.le⟩
  exact det_ne_zero_of_bijective (hd y hy) hy0

variable {n : ℕ}

/-- An embedding of a neighbourhood of the closed unit ball, with positive Jacobian, precomposed
with a squeeze that fixes the ball, is an embedding of the space. -/
theorem exists_ball_embedding {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hb : 1 < b) (hf : ContDiff ℝ ∞ f) (hinj : InjOn f (ball 0 b))
    (hd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b, Bijective (fderiv ℝ f x))
    (hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap) :
    ∃ i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i ∧ Injective i ∧
      (Orientation.euclidean n).Preserves (Orientation.euclidean n) i ∧
      (∀ v, i v ∈ f '' ball 0 b) ∧
        ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, i v = f v := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, hψσ, hfix, -⟩ :=
    Manifold.exists_radialSqueeze (E := EuclideanSpace ℝ (Fin n)) zero_le_one hb
  have hψmem : ∀ w, ψ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) b := fun w =>
    mem_ball_zero_iff.2 (hψb w)
  have hψinj : ∀ w, Injective (fderiv ℝ ψ w) := fun w => by
    have hd : HasFDerivAt (σ ∘ ψ) ((fderiv ℝ σ (ψ w)).comp (fderiv ℝ ψ w)) w :=
      ((hσ.contDiffAt (isOpen_ball.mem_nhds (hψmem w))).differentiableAt
        (by simp)).hasFDerivAt.comp w (hψ.differentiable (by simp) w).hasFDerivAt
    rw [show σ ∘ ψ = id from funext hσψ] at hd
    exact LeftInverse.injective (g := fderiv ℝ σ (ψ w)) fun u =>
      DFunLike.congr_fun (hd.unique (hasFDerivAt_id w)) u
  have hbij : ∀ w, Bijective (fderiv ℝ (f ∘ ψ) w) := fun w => by
    rw [fderiv_comp w (hf.differentiable (by simp) _) (hψ.differentiable (by simp) w)]
    exact (hd _ (hψmem w)).comp
      ⟨hψinj w, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w).toLinearMap) (hψinj w)⟩
  have h0 : 0 < LinearMap.det (fderiv ℝ (f ∘ ψ) 0).toLinearMap := by
    have he : f ∘ ψ =ᶠ[𝓝 0] f :=
      eventually_of_mem (ball_mem_nhds _ one_pos) fun w hw =>
        congrArg f (hfix w (mem_ball_zero_iff.1 hw).le)
    rwa [he.fderiv_eq]
  refine ⟨f ∘ ψ, isLocalDiffeomorph_of_bijective_fderiv (hf.comp hψ) hbij,
    fun u v h => LeftInverse.injective (g := σ) hσψ (hinj (hψmem u) (hψmem v) h), fun v => ?_,
    fun v => ⟨ψ v, hψmem v, rfl⟩, fun v hv => congrArg f (hfix v (mem_closedBall_zero_iff.1 hv))⟩
  exact Orientation.preservesAt_ofModel_of_det_pos _
    (det_fderiv_pos_of_bijective isPreconnected_univ
      ((hf.comp hψ).continuous_fderiv (by simp)).continuousOn (fun x _ => hbij x)
      (mem_univ 0) h0 (mem_univ v))

/-- A smooth injective map of the closed unit ball into an open set, with positive Jacobian, extends
to an embedding of the space into the open set. -/
theorem exists_extension_closedBall {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    (he : ContDiffOn ℝ ∞ e (closedBall 0 1)) (hinj : InjOn e (closedBall 0 1))
    (hd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Bijective (fderivWithin ℝ e (closedBall 0 1) x))
    (hdet : 0 < LinearMap.det (fderivWithin ℝ e (closedBall 0 1) 0).toLinearMap)
    (hmaps : MapsTo e (closedBall 0 1) W) :
    ∃ i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i ∧ Injective i ∧
      (Orientation.euclidean n).Preserves (Orientation.euclidean n) i ∧ (∀ v, i v ∈ W) ∧
        ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, i v = e v := by
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hBdef
  obtain ⟨g, hg, hge⟩ := Manifold.exists_contDiff_eqOn_univ_prod_closedBall
    (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) => e q.2)
    (he.comp contDiff_snd.contDiffOn fun q hq => hq.2)
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => g (0, x) with hfdef
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_const.prodMk contDiff_id)
  have hfe : EqOn f e B := fun x hx => hge (mem_prod.2 ⟨mem_univ _, hx⟩)
  have hu : UniqueDiffOn ℝ B :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [B, interior_closedBall])
  have hfd : ∀ x ∈ B, fderiv ℝ f x = fderivWithin ℝ e B x := fun x hx => by
    rw [← fderivWithin_congr hfe (hfe hx)]
    exact ((hf.differentiable (by simp) x).fderivWithin (hu x hx)).symm
  have hbij : ∀ x ∈ B, Bijective (fderiv ℝ f x) := fun x hx => hfd x hx ▸ hd x hx
  have hB : IsCompact B := isCompact_closedBall 0 1
  have hev : ∀ x ∈ B, ∃ u ∈ 𝓝 x, InjOn f u := fun x hx => by
    obtain ⟨Φ, hxΦ, hΦf⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hf.contMDiff)
      (by rw [mfderiv_eq_fderiv]; exact hbij x hx)
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.toPartialEquiv.injOn.congr hΦf.symm⟩
  obtain ⟨U, hUo, hBU, hUinj⟩ := (hinj.congr hfe.symm).exists_isOpen_superset hB
    (fun x _ => hf.continuous.continuousAt) hev
  set O := U ∩ {x | LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0} ∩ f ⁻¹' W
  have hO : IsOpen O := (hUo.inter (isOpen_ne.preimage (ContinuousLinearMap.continuous_det.comp
    (hf.continuous_fderiv (by simp))))).inter (hW.preimage hf.continuous)
  have hBO : B ⊆ O := fun x hx =>
    ⟨⟨hBU hx, det_ne_zero_of_bijective (hbij x hx)⟩, show f x ∈ W from (hfe hx).symm ▸ hmaps hx⟩
  obtain ⟨δ, hδ, hδO⟩ := hB.exists_cthickening_subset_open hO hBO
  have hbO : ball (0 : EuclideanSpace ℝ (Fin n)) (1 + δ) ⊆ O := by
    refine subset_trans ?_ hδO
    rw [hBdef, cthickening_closedBall hδ.le zero_le_one]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hbij' : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 + δ), Bijective (fderiv ℝ f x) :=
    fun x hx => ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero (hbO hx).1.2).bijective
  obtain ⟨i, hi, hiinj, hio, hiW, hif⟩ := exists_ball_embedding (by linarith) hf
    (hUinj.mono fun x hx => (hbO hx).1.1) hbij' (hfd 0 (mem_closedBall_self zero_le_one) ▸ hdet)
  refine ⟨i, hi, hiinj, hio, fun v => ?_, fun v hv => (hif v hv).trans (hfe hv)⟩
  obtain ⟨w, hw, e'⟩ := hiW v
  rw [← e']
  exact (hbO hw).2

/-- **The disc theorem in the open ball.**  A smooth injective map of the closed unit ball into
the open ball, with positive Jacobian, carries `v` to the image of `v / 2` under a diffeomorphism
of the space with compact support in the open ball. -/
theorem exists_diffeomorph_half_smul_eq {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (he : ContDiffOn ℝ ∞ e (closedBall 0 1)) (hinj : InjOn e (closedBall 0 1))
    (hd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Bijective (fderivWithin ℝ e (closedBall 0 1) x))
    (hdet : 0 < LinearMap.det (fderivWithin ℝ e (closedBall 0 1) 0).toLinearMap)
    (hmaps : MapsTo e (closedBall 0 1) (ball 0 1)) :
    ∃ G : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
      (∃ r < (1 : ℝ), ∀ x, r ≤ ‖x‖ → G x = x) ∧
        ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, G ((1 / 2 : ℝ) • v) = e v := by
  obtain ⟨i, hi, hiinj, hio, hiW, hif⟩ :=
    exists_extension_closedBall isOpen_ball he hinj hd hdet hmaps
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => (1 / 2 : ℝ) • v
  have hH : ∀ x, fderiv ℝ H x = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _ := fun x =>
    ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ)).fderiv
  obtain ⟨j, hj, hjinj, hjo, hjW, hjf⟩ := exists_ball_embedding (f := H) (b := 3 / 2)
    (by norm_num) (contDiff_id.const_smul _)
    (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)).injOn
    (fun x _ => by
      rw [hH]
      have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
      exact ⟨smul_right_injective _ h2, fun y => ⟨(1 / 2 : ℝ)⁻¹ • y, smul_inv_smul₀ h2 y⟩⟩)
    (by
      rw [hH, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)
  have hjW' : ∀ v, j v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun v => by
    obtain ⟨w, hw, e'⟩ := hjW v
    rw [← e', mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hw
    show ‖(1 / 2 : ℝ) • w‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  obtain ⟨G, -, ⟨K, hK, hKW, hGK⟩, hG⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Orientation.euclidean n) isOpen_ball
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
    (fun x _ => BoundarylessManifold.isInteriorPoint) hj hjinj hjo hjW' hi hiinj hio hiW
  refine ⟨G, ?_, fun v hv => ?_⟩
  · obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hK.isClosed hKW
    exact ⟨r, hr, fun x hx => hGK x fun hxK => (mem_ball_zero_iff.1 (hKr hxK)).not_ge hx⟩
  · rw [show (1 / 2 : ℝ) • v = j v from (hjf v hv).symm, hG v hv, hif v hv]

end FloerLinks.Ball

end
