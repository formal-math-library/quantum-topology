/-
The boundary circles of smooth discs in regular zero sets are cores of bands.
-/
import Canon.Bridge.Proofs.Waldhausen.BandOfCurve
import Canon.Lemmas.Links2.Proofs.Manifold3.DiscThickening
import Canon.Manifold.Orientation.Euclidean

/-!
# Bands on the boundary circles of smooth discs

A smoothly embedded closed disc of a three-manifold whose boundary circle lies in a regular zero set
has coordinates about it, in which the zero set is one of space.  Space is oriented, so the circle
is the core of a band there; the manifold itself need not be orientable.

## Main results

* `Published2.Links.Manifold3.exists_band_of_disc`: the band.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- About a smoothly embedded closed disc there are coordinates of the whole of space. -/
theorem exists_spaceCoordinates {f : ℂ → N} {U : Set ℂ} (hU : IsOpen U)
    (hBU : closedBall (0 : ℂ) 1 ⊆ U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U)
    (hi : InjOn f (closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) :
    ∃ (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N) (ρ : ℝ)
      (g : ℂ → EuclideanSpace ℝ (Fin 3)), Θ.source = univ ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ Θ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Θ.symm Θ.target ∧ 1 < ρ ∧
      ContDiffOn ℝ ∞ g (ball 0 ρ) ∧ InjOn g (ball 0 ρ) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, Injective (fderiv ℝ g z)) ∧ ∀ z ∈ ball (0 : ℂ) ρ, Θ (g z) = f z := by
  obtain ⟨Φ, hΦK, hΦ, hΦ', hΦf⟩ := exists_discThickening hU hBU hf hi hd
  obtain ⟨δ, hδ, hδΦ⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open Φ.open_source hΦK
  have hmem : ∀ z ∈ ball (0 : ℂ) (1 + δ), ∀ t ∈ ball (0 : ℝ) δ, (z, t) ∈ Φ.source := by
    intro z hz t ht
    have hz' : z ∈ thickening δ (closedBall (0 : ℂ) 1) := by
      rwa [thickening_closedBall hδ zero_le_one, add_comm]
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz'
    exact hδΦ (mem_thickening_iff.2 ⟨(w, 0), ⟨hw, rfl⟩, max_lt hzw ht⟩)
  set σ := OpenPartialHomeomorph.univBall (0 : ℂ) (1 + δ)
  set s := OpenPartialHomeomorph.univBall (0 : ℝ) δ
  have hρ0 : 0 < 1 + δ := by linarith
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ) :=
    L.toHomeomorph.toOpenPartialHomeomorph.trans (σ.prod s)
  have hT : ContDiff ℝ ∞ T :=
    ((OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).comp L.contDiff
  have hTm : ∀ x, T x ∈ Φ.source := fun x => hmem _
    ((OpenPartialHomeomorph.univBall_target (0 : ℂ) hρ0).le (σ.map_source (by simp [σ]))) _
    ((OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ).le (s.map_source (by simp [s])))
  have hT' : ContDiffOn ℝ ∞ T.symm (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℝ) δ) :=
    L.symm.contDiff.comp_contDiffOn
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_fst fun q hq => hq.1).prodMk
        (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_snd fun q hq => hq.2))
  have hTs : T.source = univ := by simp [T, σ, s]
  have hTt : T.target ⊆ ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℝ) δ := by
    have h1 := OpenPartialHomeomorph.univBall_target (0 : ℂ) hρ0
    have h2 := OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ
    simp [T, σ, s, h1, h2]
  have hinto : MapsTo (fun z : ℂ => (z, (0 : ℝ))) (ball (0 : ℂ) (1 + δ))
      (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℝ) δ) := fun z hz => ⟨hz, mem_ball_self hδ⟩
  have hright : ∀ z ∈ ball (0 : ℂ) (1 + δ), T (T.symm (z, 0)) = (z, 0) := fun z hz =>
    T.right_inv (by
      have h1 := OpenPartialHomeomorph.univBall_target (0 : ℂ) hρ0
      have h2 := OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ
      simpa [T, σ, s, h1, h2, hδ] using hz)
  have hg : ContDiffOn ℝ ∞ (fun z => T.symm (z, 0)) (ball (0 : ℂ) (1 + δ)) :=
    hT'.comp (contDiff_id.prodMk contDiff_const).contDiffOn hinto
  refine ⟨T.trans Φ, 1 + δ, fun z => T.symm (z, 0), ?_, ?_, ?_, by linarith, hg, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hTs, univ_inter]
    exact eq_univ_of_forall hTm
  · exact hΦ.comp_contMDiff hT.contMDiff hTm
  · exact (hT'.mono hTt).contMDiffOn.comp (hΦ'.mono inter_subset_left) fun x hx => hx.2
  · intro z hz w hw hzw
    exact congrArg Prod.fst ((hright z hz).symm.trans ((congrArg T hzw).trans (hright w hw)))
  · intro z hz
    have h1 := (hT.differentiable (by simp) (T.symm (z, 0))).hasFDerivAt.comp z
      ((hg.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (T ∘ fun z => T.symm (z, 0)) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
      (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hz) hright)
    intro u v huv
    exact congrArg Prod.fst ((DFunLike.congr_fun (h2.unique h1) u).trans ((congrArg _ huv).trans
      (DFunLike.congr_fun (h1.unique h2) v)))
  · intro z hz
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, hright z hz]
    exact hΦf z (hmem z hz 0 (mem_ball_self hδ))

/-- The unit circle, run through with period one. -/
private def turn (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

private theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

private theorem hasDerivAt_turn (t : ℝ) :
    HasDerivAt turn ((2 * π : ℝ) * Complex.I * turn t) t := by
  refine HasDerivAt.congr_deriv
    ((((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I).cexp ?_
  rw [mul_one, mul_comm]
  rfl

private theorem turn_eq_iff {s t : ℝ} : turn s = turn t ↔ ∃ n : ℤ, s = t + n := by
  rw [turn, turn, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg Complex.im h
    simp at h1
    have : (0 : ℝ) < 2 * π := by positivity
    nlinarith
  · rw [h]
    push_cast
    ring

/-- **The band of a disc.**  When the boundary circle of a smoothly embedded closed disc lies in a
regular zero set, it is the core of a band there, with the same parametrisation. -/
theorem exists_band_of_disc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {f : ℂ → N} {U : Set ℂ}
    (hU : IsOpen U) (hBU : closedBall (0 : ℂ) 1 ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) (hi : InjOn f (closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z))
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, h (f z) = 0) :
    ∃ a : WaldhausenSphere.Band h, EqOn a.toFun f (sphere 0 1) := by
  obtain ⟨Θ, ρ, g, hΘs, hΘ, hΘ', hρ, hg, hgi, hgd, hΘg⟩ := exists_spaceCoordinates hU hBU hf hi hd
  have hΘt : ∀ x, Θ x ∈ Θ.target := fun x => Θ.map_source (hΘs ▸ mem_univ x)
  have hΘl : ∀ x, Θ.symm (Θ x) = x := fun x => Θ.left_inv (hΘs ▸ mem_univ x)
  have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h ∘ Θ) := hh.comp hΘ
  have hreg' : ∀ x, (h ∘ Θ) x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (h ∘ Θ) x ≠ 0 := by
    intro x hx hz
    refine hreg (Θ x) hx ?_
    have h1 : h =ᶠ[𝓝 (Θ x)] (h ∘ Θ) ∘ Θ.symm := by
      filter_upwards [Θ.open_target.mem_nhds (hΘt x)] with y hy
      rw [comp_apply, comp_apply, Θ.right_inv hy]
    rw [h1.mfderiv_eq, mfderiv_comp (Θ x) (hh'.mdifferentiableAt (by simp))
      ((hΘ'.contMDiffAt (Θ.open_target.mem_nhds (hΘt x))).mdifferentiableAt (by simp)), hΘl, hz]
    exact ContinuousLinearMap.zero_comp _
  have hball : ∀ t, turn t ∈ ball (0 : ℂ) ρ := fun t =>
    mem_ball_zero_iff.2 ((norm_turn t).trans_lt hρ)
  have hγ : ContDiff ℝ ∞ (g ∘ turn) := contDiff_iff_contDiffAt.2 fun t =>
    (hg.contDiffAt (isOpen_ball.mem_nhds (hball t))).comp t contDiff_turn.contDiffAt
  obtain ⟨a, ha, -, -⟩ := WaldhausenSphere.exists_band_of_curve
    (Manifold.Orientation.euclidean 3) hh' hreg' (γ := g ∘ turn) hγ.contMDiff
    (fun t => congrArg g (turn_eq_iff.2 ⟨1, by simp⟩))
    (fun t => by
      have h1 := ((hg.contDiffAt (isOpen_ball.mem_nhds (hball t))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_turn t)
      rw [mfderiv_eq_fderiv]
      intro h2
      have h3 : fderiv ℝ (g ∘ turn) t 1 = fderiv ℝ g (turn t) ((2 * π : ℝ) * Complex.I * turn t) :=
        fderiv_apply_one_eq_deriv.trans h1.deriv
      have h4 : ((2 * π : ℝ) * Complex.I * turn t : ℂ) = 0 :=
        hgd _ (hball t) ((h3.symm.trans h2).trans (map_zero _).symm)
      have h5 := congrArg norm h4
      simp [norm_turn, Real.pi_ne_zero] at h5)
    (fun t => by
      show h (Θ (g (turn t))) = 0
      rw [hΘg _ (hball t)]
      exact h0 _ (mem_sphere_zero_iff_norm.2 (norm_turn t)))
    (fun s t hst => turn_eq_iff.1 (hgi (hball s) (hball t) hst)) isOpen_univ (subset_univ _)
  refine ⟨{ toFun := Θ ∘ a.toFun
            contMDiffOn := hΘ.comp_contMDiffOn a.contMDiffOn
            injOn := fun z hz w hw hzw => a.injOn hz hw (by
              rw [← hΘl (a.toFun z), ← hΘl (a.toFun w)]
              exact congrArg Θ.symm hzw)
            exists_leftInverse := fun z hz => ?_
            map_eq_zero := a.map_eq_zero }, fun z hz => ?_⟩
  · obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse z hz
    refine ⟨P ∘ Θ.symm, ContMDiffAt.comp _ (by rwa [comp_apply, hΘl])
      (hΘ'.contMDiffAt (Θ.open_target.mem_nhds (hΘt _))), hPa.mono fun v hv => ?_⟩
    rw [comp_apply, comp_apply, hΘl, hv]
  · have hz1 := mem_sphere_zero_iff_norm.1 hz
    have h1 : turn (Complex.arg z / (2 * π)) = z := by
      have h2 := Complex.norm_mul_exp_arg_mul_I z
      rw [hz1, Complex.ofReal_one, one_mul] at h2
      rw [turn, mul_div_cancel₀ _ (by positivity), h2]
    have h3 := ha (Complex.arg z / (2 * π))
    rw [Circle.coe_exp] at h3
    show Θ (a.toFun z) = f z
    rw [← hΘg z (mem_ball_zero_iff.2 (hz1.trans_lt hρ))]
    refine congrArg Θ ?_
    nth_rewrite 1 [← h1]
    exact h3.trans (congrArg g h1)

end Published2.Links.Manifold3
