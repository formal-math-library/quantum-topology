/-
Charts about smoothly embedded discs of three-manifolds.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneThickening
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.FurtherNotions.KirbySlide.Piece
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Charts about smoothly embedded discs

A closed disc that is smoothly embedded in a three-manifold extends to a slightly larger one, and
there are coordinates about it in which it is the flat disc of radius one.

## Main results

* `Published2.Links.Manifold3.exists_discThickening`: the coordinates.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [IsManifold (𝓡 3) ∞ N]

/-- A smoothly embedded closed disc is injective on a larger disc, with injective differential. -/
theorem exists_larger_disc {f : ℂ → N} {U : Set ℂ} (hU : IsOpen U)
    (hBU : closedBall (0 : ℂ) 1 ⊆ U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U)
    (hi : InjOn f (closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) :
    ∃ ρ, 1 < ρ ∧ ball (0 : ℂ) ρ ⊆ U ∧ InjOn f (ball 0 ρ) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z) := by
  obtain ⟨V, hV, hBV, hVi⟩ := hi.exists_isOpen_superset (isCompact_closedBall _ _)
    (fun z hz => (hf.continuousOn).continuousAt (hU.mem_nhds (hBU hz)))
    fun z hz => Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
      ((hf.contMDiffAt (hU.mem_nhds (hBU hz))).of_le (by simp)) (hd z hz)
  have hO := FurtherNotions.KirbySlide.isOpen_setOf_injective_mfderiv hU hf
  obtain ⟨c, hc, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hV.inter hO) fun z hz => ⟨hBV hz, hBU hz, hd z hz⟩
  rw [thickening_closedBall hc zero_le_one] at hsub
  exact ⟨c + 1, by linarith, fun z hz => (hsub hz).2.1, hVi.mono fun z hz => (hsub hz).1,
    fun z hz => (hsub hz).2.2⟩

/-- **Coordinates about a smooth disc.**  About a smoothly embedded closed disc there are
coordinates of the plane times the line in which the disc is the unit disc at height zero. -/
theorem exists_discThickening {f : ℂ → N} {U : Set ℂ} (hU : IsOpen U)
    (hBU : closedBall (0 : ℂ) 1 ⊆ U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U)
    (hi : InjOn f (closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℝ) N, closedBall 0 1 ×ˢ {0} ⊆ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Φ Φ.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Φ.symm Φ.target ∧
      ∀ z, (z, (0 : ℝ)) ∈ Φ.source → Φ (z, 0) = f z := by
  obtain ⟨ρ, hρ, hρU, hρi, hρd⟩ := exists_larger_disc hU hBU hf hi hd
  set σ := OpenPartialHomeomorph.univBall (0 : ℂ) ρ
  have hρ0 : 0 < ρ := by linarith
  have hσs : σ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hσt : σ.target = ball 0 ρ := OpenPartialHomeomorph.univBall_target _ hρ0
  have hσ : ContDiff ℝ ∞ σ := OpenPartialHomeomorph.contDiff_univBall
  have hσ' : ContDiffOn ℝ ∞ σ.symm (ball 0 ρ) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hσm : ∀ w, σ w ∈ ball (0 : ℂ) ρ := fun w => hσt ▸ σ.map_source (hσs ▸ mem_univ w)
  have hl : ∀ w, σ.symm (σ w) = w := fun w => σ.left_inv (hσs ▸ mem_univ w)
  have hr : ∀ z ∈ ball (0 : ℂ) ρ, σ (σ.symm z) = z := fun z hz => σ.right_inv (hσt ▸ hz)
  have hσd : ∀ w, Injective (fderiv ℝ σ w) := fun w => by
    have h1 : HasFDerivAt (σ.symm ∘ σ) ((fderiv ℝ σ.symm (σ w)).comp (fderiv ℝ σ w)) w :=
      ((hσ'.contDiffAt (isOpen_ball.mem_nhds (hσm w))).differentiableAt (by simp)).hasFDerivAt.comp
        w (hσ.differentiable (by simp) w).hasFDerivAt
    rw [show σ.symm ∘ σ = id from funext hl] at h1
    exact fun u v huv => by
      simpa using (DFunLike.congr_fun (h1.unique (hasFDerivAt_id w)) u).symm.trans
        ((congrArg _ huv).trans (DFunLike.congr_fun (h1.unique (hasFDerivAt_id w)) v))
  -- the disc as part of an embedded plane
  set P : ℂ → N := f ∘ σ
  have hP : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ P univ :=
    hf.comp hσ.contMDiff.contMDiffOn fun w _ => hρU (hσm w)
  have hPd : ∀ w ∈ univ, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) P w) := fun w _ => by
    rw [mfderiv_comp w ((hf.contMDiffAt (hU.mem_nhds (hρU (hσm w)))).mdifferentiableAt (by simp))
      (hσ.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hρd _ (hσm w)).comp (hσd w)
  have hPi : InjOn P univ := fun v _ w _ hvw => by
    rw [← hl v, ← hl w, hρi (hσm v) (hσm w) hvw]
  have hK : IsCompact (σ.symm '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn
    (hσ'.continuousOn.mono (closedBall_subset_ball hρ))
  obtain ⟨a, ha⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨B, W, hB, hW⟩ := FloerAnalysis.MOV.isThickenedOn_box isOpen_univ hP hPd
    (subset_univ (Icc (-a) a ×ℂ Icc (-a) a)) (hPi.mono (subset_univ _))
  have hKW : ∀ z ∈ closedBall (0 : ℂ) 1, (σ.symm z, (0 : ℝ)) ∈ W := fun z hz => by
    have h1 := mem_closedBall_zero_iff.1 (ha (mem_image_of_mem _ hz))
    exact hW _ ⟨abs_le.1 ((Complex.abs_re_le_norm _).trans h1),
      abs_le.1 ((Complex.abs_im_le_norm _).trans h1)⟩
  -- the thickened plane read over the disc
  set τ : ℂ × ℝ → ℂ × ℝ := fun q => (σ.symm q.1, q.2)
  have hO : IsOpen (ball (0 : ℂ) ρ ×ˢ (univ : Set ℝ)) := isOpen_ball.prod isOpen_univ
  have hτ : ContDiffOn ℝ ∞ τ (ball (0 : ℂ) ρ ×ˢ univ) :=
    (hσ'.comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd
  set V : Set (ℂ × ℝ) := ball (0 : ℂ) ρ ×ˢ univ ∩ τ ⁻¹' W
  have hV : IsOpen V := hτ.continuousOn.isOpen_inter_preimage hO hB.isOpen
  have hKV : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ V := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    exact ⟨⟨closedBall_subset_ball hρ hz, trivial⟩, hKW z hz⟩
  have hBτ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (B ∘ τ) V := fun q hq =>
    ((hB.isLocalDiffeomorphAt _ hq.2).contMDiffAt.comp q
      (hτ.contDiffAt (hO.mem_nhds hq.1)).contMDiffAt).contMDiffWithinAt
  have hB0 : ∀ z, (z, (0 : ℝ)) ∈ V → B (τ (z, 0)) = f z := fun z hz =>
    (hB.eq _ hz.2).trans (congrArg f (hr z hz.1.1))
  obtain ⟨Φ, hΦK, hΦV, hΦ, hΦs, hΦs'⟩ := Canon.exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex])
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_singleton) hV hKV hBτ (by
      rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩ ⟨w, s⟩ ⟨hw, rfl : s = 0⟩ e
      rw [comp_apply, comp_apply, hB0 z (hKV ⟨hz, rfl⟩), hB0 w (hKV ⟨hw, rfl⟩)] at e
      exact congrArg (fun v : ℂ => (v, (0 : ℝ))) (hi hz hw e)) fun q hq => by
      obtain ⟨d, hd, hdB⟩ := hB.isLocalDiffeomorphAt _ (hKV hq).2
      have hdq : (B ∘ τ) q = d (τ q) := hdB hd
      refine ⟨(fun p => (σ p.1, p.2)) ∘ d.symm, ?_, ?_⟩
      · rw [hdq]
        exact ((hσ.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffAt.comp _
          (d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds (d.map_source' hd)))
      · have hτq : ContinuousAt τ q := (hτ.contDiffAt (hO.mem_nhds (hKV hq).1)).continuousAt
        filter_upwards [hτq.eventually_mem (d.open_source.mem_nhds hd),
          hO.mem_nhds (hKV hq).1] with y hy hyρ
        have h1 : d.symm (B (τ y)) = τ y := by
          rw [hdB hy]
          exact d.left_inv' hy
        show (σ (d.symm (B (τ y))).1, (d.symm (B (τ y))).2) = y
        rw [h1]
        exact Prod.ext (hr _ hyρ.1) rfl
  exact ⟨Φ, hΦK, hΦs, hΦs', fun z hz => by rw [hΦ]; exact hB0 z (hΦV hz)⟩

end Published2.Links.Manifold3
