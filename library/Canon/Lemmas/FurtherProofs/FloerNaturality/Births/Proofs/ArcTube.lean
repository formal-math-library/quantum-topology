/-
An embedded plane about the arc of a dual circle.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualArcs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StraightDual
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TubeGluing

/-!
# The plane about the arc of a dual circle

A dual circle that crosses the circle of a cut straight becomes an arc of the capped surface between
the two new points. The arc is a segment of an embedded plane, which near its ends is given by the
two caps.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.exists_tube`.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

section End

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- The point of the plane with angle `q.1` turns and signed radius `q.2`. -/
def turnPair (q : ℝ × ℝ) : ℝ × ℝ := (q.2 * Real.cos (2 * π * q.1), q.2 * Real.sin (2 * π * q.1))

/-- The polar coordinates of the points of the first axis. -/
theorem turnPair_zero (x : ℝ) : turnPair (0, x) = (x, 0) := by simp [turnPair]

/-- The change to polar coordinates is smooth. -/
theorem contDiff_turnPair : ContDiff ℝ ∞ turnPair := by
  unfold turnPair
  fun_prop

/-- The differential of the polar coordinates on the first axis, the second coordinate. -/
theorem snd_fderiv_turnPair (x : ℝ) (v : ℝ × ℝ) :
    (fderiv ℝ turnPair (0, x) v).2 = 2 * π * x * v.1 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.2 * Real.sin (2 * π * q.1)) _ (0, x) :=
    hasFDerivAt_snd.fun_mul ((hasFDerivAt_fst.const_mul (2 * π)).sin)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ)).comp (0, x)
    (contDiff_turnPair.differentiable (by simp) (0, x)).hasFDerivAt
  have h3 := congrArg (· v) (h2.unique h1)
  simpa [mul_comm, mul_left_comm] using h3

/-- One end of the plane about an arc: polar coordinates are straightened. -/
theorem exists_tubeEnd {D N : ℝ × ℝ → M} {A : ℝ × ℝ → ℝ × ℝ}
    (hD : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ D)
    (hN : ∀ x ∈ Ioc (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ N (x, 0))
    (hA : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ A q) (hA0 : ∀ᶠ x in 𝓝 0, A (x, 0) = (0, x))
    (hAd : 0 < (fderiv ℝ A 0 (0, 1)).1)
    (h : ∀ᶠ q in 𝓝 0, 0 < (A q).2 → N q = D (turnPair (A q))) :
    ∃ T : ℝ × ℝ → M, T =ᶠ[𝓝 0] D ∧ (∀ q, 1 / 2 ≤ q.1 → T q = N q) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, T (x, 0) = N (x, 0)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T (x, 0) := by
  have hAd' : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), 0 < (fderiv ℝ A q (0, 1)).1 :=
    ((hA.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).fst.eventually (lt_mem_nhds hAd)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), _ := ((Continuous.prodMk_left (0 : ℝ)).tendsto 0).eventually
    (hAd'.and (hA.eventually_nhds.and h.eventually_nhds))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (hev.and hA0.eventually_nhds)
  have hall : ∀ x, 0 < x → x < r → _ := fun x h0 hx => hr' (y := x) (by
    rwa [Real.dist_eq, sub_zero, abs_of_pos h0])
  have hND : ∀ x, 0 < x → x < r → N (x, 0) = D (x, 0) := fun x h0 hx => by
    obtain ⟨⟨-, -, h1⟩, h2⟩ := hall x h0 hx
    rw [h1.self_of_nhds (by rwa [h2.self_of_nhds]), h2.self_of_nhds, turnPair_zero]
  set c := min (r / 2) (1 / 4) with hc
  have hc0 : 0 < c := lt_min (half_pos hr) (by norm_num)
  have hcr : c < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hc1 : c ≤ 1 / 4 := min_le_right _ _
  obtain ⟨⟨hd, hAs, hN'⟩, hA0'⟩ := hall c hc0 hcr
  have hA00 := hA0'.self_of_nhds
  have hpos : ∀ᶠ q in 𝓝 (c, (0 : ℝ)), 0 < (A q).2 :=
    hAs.self_of_nhds.continuousAt.snd.eventually (lt_mem_nhds (show 0 < (A (c, 0)).2 by rwa [hA00]))
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5⟩ := exists_glued_plane (hD (c, 0)) (k := turnPair ∘ A)
    (T₂ := N) (hAs.mono fun q hq => contDiff_turnPair.contDiffAt.comp q hq)
    (hA0'.mono fun x hx => by rw [comp_apply, hx, turnPair_zero]) (by
      rw [fderiv_comp _ (contDiff_turnPair.differentiable (by simp) _)
        (hAs.self_of_nhds.differentiableAt (by simp)), hA00]
      rw [ContinuousLinearMap.comp_apply, snd_fderiv_turnPair]
      positivity) ((hN'.and hpos).mono fun q hq => hq.1 hq.2) (half_pos hc0)
  refine ⟨T, ?_, fun q hq => hT2 q (by linarith), fun x hx => ?_, fun x hx => hT5 x
    (fun _ => hD _) fun h => hN x ⟨hc0.trans h, hx.2⟩⟩
  · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (half_pos hc0))] with q hq
    exact hT1 q (by linarith)
  · rcases le_total x c with h | h
    · rw [hT3 x h, hND x hx.1 (h.trans_lt hcr)]
    · exact hT4 x h

/-- The change of coordinates between two local diffeomorphisms. -/
theorem exists_transition {f f' : ℝ × ℝ → M} {p p' : ℝ × ℝ}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f p)
    (hf' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f' p') (h : f p = f' p') :
    ∃ φ : ℝ × ℝ → ℝ × ℝ, φ p' = p ∧ (∀ᶠ q in 𝓝 p', ContDiffAt ℝ ∞ φ q) ∧
      (∀ᶠ q in 𝓝 p', f (φ q) = f' q) ∧ ∀ v, fderiv ℝ φ p' v = 0 → v = 0 := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (hf.localInverse ∘ f') p' :=
    hf'.comp _ _ (h ▸ hf.localInverse_isLocalDiffeomorphAt)
  refine ⟨hf.localInverse ∘ f', ?_, ?_, ?_, fun v hv => ?_⟩
  · rw [comp_apply, ← h]
    exact hf.localInverse_left_inv hf.localInverse_mem_target
  · obtain ⟨Φ, hΦ, he⟩ := h1
    exact eventually_of_mem (Φ.open_source.mem_nhds hΦ) fun p hp =>
      contMDiffAt_iff_contDiffAt.1 (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hp, he⟩)
  · filter_upwards [hf'.contMDiffAt.continuousAt.eventually_mem
      (hf.localInverse.open_source.mem_nhds (h ▸ hf.localInverse_mem_source))] with q hq
    exact hf.localInverse_right_inv hq
  · have h2 : Injective (fderiv ℝ (hf.localInverse ∘ f') p') := by
      rw [← mfderiv_eq_fderiv]
      exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective
    exact (injective_iff_map_eq_zero _).1 h2 v hv

end End

variable {F : BasedSurface} {K : Cut F}

/-- A non-zero number has a sign. -/
private theorem exists_sign {d : ℝ} (hd : d ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * d := by
  rcases hd.lt_or_gt with h | h
  · exact ⟨-1, .inr rfl, mul_pos_of_neg_of_neg (by norm_num) h⟩
  · exact ⟨1, .inl rfl, mul_pos zero_lt_one h⟩

/-- A band about a dual circle that crosses straight, read near the crossing in the strip of the
cut. -/
theorem Cut.Dual.IsStraight.exists_band {e : K.Dual} (he : e.IsStraight) :
    ∃ (B : ℝ × ℝ → F) (u : ℝ → ℝ) (A : ℝ × ℝ → ℝ × ℝ),
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ B ∧ (∀ q : ℝ × ℝ, B (q.1 + 1, q.2) = B q) ∧
      (∀ s t : ℝ, B (s, 0) = B (t, 0) → ∃ m : ℤ, t = s + m) ∧
      (range fun t : ℝ => B (t, 0)) = e.curve.range ∧ (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ u s) ∧
      u 0 = 0 ∧ 0 < deriv u 0 ∧ (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ A q) ∧
      (∀ᶠ q in 𝓝 0, K.cap.band (A q) = B (u q.1, q.2)) ∧ (∀ᶠ x in 𝓝 0, A (x, 0) = (0, x)) ∧
      0 < (fderiv ℝ A 0 (0, 1)).1 := by
  obtain ⟨ε, hε, hline⟩ := he
  obtain ⟨B, hB, hB0, -⟩ := exists_annularBand_subset F.surface.orientation isOpen_univ
    (subset_univ e.curve.range)
  have hcore : ∀ t, B (t, 0) = e.curve t := fun t => by rw [← hB0]; rfl
  obtain ⟨t₀, ht₀⟩ := hline 0 (by simpa)
  have hb := K.cap.isAnnularBand_band
  set b := K.cap.band with hbdef
  have hb0 : b (0, 0) = B (t₀, 0) := by rw [hcore, ← ht₀]
  -- the line in the band
  obtain ⟨φ, hφ0, hφ, hφb, hφd⟩ := exists_transition (hB.isLocalDiffeomorph (t₀, 0))
    (hb.isLocalDiffeomorph (0, 0)) hb0.symm
  have hφ1 := (hφ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hline' : ∀ᶠ s : ℝ in 𝓝 0, (φ (0, s)).2 = 0 ∧ B ((φ (0, s)).1, 0) = b (0, s) := by
    filter_upwards [((Continuous.prodMk_right (0 : ℝ)).tendsto 0).eventually hφb,
      Metric.ball_mem_nhds 0 hε] with s hs hsε
    obtain ⟨t, ht⟩ := hline s (by simpa using hsε)
    have h2 : (φ (0, s)).2 = 0 :=
      (hB.injective_mod _ (t, 0) (hs.trans (ht.symm.trans (hcore t).symm))).1
    exact ⟨h2, (congrArg B (Prod.ext rfl h2.symm : ((φ (0, s)).1, (0 : ℝ)) = φ (0, s))).trans hs⟩
  set d := (fderiv ℝ φ (0, 0) (0, 1)).1 with hd
  have hs : HasDerivAt (fun s : ℝ => φ (0, s)) (fderiv ℝ φ (0, 0) (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((0 : ℝ), s)) 0 hφ1
      ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0))
  have hd2 : (fderiv ℝ φ (0, 0) (0, 1)).2 = 0 :=
    (hasFDerivAt_snd.comp_hasDerivAt 0 hs).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (hline'.mono fun s hs => hs.1))
  have hd0 : d ≠ 0 := fun h => by
    simpa using hφd (0, 1) (Prod.ext h hd2)
  -- the band in the strip
  obtain ⟨ψ, hψ0, hψ, hψb, hψd⟩ := exists_transition (hb.isLocalDiffeomorph (0, 0))
    (hB.isLocalDiffeomorph (t₀, 0)) hb0
  set m : ℝ × ℝ → ℝ × ℝ := fun q => ((φ (0, q.1)).1, q.2) with hm
  have hm0 : m 0 = (t₀, 0) := by simp [hm, hφ0]
  have hms : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ m q := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℝ), q.1) := contDiff_const.prodMk contDiff_fst
    filter_upwards [(h1.continuous.tendsto 0).eventually hφ] with q hq
    exact (hq.comp q h1.contDiffAt).fst.prodMk contDiffAt_snd
  have hmd : HasFDerivAt m ((d • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 := by
    have h1 := hasFDerivAt_fst.comp_hasDerivAt 0 hs
    change HasDerivAt (fun s : ℝ => (φ (0, s)).1) d 0 at h1
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => (φ (0, q.1)).1) (d • .fst ℝ ℝ ℝ) 0 :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ => (φ (0, s)).1) (0 : ℝ × ℝ) h1 hasFDerivAt_fst
    exact h2.prodMk hasFDerivAt_snd
  have hmt : Tendsto m (𝓝 0) (𝓝 (t₀, 0)) := hm0 ▸ hmd.continuousAt
  have hx0 : Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : ℝ)).tendsto 0
  have hψm : Tendsto (ψ ∘ m) (𝓝 0) (𝓝 (0, 0)) :=
    Tendsto.comp (hψ0 ▸ hψ.self_of_nhds.continuousAt) hmt
  have hA0 : ∀ᶠ x in 𝓝 (0 : ℝ), ψ (m (x, 0)) = (0, x) := by
    obtain ⟨Φ, hΦ, he⟩ := hb.isLocalDiffeomorph (0, 0)
    have hΦ' := Φ.open_source.mem_nhds hΦ
    filter_upwards [hline', hx0.eventually (hmt.eventually hψb), hx0.eventually
      (hψm.eventually_mem hΦ'), ((Continuous.prodMk_right (0 : ℝ)).tendsto 0).eventually_mem hΦ']
      with x h1 h2 h3 h4
    exact he.injOn_iff.2 Φ.injOn h3 h4 (h2.trans h1.2)
  set v := fderiv ℝ ψ (t₀, 0) (0, 1) with hv
  have hψ1 := (hψ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hv0 : v.1 ≠ 0 := fun h => by
    have h1 : HasDerivAt (fun x : ℝ => ψ (m (x, 0))) (fderiv ℝ ψ (t₀, 0) (d, 0)) 0 := by
      have h2 : HasDerivAt (fun x : ℝ => m (x, 0)) (d, 0) 0 :=
        (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, (0 : ℝ))) 0 hmd
          ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0))).congr_deriv (by simp)
      exact HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => m (x, 0)) 0 (hm0 ▸ hψ1) h2
    have h2 := h1.unique (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hasDerivAt_id 0)).congr_of_eventuallyEq hA0)
    have h3 := hψd ((0, 1) - v.2 • (d, 0)) (by
      rw [map_sub, map_smul, h2]
      ext
      · simpa using h
      · simp [hv])
    simpa using congrArg Prod.snd h3
  obtain ⟨σ, hσ, hσd⟩ := exists_sign hd0
  obtain ⟨τ, hτ, hτv⟩ := exists_sign hv0
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσσ
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτv
  set n : ℝ × ℝ → ℝ × ℝ := fun q => (t₀ + σ * q.1, τ * q.2) with hn
  have hnl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ n := isLocalDiffeomorph_prodMap
    (σ := fun t => t₀ + σ * t) (τ := fun t => τ * t) (by fun_prop) (by fun_prop)
    (fun t => by simpa) fun t => by simpa
  set ρ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, τ * q.2) with hρ
  have hρs : ContDiff ℝ ∞ ρ := by fun_prop
  have hρ0 : ρ 0 = 0 := by simp [hρ]
  have hρt : Tendsto ρ (𝓝 0) (𝓝 0) := by
    have := hρs.continuous.tendsto 0
    rwa [hρ0] at this
  refine ⟨B ∘ n, fun s => σ * ((φ (0, s)).1 - t₀), ψ ∘ m ∘ ρ,
    fun q => (hnl q).comp _ _ (hB.isLocalDiffeomorph _), fun q => ?_, fun s t h => ?_, ?_, ?_,
    by simp [hφ0], ?_, ?_, ?_, ?_, ?_⟩
  · show B (t₀ + σ * (q.1 + 1), τ * q.2) = B (t₀ + σ * q.1, τ * q.2)
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul, ← add_assoc, hB.periodic]
    · rw [← hB.periodic]
      ring_nf
  · obtain ⟨k, hk⟩ := (hB.injective_mod _ _ h).2
    change t₀ + σ * t = t₀ + σ * s + k at hk
    rcases hσ with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · refine Subset.antisymm ?_ ?_
    · rintro - ⟨t, rfl⟩
      exact ⟨t₀ + σ * t, by rw [← hcore]; simp [hn]⟩
    · rintro - ⟨t, rfl⟩
      refine ⟨σ * (t - t₀), ?_⟩
      show B (t₀ + σ * (σ * (t - t₀)), τ * 0) = _
      rw [← mul_assoc, hσσ, one_mul, add_sub_cancel, mul_zero, hcore]
  · filter_upwards [((Continuous.prodMk_right (0 : ℝ)).tendsto 0).eventually hφ] with s hs
    exact contDiffAt_const.mul ((hs.comp s (contDiff_prodMk_right (0 : ℝ)).contDiffAt).fst.sub
      contDiffAt_const)
  · have h1 := hasFDerivAt_fst.comp_hasDerivAt 0 hs
    change HasDerivAt (fun s : ℝ => (φ (0, s)).1) d 0 at h1
    rw [((h1.sub_const t₀).const_mul σ).deriv]
    exact hσd
  · filter_upwards [hρt.eventually hms, hρt.eventually (hmt.eventually hψ)] with q h1 h2
    exact h2.comp q (h1.comp q hρs.contDiffAt)
  · filter_upwards [hρt.eventually (hmt.eventually hψb)] with q h1
    refine h1.trans (congrArg B (Prod.ext ?_ rfl))
    show (φ (0, q.1)).1 = t₀ + σ * (σ * ((φ (0, q.1)).1 - t₀))
    rw [← mul_assoc, hσσ, one_mul, add_sub_cancel]
  · filter_upwards [hA0] with x hx
    rw [← hx]
    simp [hρ]
  · have hρd : HasFDerivAt ρ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (τ • .snd ℝ ℝ ℝ)) 0 :=
      HasFDerivAt.prodMk hasFDerivAt_fst (τ • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    rw [← hρ0] at hmd
    have h0 : HasFDerivAt ψ (fderiv ℝ ψ (t₀, 0)) ((m ∘ ρ) 0) := by
      rwa [comp_apply, hρ0, hm0]
    have h1 : HasFDerivAt (ψ ∘ m ∘ ρ) _ 0 := h0.comp 0 (hmd.comp 0 hρd)
    rw [h1.fderiv]
    have h2 : fderiv ℝ ψ (t₀, 0) (0, τ) = τ • v := by
      rw [hv, ← map_smul]
      simp
    simpa [h2] using hτv

/-- The Euclidean plane as a product. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- Polar coordinates in the two planes. -/
theorem planeEquiv_symm_turnPair (q : ℝ × ℝ) : planeEquiv.symm (turnPair q) = turnPolar q := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  have h : ∀ z : ℂ, planeEquiv (Complex.orthonormalBasisOneI.repr z) = (z.re, z.im) := fun z => by
    simp [planeEquiv]
  rw [turnPolar, h, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rfl

/-- The surface along the arc of a dual circle that crosses straight. -/
theorem Cut.Dual.IsStraight.exists_axis {e : K.Dual} (he : e.IsStraight) :
    ∃ T : ℝ × ℝ → K.base,
      (∀ x ∈ Icc (-1 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ T (x, 0)) ∧
      InjOn (fun x => T (x, 0)) (Icc (-1) 1) ∧ (fun x => T (x, 0)) '' Icc (-1) 1 = e.arc ∧
      (∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), T (v 0 - 1, v 1) = K.cap.disc₁ v) ∧
      ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), T (1 - v 0, v 1) = K.cap.disc₂ v := by
  obtain ⟨B, u, A, hB, hper, hinj, hrange, hu, hu0, hud, hA, hAb, hA0, hAd⟩ := he.exists_band
  have hu' : ∀ᶠ t in 𝓝 (2 : ℝ), ContDiffAt ℝ ∞ (fun t => 1 + u (t - 2)) t := by
    have h1 : Tendsto (fun t : ℝ => t - 2) (𝓝 2) (𝓝 0) := by
      have := (continuous_sub_right (2 : ℝ)).tendsto 2
      rwa [sub_self] at this
    filter_upwards [h1.eventually hu] with t ht
    exact contDiffAt_const.add (ht.comp t (contDiffAt_id.sub contDiffAt_const))
  have hud' : 0 < deriv (fun t => 1 + u (t - 2)) 2 := by
    rwa [deriv_const_add, deriv_comp_sub_const, sub_self]
  obtain ⟨θ, hθ, hθd, hθ0, hθ2⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (t₀ := 0) (t₁ := 2) (by norm_num) hu hu' (by simp) hud hud'
  have hmono := strictMono_of_deriv_pos hθd
  have hθ0' : θ 0 = 0 := hθ0.self_of_nhds.trans hu0
  have hθ2' : θ 2 = 1 := hθ2.self_of_nhds.trans (by simp [hu0])
  -- the surface along the dual circle off the crossing
  have hcore : ∀ t : ℝ, B (t, 0) ∈ e.curve.range := fun t => hrange ▸ ⟨t, rfl⟩
  have hB0 : B (0, 0) ∈ K.curve.range := by
    have h1 := hAb.self_of_nhds
    rw [show A 0 = (0, 0) from hA0.self_of_nhds, Prod.fst_zero, hu0, K.cap.band_core] at h1
    exact ⟨0, h1⟩
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, B (t, 0) ∉ K.curve.range := fun t ht h => by
    obtain ⟨x, hx⟩ := e.crossing
    have h2 : ∀ t : ℝ, B (t, 0) ∈ K.curve.range → B (t, 0) = x := fun t h =>
      mem_singleton_iff.1 (hx ▸ ⟨h, hcore t⟩)
    obtain ⟨m, hm⟩ := hinj 0 t ((h2 0 hB0).trans (h2 t h).symm)
    rw [hm, zero_add] at ht
    have h3 : (0 : ℤ) < m := by exact_mod_cast ht.1
    have h4 : m < (1 : ℤ) := by exact_mod_cast ht.2
    omega
  set N : ℝ × ℝ → K.base := fun q => K.cap.toFun (B (θ q.1, q.2)) with hN
  have hθm : ∀ x ∈ Ioo (0 : ℝ) 2, θ x ∈ Ioo 0 1 := fun x hx =>
    ⟨hθ0' ▸ hmono hx.1, hθ2' ▸ hmono hx.2⟩
  have hNl : ∀ x ∈ Ioo (0 : ℝ) 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ N (x, 0) := fun x hx =>
    ((isLocalDiffeomorph_prodMap hθ contDiff_id (fun t => (hθd t).ne') (by simp) (x, 0)).comp _ _
      (hB _)).comp _ _ (K.isLocalDiffeomorphAt_toFun (hoff _ (hθm x hx)))
  have hD : ∀ b, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (K.disc b ∘ planeEquiv.symm) := fun b q =>
    (planeEquiv.symm.toDiffeomorph.isLocalDiffeomorph q).comp _ _ (K.isLocalDiffeomorph_disc b _)
  have hDp : ∀ (b : Bool) (q : ℝ × ℝ), q.2 ≠ 0 → decide (0 < q.2) = b →
      K.cap.toFun (K.cap.band q) = (K.disc b ∘ planeEquiv.symm) (turnPair (q.1, |q.2|)) :=
    fun b q hq hb => by rw [comp_apply, planeEquiv_symm_turnPair, K.toFun_band hq, hb]
  obtain ⟨T₁, h10, h11, h12, h13⟩ := exists_tubeEnd (hD true) (N := N)
    (fun x hx => hNl x ⟨hx.1, by linarith [hx.2]⟩) hA hA0 hAd (by
      filter_upwards [hAb, (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually hθ0] with q h1 h2 h3
      rw [hN]
      simp only
      rw [h2, ← h1, hDp true _ h3.ne' (by simpa), abs_of_pos h3])
  -- the other end, seen from the other side
  set ρ : ℝ × ℝ → ℝ × ℝ := fun q => (-q.1, q.2) with hρ
  have hρs : ContDiff ℝ ∞ ρ := by fun_prop
  have hρ0 : ρ 0 = 0 := by simp [hρ]
  have hρt : Tendsto ρ (𝓝 0) (𝓝 0) := by
    have := hρs.continuous.tendsto 0
    rwa [hρ0] at this
  obtain ⟨T₂, h20, h21, h22, h23⟩ := exists_tubeEnd (hD false) (N := fun q => N (2 - q.1, q.2))
    (A := fun q => ((A (ρ q)).1, -(A (ρ q)).2)) (fun x hx =>
      (isLocalDiffeomorph_prodMap (σ := fun t => 2 - t) (by fun_prop) contDiff_id (by simp)
        (by simp) (x, 0)).comp _ _ (hNl (2 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)) (by
      filter_upwards [hρt.eventually hA] with q hq
      have h1 := hq.comp q hρs.contDiffAt
      exact h1.fst.prodMk h1.snd.neg) (by
      filter_upwards [(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hA0] with x hx
      simp [hρ, hx]) (by
      have h1 : HasFDerivAt ρ ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (.snd ℝ ℝ ℝ)) 0 :=
        HasFDerivAt.prodMk (-ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt hasFDerivAt_snd
      have h2 : HasFDerivAt A (fderiv ℝ A 0) (ρ 0) :=
        hρ0.symm ▸ (hA.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have h3 := h2.comp 0 h1
      have h4 : HasFDerivAt (fun q => ((A (ρ q)).1, -(A (ρ q)).2)) _ 0 := h3.fst.prodMk h3.snd.neg
      rw [h4.fderiv]
      simpa using hAd) (by
      have h1 : Tendsto (fun q : ℝ × ℝ => 2 - q.1) (𝓝 0) (𝓝 2) :=
        (continuous_const.sub continuous_fst).tendsto' _ _ (by simp)
      filter_upwards [hρt.eventually hAb, h1.eventually hθ2] with q h2 h3 h4
      have h5 : (A (ρ q)).2 < 0 := neg_pos.1 h4
      show K.cap.toFun (B (θ (2 - q.1), q.2)) = (K.disc false ∘ planeEquiv.symm) (turnPair (_, -_))
      rw [h3, ← abs_of_neg h5, ← hDp false _ h5.ne (by simpa using h5.le), h2,
        ← hper (u (ρ q).1, _), show 2 - q.1 - 2 = (ρ q).1 by simp [hρ], add_comm])
  set T : ℝ × ℝ → K.base := fun q => if q.1 ≤ 0 then T₁ (q.1 + 1, q.2) else T₂ (1 - q.1, q.2)
    with hT
  have hT1 : ∀ q : ℝ × ℝ, q.1 < 1 / 2 → T q = T₁ (q.1 + 1, q.2) := fun q hq => by
    rw [hT]
    simp only
    split_ifs with h
    · rfl
    · rw [h11 _ (by simp only; linarith), h21 _ (by simp only; linarith)]
      simp only
      congr 2
      ring
  have hT2 : ∀ q : ℝ × ℝ, 0 < q.1 → T q = T₂ (1 - q.1, q.2) := fun q hq => if_neg hq.not_ge
  have hTm : ∀ x ∈ Ioo (-1 : ℝ) 1, T (x, 0) = N (x + 1, 0) := fun x hx => by
    rcases le_or_gt x 0 with h | h
    · rw [hT1 _ (by simp only; linarith)]
      exact h12 _ ⟨by linarith [hx.1], by linarith⟩
    · rw [hT2 _ h]
      refine (h22 _ ⟨by linarith [hx.2], by linarith⟩).trans ?_
      simp only
      congr 2
      ring
  have hTl : T (-1, 0) = K.cap.disc₁ 0 := by
    rw [hT1 _ (by norm_num), show ((-1 : ℝ), (0 : ℝ)).1 + 1 = 0 by simp]
    exact h10.self_of_nhds.trans (congrArg (K.disc true) (map_zero planeEquiv.symm))
  have hTr : T (1, 0) = K.cap.disc₂ 0 := by
    rw [hT2 _ (by norm_num), show 1 - ((1 : ℝ), (0 : ℝ)).1 = 0 by simp]
    exact h20.self_of_nhds.trans (congrArg (K.disc false) (map_zero planeEquiv.symm))
  have hIcc : Icc (-1 : ℝ) 1 = insert (-1) (insert 1 (Ioo (-1) 1)) := by
    rw [Ioo_insert_right (by norm_num), Ioc_insert_left (by norm_num)]
  have hIoo : (fun x => T (x, 0)) '' Ioo (-1) 1 =
      K.cap.toFun '' (e.curve.range \ K.curve.range) := by
    refine Subset.antisymm ?_ ?_
    · rintro - ⟨x, hx, rfl⟩
      have h1 := hθm (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨_, ⟨hcore _, hoff _ h1⟩, (hTm x hx).symm⟩
    · rintro - ⟨y, ⟨hy, hyK⟩, rfl⟩
      obtain ⟨t, rfl⟩ := hrange ▸ hy
      have hp : Periodic (fun t : ℝ => B (t, 0)) 1 := fun t => hper (t, 0)
      obtain ⟨s, hs, hst⟩ := hp.exists_mem_Ico₀ one_pos t
      simp only at hst hyK ⊢
      rw [hst] at hyK ⊢
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
        hθ.continuous.continuousOn (hθ0'.symm ▸ hθ2'.symm ▸ ⟨hs.1, hs.2.le⟩ : s ∈ Icc (θ 0) (θ 2))
      have h0 : x ≠ 0 := fun h => hyK (by rwa [h, hθ0'])
      have h2 : x ≠ 2 := fun h => hs.2.ne (by rw [h, hθ2'])
      have h3 : x - 1 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [hx.1.lt_of_ne' h0], by linarith [hx.2.lt_of_ne h2]⟩
      exact ⟨x - 1, h3, (hTm _ h3).trans (by rw [sub_add_cancel])⟩
  have hc : ∀ z ∈ K.cap.centres, z ∉ K.cap.toFun '' (e.curve.range \ K.curve.range) := by
    rintro - hz ⟨x, hx, rfl⟩
    exact K.cap.mapsTo_toFun hx.2 hz
  refine ⟨T, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_or_gt x 0 with h | h
    · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := T₁ ∘ Prod.map (fun t => t + 1) id)
        ((isLocalDiffeomorph_prodMap (σ := fun t => t + 1) (by fun_prop) contDiff_id (by simp)
          (by simp) (x, 0)).comp _ _ (h13 _ ⟨by linarith [hx.1], by linarith⟩)) ?_
      filter_upwards [(continuous_fst.tendsto (x, (0 : ℝ))).eventually
        (gt_mem_nhds (show x < 1 / 2 by linarith))] with q hq
      exact hT1 q hq
    · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := T₂ ∘ Prod.map (fun t => 1 - t) id)
        ((isLocalDiffeomorph_prodMap (σ := fun t => 1 - t) (by fun_prop) contDiff_id (by simp)
          (by simp) (x, 0)).comp _ _ (h23 _ ⟨by linarith [hx.2], by linarith⟩)) ?_
      filter_upwards [(continuous_fst.tendsto (x, (0 : ℝ))).eventually (lt_mem_nhds h)] with q hq
      exact hT2 q hq
  · rw [hIcc, injOn_insert (by simp), injOn_insert (by simp), image_insert_eq, hIoo]
    simp only [hTl, hTr]
    refine ⟨⟨fun x hx y hy h => ?_, hc _ (.inr rfl)⟩, ?_⟩
    · simp only at h
      rw [hTm x hx, hTm y hy] at h
      have h1 := hθm (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h2 := hθm (y + 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨m, hm⟩ := hinj _ _ (K.cap.leftInvOn.injOn (hoff _ h1) (hoff _ h2) h)
      have h3 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [h1.2, h2.1] : (-1 : ℝ) < m)
      have h4 : m < (1 : ℤ) := by exact_mod_cast (by linarith [h1.1, h2.2] : (m : ℝ) < 1)
      obtain rfl : m = 0 := by omega
      have h5 := hmono.injective (a₁ := y + 1) (a₂ := x + 1) (hm.trans (by simp))
      linarith
    · rintro (h | h)
      · exact absurd (K.disc_inj (b := true) (b' := false) h).1 (by simp)
      · exact hc _ (.inl rfl) h
  · rw [hIcc, image_insert_eq, image_insert_eq, hIoo]
    simp only [hTl, hTr]
    exact (insert_union.trans (congrArg _ singleton_union)).symm
  · filter_upwards [(planeEquiv.continuous.tendsto' 0 0 (map_zero _)).eventually h10,
      (planeEquiv.continuous.fst.tendsto' 0 0 (by simp)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2))] with v h1 h2
    rw [hT1 _ (by
      change v 0 < 3 / 2 at h2
      simp only
      linarith)]
    simp only [sub_add_cancel]
    exact h1.trans (congrArg (K.disc true) (planeEquiv.symm_apply_apply v))
  · filter_upwards [(planeEquiv.continuous.tendsto' 0 0 (map_zero _)).eventually h20,
      (planeEquiv.continuous.fst.tendsto' 0 0 (by simp)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with v h1 h2
    rw [hT2 _ (sub_pos.2 h2)]
    simp only [sub_sub_cancel]
    exact h1.trans (congrArg (K.disc false) (planeEquiv.symm_apply_apply v))

/-- **The plane about an arc.** The arc of a dual circle that crosses straight is a segment of a
plane embedded in any given neighbourhood of the arc; near the ends of the segment the plane is
given by the caps. -/
theorem Cut.Dual.exists_tube {e : K.Dual} (he : e.IsStraight) {O : Set K.base} (hO : IsOpen O)
    (heO : e.arc ⊆ O) :
    ∃ T : EuclideanSpace ℝ (Fin 2) → K.base, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T ∧ Injective T ∧
      range T ⊆ O ∧ T '' {v | v 0 ∈ Icc (-1) 1 ∧ v 1 = 0} = e.arc ∧
      (∀ᶠ v in 𝓝 0, T !₂[v 0 - 1, v 1] = K.cap.disc₁ v) ∧
      ∀ᶠ v in 𝓝 0, T !₂[1 - v 0, v 1] = K.cap.disc₂ v := by
  obtain ⟨T, hT, hinj, harc, h1, h2⟩ := he.exists_axis
  obtain ⟨T', hT', hinj', hO', δ, hδ, hTT⟩ := exists_embedded_plane hT hinj hO fun x hx =>
    heO (harc ▸ ⟨x, hx, rfl⟩)
  have haxis : ∀ x ∈ Icc (-1 : ℝ) 1, T' (x, 0) = T (x, 0) := fun x hx =>
    hTT (x, 0) ((abs_le.2 hx).trans (le_add_of_nonneg_right hδ.le)) (by simpa using hδ.le)
  have hsmall : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), |v 0| ≤ δ ∧ |v 1| ≤ δ := by
    filter_upwards [Metric.closedBall_mem_nhds _ hδ] with v hv
    have hv' := mem_closedBall_zero_iff.1 hv
    exact ⟨(PiLp.norm_apply_le v 0).trans hv', (PiLp.norm_apply_le v 1).trans hv'⟩
  refine ⟨T' ∘ planeEquiv, fun v =>
    (planeEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (hT' _),
    hinj'.comp planeEquiv.injective, (range_comp_subset_range _ _).trans hO', ?_, ?_, ?_⟩
  · rw [← harc]
    refine Subset.antisymm ?_ ?_
    · rintro - ⟨v, ⟨h, h0⟩, rfl⟩
      refine ⟨v 0, h, (haxis _ h).symm.trans (congrArg T' (Prod.ext rfl h0.symm))⟩
    · rintro - ⟨x, hx, rfl⟩
      exact ⟨!₂[x, 0], by simpa using hx, haxis x hx⟩
  · filter_upwards [h1, hsmall] with v hv hs
    rw [← hv]
    obtain ⟨h3, h4⟩ := abs_le.1 hs.1
    exact hTT (v 0 - 1, v 1) (abs_le.2 ⟨by linarith, by linarith⟩) hs.2
  · filter_upwards [h2, hsmall] with v hv hs
    rw [← hv]
    obtain ⟨h3, h4⟩ := abs_le.1 hs.1
    exact hTT (1 - v 0, v 1) (abs_le.2 ⟨by linarith, by linarith⟩) hs.2

end FurtherProofs.FloerNaturality

end
