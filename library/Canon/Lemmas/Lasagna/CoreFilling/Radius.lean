/-
Changing the radius of the ball of a filling by parallel cores.
-/
import Canon.Lemmas.Lasagna.CoreFilling.Position
import Canon.Lemmas.Lasagna.UnitBall.Radial
import Canon.Lemmas.PlaneIsotopy.Bijective

/-!
# The radius of a core filling

A radial isotopy of the 0-handle shrinks the ball of a filling by parallel cores and carries its
cylinders to themselves, so any two such fillings may be assumed to have the same ball.

## Main results

* `Lasagna.exists_supportedFamily_shrink`: radial shrinkings.
* `Lasagna.IsHandleMaps.exists_isIsotopyTo_radius`: the smaller ball.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- **Radial shrinkings.**  For `0 < r' ≤ r < 1` a supported family of the open unit ball ends
with a radial map that multiplies the vectors of length at most `r` by `r' / r` and has the
factor `1` beyond the ball. -/
theorem exists_supportedFamily_shrink {r r' : ℝ} (hr' : 0 < r') (hle : r' ≤ r) (hr1 : r < 1) :
    ∃ (Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (k : ℝ → ℝ),
      Manifold.IsSupportedFamily (ball 0 1) Θ ∧ RadialProfile k r ∧ k r * r = r' ∧
        (∀ x, Θ 1 x = radialMap k x) ∧ ∀ t, 1 ≤ t → k t = 1 := by
  have hr : 0 < r := hr'.trans_le hle
  set e := (1 + r) / 2 with he
  have hre : r < e := by linarith
  set c := r' / r with hc
  have hc0 : 0 < c := div_pos hr' hr
  have hc1 : c ≤ 1 := (div_le_one hr).2 hle
  set k : ℝ → ℝ := fun t => 1 + (c - 1) * (1 - Real.smoothTransition ((t - r) / (e - r))) with hk
  have hst : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hksm : ContDiff ℝ ∞ k := contDiff_const.add (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))
  have hk0 : ∀ t ≤ r, k t = c := fun t ht => by
    have h0 : (t - r) / (e - r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hre).le
    simp only [hk]
    rw [Real.smoothTransition.zero_of_nonpos h0]
    ring
  have hk1 : ∀ t, e ≤ t → k t = 1 := fun t ht => by
    simp [hk, Real.smoothTransition.one_of_one_le (show 1 ≤ (t - r) / (e - r) by
      rw [le_div_iff₀ (by linarith)]; linarith)]
  have hkmono : Monotone k := fun s t hst' => by
    have h1 : Real.smoothTransition ((s - r) / (e - r)) ≤
        Real.smoothTransition ((t - r) / (e - r)) :=
      Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right hst' r) (by linarith))
    simp only [hk]
    nlinarith
  have hkpos : ∀ t, 0 < k t := fun t => by
    have := (hst ((t - r) / (e - r))).1
    simp only [hk]
    nlinarith
  have hprof : RadialProfile k r := by
    refine ⟨hksm, hr, hr1.le, fun t ht => by rw [hk0 t ht, hk0 0 hr.le], hk1 1 (by linarith),
      fun t _ => hkpos t, fun t ht => ?_⟩
    have := mul_nonneg hkmono.deriv_nonneg ht.1 (a := deriv k t)
    linarith [hkpos t]
  -- the family
  let a : ℝ → ℝ := Real.smoothTransition
  let F : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun s x => x + a s • (radialMap k x - x)
  have hF : ∀ s, F s = radialMap fun t => 1 + a s * (k t - 1) := fun s => funext fun y => by
    show y + a s • (k ‖y‖ • y - y) = _
    simp only [radialMap]
    module
  have hout : ∀ s x, e ≤ ‖x‖ → F s x = x := fun s x hx => by
    simp [F, radialMap, hk1 _ hx]
  have hFs : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => F q.1 q.2) :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((hprof.contDiff_radialMap.comp contDiff_snd).sub contDiff_snd))
  have hbij : ∀ s, Bijective (F s) := fun s => by
    have hb := (hprof.mix (hst s)).bijOn_radialMap
    rw [← hF] at hb
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 <;>
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
      · exact hb.injOn hx hy hxy
      · rw [hout s y (by linarith [not_le.1 (mt mem_closedBall_zero_iff.2 hy)])] at hxy
        exact absurd (hxy ▸ hb.mapsTo hx) hy
      · rw [hout s x (by linarith [not_le.1 (mt mem_closedBall_zero_iff.2 hx)])] at hxy
        exact absurd (hxy.symm ▸ hb.mapsTo hy) hx
      · rwa [hout s x (by linarith [not_le.1 (mt mem_closedBall_zero_iff.2 hx)]),
          hout s y (by linarith [not_le.1 (mt mem_closedBall_zero_iff.2 hy)])] at hxy
    · by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
      · obtain ⟨x, -, hx⟩ := hb.surjOn hy
        exact ⟨x, hx⟩
      · exact ⟨y, hout s y (by linarith [not_le.1 (mt mem_closedBall_zero_iff.2 hy)])⟩
  have hder : ∀ s x, ∃ f' : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      HasFDerivAt (F s) (f' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x := by
    intro s x
    have hd : DifferentiableAt ℝ (F s) x :=
      ((hFs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x
    have hb : Bijective (fderiv ℝ (F s) x) := by
      by_cases hx : ‖x‖ ≤ 1
      · rw [hF]
        exact (hprof.mix (hst s)).bijective_fderiv_radialMap (mem_closedBall_zero_iff.2 hx)
      · have : F s =ᶠ[𝓝 x] id := by
          filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
            (Ioi_mem_nhds (not_le.1 hx))] with y hy
          exact hout s y (by linarith [show 1 < ‖y‖ from hy])
        rw [this.fderiv_eq, fderiv_id]
        exact bijective_id
    exact ⟨(LinearEquiv.ofBijective (fderiv ℝ (F s) x).toLinearMap hb).toContinuousLinearEquiv,
      hd.hasFDerivAt⟩
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hFs hbij hder
  refine ⟨F, k, ⟨hFs, fun x => by simp [F, a], ⟨fun s x => (G.symm (s, x)).2, ?_, fun s x => ?_⟩,
    closedBall 0 e, isCompact_closedBall _ _, closedBall_subset_ball (by linarith),
    fun s x hx => hout s x (not_le.1 (mt mem_closedBall_zero_iff.2 hx)).le⟩, hprof,
    by rw [hk0 r le_rfl, div_mul_cancel₀ _ hr.ne'], fun x => by simp [F, a],
    fun t ht => hk1 t (by linarith)⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun q => (G.symm q).2 :=
      contMDiff_snd.comp G.symm.contMDiff
    have key : ∀ f : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ f → ContDiff ℝ ∞ f := fun f hf => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf
      exact hf.contDiff
    exact key _ h1
  · have hl : (G.symm (s, F s x)).2 = x := by rw [← hG, Diffeomorph.symm_apply_apply]
    obtain ⟨y, rfl⟩ := (hbij s).2 x
    refine ⟨hl, ?_⟩
    show F s (G.symm (s, F s y)).2 = F s y
    rw [← hG s y, Diffeomorph.symm_apply_apply]

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **The smaller ball.**  A filling by parallel cores is isotopic to one with any smaller ball
and the same profile. -/
theorem IsHandleMaps.exists_isIsotopyTo_radius (h : IsHandleMaps o T g η) {r r' : ℝ}
    (hr' : 0 < r') (hle : r' ≤ r) (hr1 : r < 1)
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hF : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    {z : Strand k → ℂ → ℂ} (hz : IsCoreProfile k z)
    (hS : F.surface.carrier = profileCarrier g η T r z) :
    ∃ (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
      (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      F.IsIsotopyTo ψ G ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball 0).toFun p = g (r' • p)) ∧
      G.surface.carrier = profileCarrier g η T r' z := by
  have hr : 0 < r := hr'.trans_le hle
  obtain ⟨Θ, κ, hΘ, hκ, hκr, hΘ1, -⟩ := exists_supportedFamily_shrink hr' hle hr1
  obtain ⟨ψ, hψ, hψ0, hψb, ⟨C, -, hCO, -, hfix⟩, hψq, -⟩ := exists_isotopy_implant isOpen_ball
    (q := g) (fun p hp => h.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp))
    (h.injOn_ball.mono ball_subset_closedBall) Subset.rfl hΘ
  -- the images of the points of the ball
  have hg : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ = 1 →
      ψ 1 (g (ρ • p)) = g ((κ ρ * ρ) • p) := by
    intro ρ hρ p hp
    have hn : ‖ρ • p‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ.1, hp, mul_one]
    rcases hρ.2.lt_or_eq with hlt | rfl
    · rw [hψq 1 _ (mem_ball_zero_iff.2 (by rwa [hn])), hΘ1,
        RadialProfile.radialMap_smul hρ.1 hp]
    · rw [hκ.map_one, mul_one]
      refine hfix 1 _ ?_
      rintro ⟨y, hy, e⟩
      have hy' : ‖y‖ < 1 := mem_ball_zero_iff.1 (hCO hy)
      have := h.injOn_ball (mem_closedBall_zero_iff.2 hy'.le)
        (mem_closedBall_zero_iff.2 hn.le) e
      rw [this, hn] at hy'
      exact lt_irrefl _ hy'
  have hη : ∀ (a : Strand k), ∀ w ∈ closedBall (0 : ℂ) 1,
      ψ 1 (η a.1 (w, z a w)) = η a.1 (w, z a w) := by
    intro a w hw
    refine hfix 1 _ ?_
    rintro ⟨y, hy, e⟩
    obtain ⟨δ, hδ, -, -, hzd⟩ := hz
    have hy' : ‖y‖ < 1 := mem_ball_zero_iff.1 (hCO hy)
    have hD : (w, z a w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
      refine ⟨hw, mem_closedBall_zero_iff.2 ?_⟩
      have := norm_le_norm_add_norm_sub' (z a w) a.point
      linarith [hzd a w hw, hδ.2.1 a]
    obtain ⟨-, hp⟩ := (h.ball_eq_handle_iff hy'.le hD).1 e
    rw [hp, mem_sphere_zero_iff_norm.1 (T a.1 _).2] at hy'
    exact lt_irrefl _ hy'
  obtain ⟨G, hG, hGb, -⟩ := F.exists_isIsotopyTo hψ hψ0 hψb
  refine ⟨ψ, G, hG, fun p hp => ?_, ?_⟩
  · have hp' : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.1 hp
    rw [← hG.2.2.2.1 0 p hp, hF p hp, hψq 1 _ (mem_ball_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith [norm_nonneg p])), hΘ1,
      hκ.radialMap_of_le (by rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith),
      ← hκ.eq_zero r le_rfl, smul_smul, hκr]
  · rw [← hG.2.2.2.2.1, hS]
    have hmono := hκ.strictMonoOn_profile.monotoneOn
    ext x
    constructor
    · rintro ⟨_, ⟨b, t, ρ, hρ, rfl⟩ | ⟨b, w, hw, rfl⟩, rfl⟩
      · refine Or.inl ⟨b, t, κ ρ * ρ, ⟨?_, ?_⟩, hg ρ ⟨hr.le.trans hρ.1, hρ.2⟩ _
          (mem_sphere_zero_iff_norm.1 (T b.1 (t, b.point)).2)⟩
        · rw [← hκr]
          exact hmono ⟨hr.le, hr1.le⟩ ⟨hr.le.trans hρ.1, hρ.2⟩ hρ.1
        · simpa [hκ.map_one] using
            hmono ⟨hr.le.trans hρ.1, hρ.2⟩ ⟨zero_le_one, le_rfl⟩ hρ.2
      · exact Or.inr ⟨b, w, hw, hη b w hw⟩
    · rintro (⟨b, t, s, hs, rfl⟩ | ⟨b, w, hw, rfl⟩)
      · obtain ⟨ρ, hρ, e⟩ := hκ.exists_profile_eq ⟨hr.le, hr1.le⟩ (s := s) (by rwa [hκr])
        refine ⟨_, Or.inl ⟨b, t, ρ, hρ, rfl⟩, ?_⟩
        rw [hg ρ ⟨hr.le.trans hρ.1, hρ.2⟩ _
          (mem_sphere_zero_iff_norm.1 (T b.1 (t, b.point)).2), e]
      · exact ⟨_, Or.inr ⟨b, w, hw, rfl⟩, hη b w hw⟩

end Lasagna

end
