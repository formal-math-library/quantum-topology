/-
Flat pieces of surfaces become planar near a point.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatStrip
import Canon.Lemmas.FurtherNotions.KirbySlide.StandardGerm

/-!
# Flat pieces of surfaces near a point

A piece of a surface to which the blackboard framing is normal may be changed near a point, such
that it lies in a plane parallel to the plane of the diagram there.

## Main results

* `Kirby.CubeTangle.IsFlatPiece.exists_planar`: the new piece.
-/

open Set Function Filter Manifold TangleB Metric
open scoped ContDiff Topology

noncomputable section

namespace Kirby.CubeTangle

variable {b : ℝ × ℝ → ℝ × ℝ × ℝ} {R V : Set (ℝ × ℝ)} {N : Set (ℝ × ℝ × ℝ)}

/-- A flat piece has other parameters near a point, in which its picture is a translation. -/
theorem IsFlatPiece.exists_reparametrization (hb : IsFlatPiece b R) (hV : IsOpen V) (hVR : V ⊆ R)
    (h0 : (0 : ℝ × ℝ) ∈ V) (hdet : 0 < (fderiv ℝ (proj ∘ b) 0).det) :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, IsFlatPiece (b ∘ θ) R ∧ θ 0 = 0 ∧ (∀ q ∉ V, θ q = q) ∧ MapsTo θ V V ∧
      ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), proj (b (θ q)) = proj (b 0) + q := by
  obtain ⟨hbs, hbi, hbm, hbd⟩ := hb
  have hφ : ContDiff ℝ ∞ (proj ∘ b) := (contDiff_fst.prodMk contDiff_snd.snd).comp hbs
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (fderiv ℝ (proj ∘ b) 0).toContinuousLinearEquivOfDetNeZero hdet.ne'
  have hD : HasFDerivAt (proj ∘ b) (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 :=
    (hφ.differentiable hn 0).hasFDerivAt
  -- the picture is invertible near the point
  let P := (hφ.contDiffAt.hasStrictFDerivAt' hD hn).toOpenPartialHomeomorph (proj ∘ b)
  let W := P.source ∩ {q | (fderiv ℝ (proj ∘ b) q).det ≠ 0}
  have hW : IsOpen W := P.open_source.inter (isOpen_ne.preimage
    (ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv hn)))
  have h0W : (0 : ℝ × ℝ) ∈ W :=
    ⟨(hφ.contDiffAt.hasStrictFDerivAt' hD hn).mem_toOpenPartialHomeomorph_source, hdet.ne'⟩
  have hWi : InjOn (proj ∘ b) W := P.injOn.mono inter_subset_left
  obtain ⟨hWo, hψ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hW hφ.contDiffOn hWi fun q hq =>
    ((fderiv ℝ (proj ∘ b) q).toContinuousLinearEquivOfDetNeZero hq.2).bijective
  set ψ := invFunOn (proj ∘ b) W
  let B : ℝ × ℝ → ℝ × ℝ := fun q => ψ (proj (b 0) + q)
  have hc : Tendsto (fun q : ℝ × ℝ => proj (b 0) + q) (𝓝 0) (𝓝 (proj (b 0))) :=
    (continuous_const.add continuous_id).tendsto' _ _ (by simp)
  have hWe : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), proj (b 0) + q ∈ (proj ∘ b) '' W :=
    hc.eventually (hWo.mem_nhds (mem_image_of_mem _ h0W))
  have hB0 : B 0 = 0 := by
    have h := hWi.leftInvOn_invFunOn h0W
    simpa [B] using h
  have hBe : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), (proj ∘ b) (B q) = proj (b 0) + q := by
    filter_upwards [hWe] with q hq using invFunOn_eq hq
  have hBs : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ B q := by
    filter_upwards [hWe] with q hq
    exact (hψ.contDiffAt (hWo.mem_nhds hq)).comp q (contDiff_const.add contDiff_id).contDiffAt
  have hBd : HasFDerivAt B (fderiv ℝ B 0) 0 :=
    (hBs.self_of_nhds.differentiableAt hn).hasFDerivAt
  have hdet' : 0 < (fderiv ℝ B 0).det := by
    have h1 : HasFDerivAt ((proj ∘ b) ∘ B) ((fderiv ℝ (proj ∘ b) 0).comp (fderiv ℝ B 0)) 0 := by
      refine HasFDerivAt.comp 0 ?_ hBd
      rw [hB0]
      exact (hφ.differentiable hn 0).hasFDerivAt
    have h2 : HasFDerivAt ((proj ∘ b) ∘ B) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 :=
      ((hasFDerivAt_id (0 : ℝ × ℝ)).const_add (proj (b 0))).congr_of_eventuallyEq hBe
    have h3 : (fderiv ℝ (proj ∘ b) 0).det * (fderiv ℝ B 0).det = 1 := by
      have h4 := congrArg ContinuousLinearMap.det (h1.unique h2)
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
      exact h4.trans LinearMap.det_id
    exact (pos_iff_pos_of_mul_pos (by rw [h3]; exact one_pos)).1 hdet
  obtain ⟨Θ, hΘ, hΘB⟩ := FurtherNotions.KirbySlide.exists_isSupportedFamily_germ hB0 hBs hdet' hV h0
  have hΘs := hΘ.contDiff 1
  have hΘV : ∀ q ∉ V, Θ 1 q = q := fun q hq => hΘ.eq_of_notMem 1 hq
  have hΘR : MapsTo (Θ 1) R R := fun q hq => by
    by_cases h : q ∈ V
    · exact hVR (hΘ.mapsTo 1 h)
    · rwa [hΘV q h]
  refine ⟨Θ 1, ⟨hbs.comp hΘs, hbi.comp (hΘ.bijective 1).1.injOn hΘR, hbm.comp hΘR, fun q hq => ?_⟩,
    hΘB.self_of_nhds.trans hB0, hΘV, hΘ.mapsTo 1, ?_⟩
  · rw [← comp_assoc, fderiv_comp _ (hφ.differentiable hn _) (hΘs.differentiable hn _)]
    exact (hbd _ (hΘR hq)).comp (hΘ.bijective_fderiv 1 q).1
  · filter_upwards [hΘB, hBe] with q h1 h2
    rw [h1]
    exact h2

/-- **A flat piece becomes planar near a point.**  It is not changed outside a given neighbourhood
`V` of the point, and the images of this neighbourhood lie in a given open set `N`. -/
theorem IsFlatPiece.exists_planar (hb : IsFlatPiece b R) (hR : IsCompact R) (hV : IsOpen V)
    (hVR : V ⊆ R) (h0 : (0 : ℝ × ℝ) ∈ V) (hN : IsOpen N) (hVN : MapsTo b V N)
    (hdet : 0 < (fderiv ℝ (proj ∘ b) 0).det) :
    ∃ b₁, IsFlatPiece b₁ R ∧ (∀ q ∉ V, b₁ q = b q) ∧ MapsTo b₁ V N ∧
      ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), b₁ q = b 0 + (q.1, 0, q.2) := by
  obtain ⟨θ, ⟨hs, hi, hm, hd⟩, hθ0, hθV, hθV', hθ⟩ :=
    hb.exists_reparametrization hV hVR h0 hdet
  -- the other points of the piece have a positive distance
  obtain ⟨ρ, hρ, hρθ⟩ := Metric.eventually_nhds_iff_ball.1 (hθ.and (hV.mem_nhds h0))
  have hRc : IsClosed ((b ∘ θ) '' (R \ ball 0 ρ)) :=
    ((hR.diff isOpen_ball).image hs.continuous).isClosed
  have hbN : b 0 ∈ N \ (b ∘ θ) '' (R \ ball 0 ρ) := by
    refine ⟨hVN h0, ?_⟩
    rintro ⟨q, hq, e⟩
    have h1 : q = 0 := hi hq.1 (hVR h0) (by rw [e, comp_apply, hθ0])
    exact hq.2 (h1 ▸ mem_ball_self hρ)
  obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.1 (hN.sdiff hRc) _ hbN
  let U : Set (ℝ × ℝ) := ball 0 ρ ∩ {q | ‖q‖ < δ ∧ |(b (θ q)).2.1 - (b 0).2.1| < δ}
  have hg : Continuous fun q => (b (θ q)).2.1 - (b 0).2.1 :=
    hs.continuous.snd.fst.sub continuous_const
  have hU : IsOpen U := isOpen_ball.inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hg.abs continuous_const))
  have h0U : (0 : ℝ × ℝ) ∈ U := ⟨mem_ball_self hρ, by simpa using hδ, by simpa [hθ0] using hδ⟩
  have hUV : U ⊆ V := fun q hq => (hρθ q hq.1).2
  obtain ⟨χ, hχ, hχI, hχ1, C, -, hCU, hχ0⟩ :=
    exists_contDiff_eq_one_near isCompact_singleton hU (singleton_subset_iff.2 h0U)
  let b₁ : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    b (θ q) + (0, χ q * ((b 0).2.1 - (b (θ q)).2.1), 0)
  have hs₁ : ContDiff ℝ ∞ b₁ := hs.add
    (contDiff_const.prodMk ((hχ.mul (contDiff_const.sub hs.snd.fst)).prodMk contDiff_const))
  have hp₁ : ∀ q, proj (b₁ q) = proj (b (θ q)) := fun q => by simp [b₁, proj]
  have hout : ∀ q ∉ U, b₁ q = b (θ q) := fun q hq => by
    simp [b₁, hχ0 q fun h => hq (hCU h)]
  have hin : ∀ q ∈ U, b₁ q ∈ ball (b 0) δ := fun q hq => by
    have h1 : b₁ q - b 0 = (q.1, (1 - χ q) * ((b (θ q)).2.1 - (b 0).2.1), q.2) := by
      obtain ⟨h1, h2⟩ : (b (θ q)).1 = (b 0).1 + q.1 ∧ (b (θ q)).2.2 = (b 0).2.2 + q.2 :=
        Prod.mk.inj (hρθ q hq.1).1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [b₁, Prod.fst_sub, Prod.fst_add, add_zero]
        linear_combination h1
      · simp only [b₁, Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
        ring
      · simp only [b₁, Prod.snd_sub, Prod.snd_add, add_zero]
        linear_combination h2
    rw [mem_ball_iff_norm, h1]
    refine max_lt ((norm_fst_le q).trans_lt hq.2.1) (max_lt ?_ ((norm_snd_le q).trans_lt hq.2.1))
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (hχI q).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχI q).1])).trans_lt hq.2.2
  have key : ∀ q ∈ U, ∀ q' ∈ R, b₁ q = b₁ q' → q = q' := fun q hq q' hq' e => by
    by_cases h : q' ∈ ball 0 ρ
    · have h1 := congrArg proj e
      rw [hp₁, hp₁, (hρθ q hq.1).1, (hρθ q' h).1] at h1
      exact add_left_cancel h1
    · refine absurd ⟨q', ⟨hq', h⟩, ?_⟩ (hδN (hin q hq)).2
      rw [e, hout q' fun h' => h h'.1, comp_apply]
  refine ⟨b₁, ⟨hs₁, fun q hq q' hq' e => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun q hq => ?_,
    fun q hq => ?_, ?_⟩
  · by_cases h : q ∈ U
    · exact key q h q' hq' e
    by_cases h' : q' ∈ U
    · exact (key q' h' q hq e.symm).symm
    · exact hi hq hq' (by rwa [hout q h, hout q' h'] at e)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hm hq
    obtain ⟨-, -, h6, h7, -⟩ := hm (hVR h0)
    rw [comp_apply, hθ0] at h6 h7
    have e : (b₁ q).2.1 = (1 - χ q) * (b (θ q)).2.1 + χ q * (b 0).2.1 := by
      simp only [b₁, Prod.snd_add, Prod.fst_add]
      ring
    have h := convex_Ioo (-1 : ℝ) 1 ⟨h3, h4⟩ ⟨h6, h7⟩ (sub_nonneg.2 (hχI q).2) (hχI q).1
      (sub_add_cancel 1 (χ q))
    rw [smul_eq_mul, smul_eq_mul, comp_apply, ← e] at h
    exact ⟨by simpa [b₁] using h1, by simpa [b₁] using h2, h.1, h.2, by simpa [b₁] using h5⟩
  · rw [show proj ∘ b₁ = proj ∘ b ∘ θ from funext hp₁]
    exact hd q hq
  · rw [hout q fun h => hq (hUV h), hθV q hq]
  · by_cases h : q ∈ U
    · exact (hδN (hin q h)).1
    · rw [hout q h]
      exact hVN (hθV' hq)
  · rw [nhdsSet_singleton] at hχ1
    filter_upwards [hχ1, hθ] with q h1 h2
    obtain ⟨h3, h4⟩ : (b (θ q)).1 = (b 0).1 + q.1 ∧ (b (θ q)).2.2 = (b 0).2.2 + q.2 :=
      Prod.mk.inj h2
    simp only [b₁, h1, one_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa using h3
    · simp
    · simpa using h4

end Kirby.CubeTangle

end
