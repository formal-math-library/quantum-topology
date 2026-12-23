/-
A suture function of a filling that is a multiple of that of the piece.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CoreSutures

/-!
# Matched suture functions

The suture function of a filling of one suture can be chosen such that near the sutures it is a
multiple of that of the piece, and large on the two discs.

## Main results

* `FurtherTheorems.ZeroSurgery.isFilling_of_hasSameSets`
* `FurtherTheorems.ZeroSurgery.exists_matched`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q Q' : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}

/-- A piece with the same sets as a filling is one. -/
theorem isFilling_of_hasSameSets (hQ : IsFilling ι γ P Q) (h : Q.HasSameSets Q') :
    IsFilling ι γ P Q' := by
  obtain ⟨e, τ, he, hrest⟩ := hQ.exists_charts
  refine ⟨h.filled_eq.trans hQ.filled, hQ.continuous_core, hQ.periodic_core, hQ.core_notMem,
    hQ.exists_nhds, h.side_eq ▸ hQ.subset, ⟨e, τ, fun x hx => ?_, h.side_eq ▸ hrest⟩,
    fun x hx hxQ => ?_⟩
  · have H := he x hx
    refine ⟨H.contMDiffOn, H.isOpenEmbedding, H.bijective, H.circle, H.mem_side, H.sign_edge,
      H.axis, H.core, H.isHandleProfile, h.side_eq ▸ H.mem_filling, fun p hp hp1 hp0 => ?_⟩
    have h1 := (H.mem_edge_iff hp).2 hp0
    rw [h.sign_pos_iff h1, ne_eq, h.sign_eq_zero_iff h1]
    exact H.sign_cap p hp hp1 hp0
  · rw [h.edge_eq] at hxQ
    rw [h.sign_pos_iff hxQ, h.sign_eq_zero_iff hxQ]
    exact hQ.sign x hx hxQ

/-- A mean of two numbers with one sign has this sign. -/
private theorem mean_sign {k a b : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (h1 : 0 < a ↔ 0 < b)
    (h2 : a = 0 ↔ b = 0) :
    (0 < k * a + (1 - k) * b ↔ 0 < b) ∧ (k * a + (1 - k) * b = 0 ↔ b = 0) := by
  have hk' := sub_nonneg.2 hk.2
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have ha : a < 0 := lt_of_le_of_ne (not_lt.1 fun h => hb.not_gt (h1.1 h)) fun h => hb.ne (h2.1 h)
    have h3 : k * a + (1 - k) * b < 0 := by
      rcases hk.1.eq_or_lt with h | h
      · simpa [← h] using hb
      · nlinarith
    exact ⟨iff_of_false h3.not_gt hb.not_gt, iff_of_false h3.ne hb.ne⟩
  · simp [h2.2 rfl]
  · have ha := h1.2 hb
    have h3 : 0 < k * a + (1 - k) * b := by
      rcases hk.1.eq_or_lt with h | h
      · simpa [← h] using hb
      · nlinarith
    exact ⟨iff_of_true h3 hb, iff_of_false h3.ne' hb.ne'⟩

/-- Multiples of one of two functions keep that their differentials are independent. -/
private theorem surjective_mfderiv_mul {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {p q : X → ℝ} {x : X}
    (hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) p x) (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q x) {C : ℝ}
    (hC : C ≠ 0) (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (p y, q y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (p y, C * q y)) x) := by
  rintro ⟨a, b⟩
  obtain ⟨u, hu⟩ := h (a, C⁻¹ * b)
  have hu' := (mfderiv_pair_apply hp hq u).symm.trans hu
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => C * q y) x (C • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x) :=
    hq.hasMFDerivAt.const_smul C
  refine ⟨u, (mfderiv_pair_apply hp h1.mdifferentiableAt u).trans (Prod.ext ?_ ?_)⟩
  · have h2 : mvfderiv (𝓡 3) p x u = a := congrArg Prod.fst hu'
    exact h2
  · have h2 : mvfderiv (𝓡 3) q x u = C⁻¹ * b := congrArg Prod.snd hu'
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => C * q y) x u = b
    rw [h1.mfderiv]
    show C * mvfderiv (𝓡 3) q x u = b
    rw [h2, mul_inv_cancel_left₀ hC]

/-- **Matched suture functions.**  A filling of one suture has the sets of one whose suture function
is a multiple of that of the piece near the sutures, and above one on the two discs. -/
theorem exists_matched [T2Space N] [IsManifold (𝓡 3) ∞ N] [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f) :
    ∃ (Q' : Piece M) (C : ℝ), Q.HasSameSets Q' ∧ Q'.height = Q.height ∧ IsFilling ι γ P Q' ∧
      1 ≤ C ∧ (∀ y ∈ coreEdge P c, |Q'.sign (ι y)| ≤ 1 ∨ C * |P.sign y| ≤ 1 →
        ∀ᶠ z in 𝓝 y, Q'.sign (ι z) = C * P.sign z) ∧
      ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, 1 < |Q'.sign (f b w)| := by
  obtain ⟨U, hU, hPU, hιo, hιs, hιd⟩ := hQ.exists_nhds
  have hιi : InjOn ι U := injOn_iff_injective.2 hιo.injective
  have : Nonempty N := ⟨c (1, 0)⟩
  obtain ⟨g, hg, hgo, hgs, -⟩ := exists_leftInverse_mvfderiv hU hιs hιi hιd
  have hCP : coreEdge P c ⊆ P.side := fun y hy => Piece.edge_subset_side hy.1
  have hιC : ContinuousOn ι (coreEdge P c) := hιs.continuousOn.mono (hCP.trans hPU)
  -- off the two discs the sutures are those of the piece
  set D := ⋃ b, f b '' closedBall 0 1
  have hD : IsClosed D := isClosed_iUnion_of_finite fun b =>
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hc.continuousOn_cap b)).isClosed
  have hcov {x} (hx : x ∈ Q.edge) (hxD : x ∉ D) : ∃ y ∈ coreEdge P c, ι y = x :=
    (hc.cover x hx).resolve_right fun ⟨b, w, hw, hwx⟩ =>
      hxD (mem_iUnion.2 ⟨b, w, ball_subset_closedBall hw, hwx⟩)
  have hSD : Q.sutures ⊆ ι '' U \ D := fun x hx => by
    have hxD : x ∉ D := fun h => by
      obtain ⟨b, w, hw, rfl⟩ := mem_iUnion.1 h
      exact (hc.sign_cap_ne_zero hQ b hw).2 hx.2
    obtain ⟨y, hy, rfl⟩ := hcov hx.1 hxD
    exact ⟨mem_image_of_mem ι (hPU (hCP hy)), hxD⟩
  have hS : IsCompact Q.sutures :=
    Q.isCompact_edge.inter_right (isClosed_eq Q.continuous_sign continuous_const)
  obtain ⟨κ, W, hκ, hW, hSW, hκ1, hκU, hκI⟩ :=
    exists_cutoff_of_isCompact (E := EuclideanSpace ℝ (Fin 3)) hS (hgo.sdiff hD) hSD
  have hWU : W ⊆ ι '' U \ D := fun x hx =>
    hκU (subset_tsupport _ (by rw [mem_support, hκ1 x hx]; exact one_ne_zero))
  set s : M → ℝ := fun x => κ x • P.sign (g x) + (1 - κ x) * Q.sign x
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s :=
    (contMDiff_of_tsupport fun x hx => hκ.contMDiffAt.smul
      ((P.contMDiff_sign.comp_contMDiffOn hgs).contMDiffAt
        (hgo.mem_nhds (hκU (tsupport_smul_subset_left _ _ hx)).1))).add
      ((contMDiff_const.sub hκ).mul Q.contMDiff_sign)
  have hsW {z} (hz : z ∈ U) (hzW : ι z ∈ W) : s (ι z) = P.sign z := by
    simp [s, hκ1 _ hzW, hg z hz]
  have hsgn (x) (hx : x ∈ Q.edge) : (0 < s x ↔ 0 < Q.sign x) ∧ (s x = 0 ↔ Q.sign x = 0) := by
    by_cases hxD : x ∈ D
    · have h0 : κ x = 0 := image_eq_zero_of_notMem_tsupport fun h => (hκU h).2 hxD
      simp [s, h0]
    · obtain ⟨y, hy, rfl⟩ := hcov hx hxD
      obtain ⟨h1, h2⟩ := hQ.sign y hy.1 hx
      simpa only [s, smul_eq_mul, hg y (hPU (hCP hy))] using mean_sign (hκI (ι y)) h1 h2
  -- the two suture functions are not small off `W`
  obtain ⟨m₁, hm₁, hmK₁⟩ := (Q.isCompact_edge.diff hW).exists_forall_le' (a := 0)
    hs.continuous.abs.continuousOn fun x hx => abs_pos.2 fun h =>
      hx.2 (hSW ⟨hx.1, (hsgn x hx.1).2.1 h⟩)
  obtain ⟨m₂, hm₂, hmK₂⟩ := (hc.isCompact_coreEdge.of_isClosed_subset
    (hιC.preimage_isClosed_of_isClosed hc.isCompact_coreEdge.isClosed hW.isClosed_compl)
    inter_subset_left).exists_forall_le' (a := 0) P.continuous_sign.abs.continuousOn fun y hy =>
      abs_pos.2 fun h => hy.2 (hSW ⟨(hc.core y hy.1).1,
        (hQ.sign y hy.1.1 (hc.core y hy.1).1).2.1 h⟩)
  obtain ⟨C, hC, hC₁, hC₂⟩ : ∃ C : ℝ, 1 ≤ C ∧ 1 < C * m₁ ∧ 1 < C * m₂ := by
    refine ⟨1 + 1 / m₁ + 1 / m₂, ?_, ?_, ?_⟩
    · have := one_div_pos.2 hm₁
      have := one_div_pos.2 hm₂
      linarith
    · have : 0 < 1 / m₂ * m₁ := by positivity
      have h : 1 / m₁ * m₁ = 1 := one_div_mul_cancel hm₁.ne'
      nlinarith
    · have : 0 < 1 / m₁ * m₂ := by positivity
      have h : 1 / m₂ * m₂ = 1 := one_div_mul_cancel hm₂.ne'
      nlinarith
  have hC0 : 0 < C := one_pos.trans_le hC
  have hxW (x) (hx : x ∈ Q.edge) (hx1 : |C * s x| ≤ 1) : x ∈ W := by
    by_contra h
    have h1 := hmK₁ x ⟨hx, h⟩
    rw [abs_mul, abs_of_pos hC0] at hx1
    nlinarith
  have hyW (y) (hy : y ∈ coreEdge P c) (hy1 : C * |P.sign y| ≤ 1) : ι y ∈ W := by
    by_contra h
    have h1 := hmK₂ y ⟨hy, h⟩
    nlinarith
  let Q' : Piece M :=
    { height := Q.height
      sign := fun x => C * s x
      filled := ∅
      isCompactSide := Q.isCompactSide
      contMDiff_sign := contMDiff_const.mul hs
      transverse := fun x hx hx1 => by
        have hW' := hxW x hx hx1
        obtain ⟨y, hy, rfl⟩ := hcov hx (hWU hW').2
        have hyU := hPU (hCP hy)
        have hιy : MDifferentiableAt (𝓡 3) (𝓡 3) ι y :=
          (hιs.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)
        have hQd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) Q.height (ι y) :=
          Q.isCompactSide.contMDiff.mdifferentiable (by simp) _
        have hPs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.sign y :=
          P.contMDiff_sign.mdifferentiable (by simp) _
        have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (Q.height x, C * s x)) (ι y) :=
          (Q.isCompactSide.contMDiff.prodMk_space (contMDiff_const.mul hs)).mdifferentiable
            (by simp) _
        refine (mfderiv_comp_bijective_iff hιy hF (hιd y hyU)).1.1 ?_
        have he : (fun x => (Q.height x, C * s x)) ∘ ι =ᶠ[𝓝 y]
            fun z => ((Q.height ∘ ι) z, C * P.sign z) := by
          filter_upwards [hU.mem_nhds hyU, hιy.continuousAt.preimage_mem_nhds (hW.mem_nhds hW')]
            with z hz hzW
          simp only [comp_apply, hsW hz hzW]
        rw [he.mfderiv_eq]
        refine surjective_mfderiv_mul (hQd.comp y hιy) hPs hC0.ne' ?_
        refine surjective_mfderiv_prodMk_congr
          (P.isCompactSide.contMDiff.mdifferentiable (by simp) y) (hQd.comp y hιy) hPs hy.1 hx
          ((mfderiv_comp_bijective_iff hιy hQd (hιd y hyU)).2.2 (Q.isCompactSide.regular _ hx))
          (Eventually.of_forall fun z hz => hQ.subset (mem_image_of_mem ι hz.le))
          (P.transverse y hy.1 ?_)
        rw [hsW hyU hW', abs_mul, abs_of_pos hC0] at hx1
        nlinarith [abs_nonneg (P.sign y)]
      isConnected := Q.isConnected
      filled_subset := empty_subset _
      filled_components := fun _ h => absurd h (notMem_empty _) }
  have hQQ : Q.HasSameSets Q' := Piece.HasSameSets.of_side_eq rfl (fun x hx => by
    obtain ⟨h1, h2⟩ := hsgn x hx
    exact ⟨(mul_pos_iff_of_pos_left hC0).trans h1,
      (mul_eq_zero.trans (or_iff_right hC0.ne')).trans h2⟩) hQ.filled.symm
  refine ⟨Q', C, hQQ, rfl, isFilling_of_hasSameSets hQ hQQ, hC, fun y hy hy1 => ?_,
    fun b w hw => ?_⟩
  · have hyU := hPU (hCP hy)
    have h1 : ι y ∈ W := hy1.elim (fun h => hxW _ (hc.core y hy).1 h) fun h => hyW y hy h
    filter_upwards [hU.mem_nhds hyU, (hιs.continuousOn.continuousAt
      (hU.mem_nhds hyU)).preimage_mem_nhds (hW.mem_nhds h1)] with z hz hzW
    exact congrArg (C * ·) (hsW hz hzW)
  · refine not_le.1 fun h => ?_
    exact (hWU (hxW _ (hc.sign_cap_ne_zero hQ b hw).1 h)).2 (mem_iUnion.2 ⟨b, w, hw, rfl⟩)

end FurtherTheorems.ZeroSurgery
