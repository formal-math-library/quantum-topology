/-
A circle that crosses a band once, along a fibre.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.ThinBand
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.MovePoints

/-!
# A circle along a fibre of a band

Let a band lie in an open set which the core does not separate.  The fibre at the angle `π / 2`
closes up to an embedded circle in the set which meets the middle of the band in this fibre alone.
A diffeomorphism that fixes the middle of the band carries a point above it to a point below it.
The arc so moved is cut where a tilted height of it below the band is greatest: it is a graph there
and nothing of it lies above, so it turns upwards by a rounded corner and bends into the fibre
inside the part of the band that the diffeomorphism fixes.

## Main definitions

* `FloerTheory.AbsoluteGrading.cornerRamp w`: the smooth ramp of a rounded corner.

## Main results

* `FloerTheory.AbsoluteGrading.exists_circle_through_band`: the circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter FloerAnalysis
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The ramp: zero up to `0` and the identity from `2 w` on. -/
def cornerRamp (w v : ℝ) : ℝ :=
  v * Real.smoothTransition (v / (2 * w))

section Ramp

variable {w v : ℝ}

theorem contDiff_cornerRamp (w : ℝ) : ContDiff ℝ ∞ (cornerRamp w) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))

theorem cornerRamp_of_nonpos (hw : 0 < w) (hv : v ≤ 0) : cornerRamp w v = 0 := by
  rw [cornerRamp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hv (by positivity)), mul_zero]

theorem cornerRamp_of_ge (hw : 0 < w) (hv : 2 * w ≤ v) : cornerRamp w v = v := by
  rw [cornerRamp, Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 hv),
    mul_one]

theorem cornerRamp_nonneg (hw : 0 < w) : 0 ≤ cornerRamp w v := by
  rcases le_total v 0 with h | h
  · rw [cornerRamp_of_nonpos hw h]
  · exact mul_nonneg h (Real.smoothTransition.nonneg _)

theorem cornerRamp_le (hv : 0 ≤ v) : cornerRamp w v ≤ v :=
  mul_le_of_le_one_right hv (Real.smoothTransition.le_one _)

theorem cornerRamp_pos (hw : 0 < w) (hv : 0 < v) : 0 < cornerRamp w v :=
  mul_pos hv (Real.smoothTransition.pos_of_pos (div_pos hv (by positivity)))

theorem hasDerivAt_cornerRamp (w v : ℝ) : HasDerivAt (cornerRamp w) (deriv (cornerRamp w) v) v :=
  ((contDiff_cornerRamp w).differentiable (by simp) v).hasDerivAt

theorem deriv_cornerRamp_pos (hw : 0 < w) (hv : 0 < v) : 0 < deriv (cornerRamp w) v := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (v / (2 * w)))
      (v / (2 * w)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h := (hasDerivAt_id v).mul (h1.comp v ((hasDerivAt_id v).div_const (2 * w)))
  rw [show deriv (cornerRamp w) v = _ from h.deriv]
  have hp := Real.smoothTransition.pos_of_pos (div_pos hv (show (0 : ℝ) < 2 * w by positivity))
  have hd : 0 ≤ deriv Real.smoothTransition (v / (2 * w)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  simp only [id_eq, comp_apply, one_mul]
  have := mul_nonneg hv.le (mul_nonneg hd (show (0 : ℝ) ≤ 1 / (2 * w) by positivity))
  exact add_pos_of_pos_of_nonneg hp this

theorem deriv_cornerRamp_of_nonpos (hw : 0 < w) (hv : v ≤ 0) : deriv (cornerRamp w) v = 0 := by
  have h : HasDerivWithinAt (cornerRamp w) 0 (Iic 0) v :=
    (hasDerivWithinAt_const v _ (0 : ℝ)).congr (fun x hx => cornerRamp_of_nonpos hw hx)
      (cornerRamp_of_nonpos hw hv)
  exact ((uniqueDiffOn_Iic (0 : ℝ)) v hv).eq_deriv _
    (hasDerivAt_cornerRamp w v).hasDerivWithinAt h

theorem injOn_cornerRamp (hw : 0 < w) : InjOn (cornerRamp w) (Ioi 0) :=
  (strictMonoOn_of_deriv_pos (convex_Ioi 0) (contDiff_cornerRamp w).continuous.continuousOn
    fun _ hx => deriv_cornerRamp_pos hw (interior_subset (s := Ioi (0 : ℝ)) hx)).injOn

end Ramp

/-- Removing from a preconnected set an open part whose trace on the rest is preconnected and not
empty leaves it preconnected. -/
theorem isPreconnected_of_union_isOpen {X : Type*} [TopologicalSpace X] {V M Q : Set X}
    (hV : IsPreconnected V) (hM : IsOpen M) (hQ : IsOpen Q) (hVMQ : V = M ∪ Q)
    (hO : IsPreconnected (M ∩ Q)) : IsPreconnected M := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdis
  have aux : ∀ u v : Set X, IsOpen u → IsOpen v → M ⊆ u ∪ v → M ∩ (u ∩ v) = ∅ → M ∩ Q ⊆ u →
      M ⊆ u ∨ M ⊆ v := by
    intro u v hu hv hcov hdis hOu
    have hd : Disjoint (u ∩ M ∪ Q) (v ∩ M) := disjoint_left.2 fun x hx hx' =>
      (eq_empty_iff_forall_notMem.1 hdis) x
        ⟨hx'.2, hx.elim (fun h => h.1) fun h => hOu ⟨hx'.2, h⟩, hx'.1⟩
    have hc : V ⊆ (u ∩ M ∪ Q) ∪ (v ∩ M) := by
      rw [hVMQ]
      rintro x (hx | hx)
      · exact (hcov hx).elim (fun h => Or.inl (Or.inl ⟨h, hx⟩)) fun h => Or.inr ⟨h, hx⟩
      · exact Or.inl (Or.inr hx)
    by_cases he : (V ∩ (v ∩ M)).Nonempty
    · refine Or.inr fun x hx => ?_
      exact (hV.subset_right_of_subset_union ((hu.inter hM).union hQ) (hv.inter hM) hd hc he
        (hVMQ ▸ Or.inl hx)).1
    · refine Or.inl fun x hx => (hcov hx).resolve_right fun h => he ⟨x, hVMQ ▸ Or.inl hx, h, hx⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hO u v hu hv
    (inter_subset_left.trans hcov) (subset_empty_iff.1 fun x hx =>
      hdis.subset ⟨hx.1.1, hx.2⟩) with h | h
  · exact aux u v hu hv hcov hdis h
  · exact (aux v u hv hu (union_comm u v ▸ hcov) (inter_comm u v ▸ hdis) h).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {G : ℝ × ℝ → S} {W : Set S}

omit [RiemannSurface S] in
/-- A curve with velocity in a band has velocity on the surface. -/
theorem mfderiv_band_comp_ne_zero (hG : IsBand G) {q : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ}
    (hs : |(q s).2| < 1) (hq : HasDerivAt q v s) (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ q) s ≠ 0 := fun h0 => by
  rw [mfderiv_comp s (hG.contMDiff.mdifferentiable (by simp) _)
    hq.differentiableAt.mdifferentiableAt] at h0
  have h1 := DFunLike.congr_fun h0 (1 : ℝ)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q s (1 : ℝ) = v := by
    rw [mfderiv_eq_fderiv]
    exact hq.hasFDerivAt.fderiv ▸ (one_smul ℝ v)
  refine hv (hG.bandDeriv_injective hs ?_)
  rw [map_zero]
  exact (congrArg (Isotopy.bandDeriv G (q s)) h2.symm).trans h1

omit [RiemannSurface S] in
/-- Points of the strip with angles near `π / 2` and the same image are equal. -/
theorem eq_of_band_eq (hG : IsBand G) {p q : ℝ × ℝ} (hp : |p.2| < 1) (hq : |q.2| < 1)
    (hp1 : |p.1 - π / 2| ≤ 1) (hq1 : |q.1 - π / 2| ≤ 1) (h : G p = G q) : p = q := by
  obtain ⟨h2, k, hk⟩ := hG.injective p q hp hq h
  refine Prod.ext ?_ h2
  obtain ⟨a1, a2⟩ := abs_le.1 hp1
  obtain ⟨b1, b2⟩ := abs_le.1 hq1
  have hπ := Real.pi_gt_three
  have hk0 : k = 0 := by
    have e1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith
    have e2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
    have := Int.cast_lt.1 e1
    have := Int.cast_lt.1 e2
    omega
  rw [hk0] at hk
  push_cast at hk
  linarith

/-- The part of the surface off the middle of a band is connected. -/
theorem isPreconnected_diff_band (hG : IsBand G) (hW : IsOpen W)
    (hGW : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ W)
    (hWc : IsPreconnected (W \ range fun s => G (s, (0 : ℝ)))) {α β : ℝ} (hα : -1 < α)
    (hα0 : α < 0) (hβ0 : 0 < β) (hβ : β < 1) :
    IsOpen (W \ G '' {p | p.2 ∈ Icc α β}) ∧
      IsPreconnected (W \ G '' {p | p.2 ∈ Icc α β}) := by
  have hclosed : ∀ a b : ℝ, IsClosed (G '' {p | p.2 ∈ Icc a b}) := fun a b => by
    suffices e : G '' {p | p.2 ∈ Icc a b} = G '' (Icc (0 : ℝ) (2 * π) ×ˢ Icc a b) by
      rw [e]
      exact ((isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous).isClosed
    refine Subset.antisymm ?_ (image_mono fun p hp => hp.2)
    rintro _ ⟨⟨s, t⟩, ht, rfl⟩
    refine ⟨(s - toIcoDiv Real.two_pi_pos 0 s * (2 * π), t), ⟨Ico_subset_Icc_self (by
      simpa [zsmul_eq_mul] using sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 s), ht⟩, ?_⟩
    exact Periodic.sub_int_mul_eq (f := fun x => G (x, t)) (fun x => hG.periodic x t) _
  have hsec : ∀ (J : Set ℝ), IsPreconnected J → IsPreconnected (G '' {p | p.2 ∈ J}) := fun J hJ =>
    (show {p : ℝ × ℝ | p.2 ∈ J} = univ ×ˢ J by ext; simp) ▸
      (isPreconnected_univ.prod hJ).image G hG.contMDiff.continuous.continuousOn
  have hopen : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (G '' {p | p.2 ∈ Ioo a b}) := fun a b ha hb =>
    isOpen_image_band hG (isOpen_Ioo.preimage continuous_snd) fun q hq =>
      abs_lt.2 ⟨lt_of_le_of_lt ha hq.1, lt_of_lt_of_le hq.2 hb⟩
  have hM := hW.sdiff (hclosed α β)
  refine ⟨hM, ?_⟩
  have hmem : ∀ {a b : ℝ} {p : ℝ × ℝ}, |p.2| < 1 → -1 < a → b < 1 →
      G p ∈ G '' {p | p.2 ∈ Icc a b} → p.2 ∈ Icc a b := by
    rintro a b p hp ha hb ⟨q, hq, e⟩
    obtain ⟨h2, -⟩ := hG.injective q p
      (abs_lt.2 ⟨lt_of_lt_of_le ha hq.1, lt_of_le_of_lt hq.2 hb⟩) hp e
    exact h2 ▸ hq
  -- the strip over the core, then the strip under it
  set M₁ := W \ G '' {p | p.2 ∈ Icc α 0}
  have h1 : IsPreconnected M₁ := by
    refine isPreconnected_of_union_isOpen (Q := G '' {p | p.2 ∈ Ioo (-1) (0 : ℝ)}) hWc
      (hW.sdiff (hclosed _ _)) (hopen _ _ le_rfl zero_le_one) ?_ ?_
    · refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
      · by_cases hm : y ∈ G '' {p | p.2 ∈ Icc α 0}
        · obtain ⟨p, hp, rfl⟩ := hm
          refine Or.inr ⟨p, ⟨lt_of_lt_of_le hα hp.1, hp.2.lt_of_ne fun e => hy.2 ⟨p.1, ?_⟩⟩, rfl⟩
          show G (p.1, 0) = G p
          rw [← e]
        · exact Or.inl ⟨hy.1, hm⟩
      · rintro y ⟨hy, hm⟩
        refine ⟨hy, fun ⟨s, hs⟩ => hm ⟨(s, 0), ⟨hα0.le, le_rfl⟩, hs⟩⟩
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨hGW p (abs_lt.2 ⟨hp.1, hp.2.trans one_pos⟩), fun ⟨s, hs⟩ => ?_⟩
        obtain ⟨h2, -⟩ := hG.injective (s, 0) p (by simp)
          (abs_lt.2 ⟨hp.1, hp.2.trans one_pos⟩) hs
        simp only at h2
        exact hp.2.not_ge h2.le
    · suffices e : M₁ ∩ G '' {p | p.2 ∈ Ioo (-1) (0 : ℝ)} = G '' {p | p.2 ∈ Ioo (-1) α} from
        e ▸ hsec _ isPreconnected_Ioo
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hy, p, hp, rfl⟩
        exact ⟨p, ⟨hp.1, not_le.1 fun h => hy.2 ⟨p, ⟨h, hp.2.le⟩, rfl⟩⟩, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        have hp1 : |p.2| < 1 := abs_lt.2 ⟨hp.1, hp.2.trans_le (hα0.le.trans zero_le_one)⟩
        refine ⟨⟨hGW p hp1, fun h => ?_⟩, p, ⟨hp.1, hp.2.trans hα0⟩, rfl⟩
        exact (hmem hp1 hα one_pos h).1.not_gt hp.2
  refine isPreconnected_of_union_isOpen (Q := G '' {p | p.2 ∈ Ioo 0 (1 : ℝ)}) h1 hM
    (hopen _ _ (by norm_num) le_rfl) ?_ ?_
  · refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
    · by_cases hm : y ∈ G '' {p | p.2 ∈ Icc α β}
      · obtain ⟨p, hp, rfl⟩ := hm
        exact Or.inr ⟨p, ⟨not_le.1 fun h => hy.2 ⟨p, ⟨hp.1, h⟩, rfl⟩, lt_of_le_of_lt hp.2 hβ⟩, rfl⟩
      · exact Or.inl ⟨hy.1, hm⟩
    · rintro y ⟨hy, hm⟩
      exact ⟨hy, fun ⟨p, hp, e⟩ => hm ⟨p, ⟨hp.1, hp.2.trans hβ0.le⟩, e⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hp1 : |p.2| < 1 := abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hp.1, hp.2⟩
      refine ⟨hGW p hp1, fun h => ?_⟩
      exact (hmem hp1 hα one_pos h).2.not_gt hp.1
  · suffices e : (W \ G '' {p | p.2 ∈ Icc α β}) ∩ G '' {p | p.2 ∈ Ioo 0 (1 : ℝ)} =
        G '' {p | p.2 ∈ Ioo β 1} from e ▸ hsec _ isPreconnected_Ioo
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hy, p, hp, rfl⟩
      exact ⟨p, ⟨not_le.1 fun h => hy.2 ⟨p, ⟨hα0.le.trans hp.1.le, h⟩, rfl⟩, hp.2⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hp1 : |p.2| < 1 := abs_lt.2 ⟨(le_trans (by norm_num) hβ0.le).trans_lt hp.1, hp.2⟩
      refine ⟨⟨hGW p hp1, fun h => ?_⟩, p, ⟨hβ0.trans hp.1, hp.2⟩, rfl⟩
      exact (hmem hp1 hα hβ h).2.not_gt hp.1

/-- A smooth curve from `0` to `P` that runs along one line near both ends closes up to an
embedded circle. -/
theorem exists_circle_of_closing {F : ℝ → S} {P : ℝ} (hP : 1 < P)
    (hF : ∀ s ∈ Ioo (-(1 / 2)) (P + 1 / 2), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ F s)
    (hd : ∀ s ∈ Ico 0 P, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) F s ≠ 0) (hi : InjOn F (Ico 0 P))
    (hend : ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), F (s + P) = F s) :
    ∃ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ range c = F '' Ico 0 P := by
  have hP0 : 0 < P := one_pos.trans hP
  have hπ : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  set L : ℝ → ℝ := fun θ => θ * (P / (2 * π))
  set γ : ℝ → S := fun θ => F (toIcoMod hP0 0 (L θ))
  -- near every parameter the curve is a shift of the given one
  have hloc : ∀ θ, ∃ n : ℤ, L θ - n * P ∈ Ico 0 P ∧
      γ =ᶠ[𝓝 θ] F ∘ fun x => L x - n * P := fun θ => by
    set n := toIcoDiv hP0 0 (L θ)
    have hr : L θ - n * P ∈ Ico 0 P := by
      simpa [n, zsmul_eq_mul] using sub_toIcoDiv_zsmul_mem_Ico hP0 0 (L θ)
    refine ⟨n, hr, ?_⟩
    have hc : Continuous fun x => L x - n * P := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show L θ - n * P ∈ Ioo (-(1 / 2)) P from ⟨by linarith [hr.1], hr.2⟩))]
      with x hx
    show F (toIcoMod hP0 0 (L x)) = F (L x - n * P)
    obtain ⟨h1, h2⟩ := hx
    by_cases h0 : 0 ≤ L x - n * P
    · congr 1
      refine (toIcoMod_eq_iff hP0).2 ⟨⟨h0, by simpa using h2⟩, n, ?_⟩
      simp [zsmul_eq_mul]
    · rw [show toIcoMod hP0 0 (L x) = (L x - n * P) + P from ?_]
      · exact hend _ ⟨h1, by linarith⟩
      refine (toIcoMod_eq_iff hP0).2 ⟨⟨by linarith, add_lt_add_of_lt_of_le (not_le.1 h0) le_rfl⟩, n
          - 1, ?_⟩
      simp [zsmul_eq_mul]
      ring
  have hper : Periodic γ (2 * π) := fun θ => by
    show F (toIcoMod hP0 0 (L (θ + 2 * π))) = F (toIcoMod hP0 0 (L θ))
    rw [show L (θ + 2 * π) = L θ + P by simp only [L]; field_simp, toIcoMod_add_right]
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ := fun θ => by
    obtain ⟨n, hr, e⟩ := hloc θ
    have hl : ContDiff ℝ ∞ fun x => L x - n * P := by fun_prop
    exact ((hF (L θ - n * P) ⟨by linarith [hr.1], lt_add_of_lt_of_nonneg hr.2 (by norm_num)⟩).comp θ
      hl.contMDiff.contMDiffAt).congr_of_eventuallyEq e
  refine ⟨Manifold.circleDescent γ, Manifold.isSmoothEmbedding_circleDescent (by simp) hsm hper
    (fun θ h0 => ?_) (fun x y e => ?_), ?_⟩
  · obtain ⟨n, hr, e⟩ := hloc θ
    have hL : HasDerivAt (fun x => L x - n * P) (P / (2 * π)) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (P / (2 * π))).sub_const ((n : ℝ) * P)
    rw [e.mfderiv_eq, mfderiv_comp θ
      ((hF _ ⟨lt_of_lt_of_le (by norm_num) hr.1, lt_add_of_lt_of_nonneg hr.2
          (by norm_num)⟩).mdifferentiableAt
          (by simp))
      hL.differentiableAt.mdifferentiableAt] at h0
    refine hd _ hr (ContinuousLinearMap.ext_ring ?_)
    have h1 := DFunLike.congr_fun h0 ((P / (2 * π))⁻¹ : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => L x - n * P) θ ((P / (2 * π))⁻¹ : ℝ) = (1 : ℝ) := by
      rw [mfderiv_eq_fderiv, hL.hasFDerivAt.fderiv]
      show (P / (2 * π))⁻¹ • (P / (2 * π)) = 1
      exact inv_mul_cancel₀ (by positivity)
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) F (L θ - n * P)) h2.symm).trans h1
  · have h := hi (by simpa using toIcoMod_mem_Ico hP0 0 (L x))
      (by simpa using toIcoMod_mem_Ico hP0 0 (L y)) e
    obtain ⟨m, hm⟩ : ∃ m : ℤ, L y - L x = m • P := toIcoMod_eq_toIcoMod hP0 |>.1 h
    refine ⟨-m, ?_⟩
    simp only [L, zsmul_eq_mul] at hm
    field_simp at hm
    push_cast
    linarith
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, by simpa using toIcoMod_mem_Ico hP0 0 (L (Complex.arg z)), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Circle.exp (s * (2 * π / P)), ?_⟩
      rw [Manifold.circleDescent_exp hper]
      show F (toIcoMod hP0 0 (L _)) = F s
      rw [show L (s * (2 * π / P)) = s by simp only [L]; field_simp,
        (toIcoMod_eq_self hP0).2 (by simpa using hs)]

/-- The data of the cut: a smooth arc which is the fibre over `π / 2` in the middle of the band and
embedded in the open set, a parameter at which it is, in band coordinates, a graph over the angle
under the band, and no point of the arc between this graph and the middle. -/
structure IsCutArc (G : ℝ × ℝ → S) (W : Set S) (α : ℝ → S) (X Y : ℝ → ℝ) (O : Set ℝ)
    (t₁ ρ : ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α
  deriv_ne : ∀ t, |t| < 1 → mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) α t ≠ 0
  injective : ∀ t t', |t| < 1 → |t'| < 1 → α t = α t' → t = t'
  mapsTo : ∀ t, |t| < 1 → α t ∈ W
  low : ∀ t ∈ Icc (-(5 / 8) : ℝ) (1 / 2), α t = G (π / 2, t)
  band : ∀ t, |t| < 1 → ∀ q : ℝ × ℝ, q.2 ∈ Icc (-(5 / 8) : ℝ) (1 / 2) → α t = G q →
    t = q.2 ∧ G q = G (π / 2, t)
  isOpen : IsOpen O
  contDiffOn_fst : ContDiffOn ℝ ∞ X O
  contDiffOn_snd : ContDiffOn ℝ ∞ Y O
  lift : ∀ t ∈ O, G (X t, Y t) = α t
  cut : t₁ ∈ Ioo (1 / 2 : ℝ) (7 / 8)
  radius_pos : 0 < ρ
  near : ∀ t, |t - t₁| < ρ → (t ∈ O ∧ t ∈ Ioo (0 : ℝ) (7 / 8) ∧ |X t - π / 2| < 1 ∧
    Y t ∈ Ioo (-(7 / 8) : ℝ) (-(5 / 8))) ∧ deriv X t ≠ 0
  above : ∀ t ∈ Icc (0 : ℝ) (7 / 8), ∀ y, Y t₁ < y → y ≤ -(5 / 8) → α t ≠ G (X t₁, y)

/-- **The cut arc.**  Such an arc exists: the fibre moved by a diffeomorphism and cut where the
tilted height is greatest. -/
theorem exists_isCutArc (hG : IsBand G) (hW : IsOpen W)
    (hGW : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ W)
    (hWc : IsPreconnected (W \ range fun s => G (s, (0 : ℝ)))) :
    ∃ α X Y O t₁ ρ, IsCutArc G W α X Y O t₁ ρ := by
  obtain ⟨hMo, hMc⟩ := isPreconnected_diff_band hG hW hGW hWc (α := -(5 / 8)) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set R := G '' {p | p.2 ∈ Icc (-(5 / 8) : ℝ) (1 / 2)}
  have hpi : ∀ t : ℝ, |((π / 2, t) : ℝ × ℝ).1 - π / 2| ≤ 1 := fun t => by simp
  have hoff : ∀ t : ℝ, |t| < 1 → t ∉ Icc (-(5 / 8) : ℝ) (1 / 2) → G (π / 2, t) ∈ W \ R := by
    refine fun t ht hn => ⟨hGW _ ht, fun ⟨q, hq, e⟩ => hn ?_⟩
    obtain ⟨h2, -⟩ := hG.injective q (π / 2, t)
      (abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hq.1, hq.2.trans_lt (by norm_num)⟩) ht e
    exact (show q.2 = t from h2) ▸ hq
  have hfib : ∀ {t t' : ℝ}, |t| < 1 → |t'| < 1 → G (π / 2, t) = G (π / 2, t') → t = t' :=
    fun ht ht' e => (Prod.ext_iff.1 (eq_of_band_eq hG ht ht' (hpi _) (hpi _) e)).2
  obtain ⟨φ, hφ, hfix, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.finrank_real_complex]; norm_num) hMo hMc
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (x := ![G (π / 2, 3 / 4), G (π / 2, 7 / 8)]) (y := ![G (π / 2, -(3 / 4)), G (π / 2, 7 / 8)])
    (injective_pair_iff_ne.2 fun e => by
      have := hfib (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) e
      norm_num at this)
    (injective_pair_iff_ne.2 fun e => by
      have := hfib (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) e
      norm_num at this)
    (Fin.forall_fin_two.2 ⟨hoff _ (by norm_num [abs_of_pos]) (by norm_num),
      hoff _ (by norm_num [abs_of_pos]) (by norm_num)⟩)
    (Fin.forall_fin_two.2 ⟨hoff _ (by norm_num [abs_of_pos]) (by norm_num),
      hoff _ (by norm_num [abs_of_pos]) (by norm_num)⟩)
  have hφR : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-(5 / 8) : ℝ) (1 / 2) → φ (G q) = G q := fun q hq =>
    hfix _ fun h => h.2 ⟨q, hq, rfl⟩
  have hφ0 : φ (G (π / 2, 3 / 4)) = G (π / 2, -(3 / 4)) := hφ 0
  have hφ1 : φ (G (π / 2, 7 / 8)) = G (π / 2, 7 / 8) := hφ 1
  -- the moved arc
  set α : ℝ → S := fun t => φ (G (π / 2, t))
  have hline : ContDiff ℝ ∞ fun t : ℝ => ((π / 2, t) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
  have hαs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α :=
    φ.contMDiff.comp (hG.contMDiff.comp hline.contMDiff)
  have hαd : ∀ t, |t| < 1 → mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) α t ≠ 0 := fun t ht h0 => by
    have hl : HasDerivAt (fun t : ℝ => ((π / 2, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    refine mfderiv_band_comp_ne_zero hG (s := t) ht hl (by simp) (ContinuousLinearMap.ext_ring ?_)
    have e := mfderiv_comp t (φ.contMDiff.mdifferentiable (by simp) _)
      ((hG.contMDiff.comp hline.contMDiff).mdifferentiable (by simp) t)
    rw [show α = φ ∘ (G ∘ fun t : ℝ => ((π / 2, t) : ℝ × ℝ)) from rfl, e] at h0
    refine ((φ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1 ?_
    exact (DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm
  have hαR : ∀ t, |t| < 1 → ∀ q : ℝ × ℝ, q.2 ∈ Icc (-(5 / 8) : ℝ) (1 / 2) → α t = G q →
      t = q.2 ∧ G q = G (π / 2, t) := by
    intro t ht q hq e
    have e' : G (π / 2, t) = G q := φ.injective (e.trans (hφR q hq).symm)
    obtain ⟨h2, -⟩ := hG.injective (π / 2, t) q ht
      (abs_lt.2 ⟨by linarith [hq.1], hq.2.trans_lt (by norm_num)⟩) e'
    exact ⟨h2, e'.symm⟩
  have hαlow : ∀ t : ℝ, t ∈ Icc (-(5 / 8) : ℝ) (1 / 2) → α t = G (π / 2, t) := fun t ht => hφR _ ht
  have hαi : ∀ {t t' : ℝ}, |t| < 1 → |t'| < 1 → α t = α t' → t = t' := fun ht ht' e =>
    hfib ht ht' (φ.injective e)
  -- the greatest tilted height
  set B : Set (ℝ × ℝ) := Icc (π / 2 - 1) (π / 2 + 1) ×ˢ Icc (-(7 / 8) : ℝ) (-(5 / 8))
  set Z₀ := B ∩ G ⁻¹' (α '' Icc (0 : ℝ) (7 / 8))
  have hZ₀ : IsCompact Z₀ := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isCompact_Icc.image hαs.continuous).isClosed.preimage hG.contMDiff.continuous)
  have hq₀ : ((π / 2, -(3 / 4)) : ℝ × ℝ) ∈ Z₀ :=
    ⟨⟨⟨sub_le_self _ zero_le_one, le_add_of_nonneg_right zero_le_one⟩, by norm_num, by norm_num⟩, 3
        / 4,
      ⟨by norm_num, by norm_num⟩, hφ0⟩
  set ψ : ℝ × ℝ → ℝ := fun q => q.2 - (q.1 - π / 2) ^ 2
  obtain ⟨⟨x₁, y₁⟩, hp, hmax⟩ := hZ₀.exists_isMaxOn ⟨_, hq₀⟩
    (show Continuous ψ by fun_prop).continuousOn
  obtain ⟨⟨hx₁, hy₁⟩, t₁, ht₁, hαt₁⟩ := hp
  have hψ₀ : -(3 / 4) ≤ y₁ - (x₁ - π / 2) ^ 2 := by simpa [ψ] using hmax hq₀
  have hxb : |x₁ - π / 2| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [hy₁.2, sq_nonneg (x₁ - π / 2)]
  have hyb : |y₁| < 1 := abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hy₁.1, by linarith [hy₁.2]⟩
  have ht₁1 : |t₁| < 1 := abs_lt.2
      ⟨lt_of_lt_of_le (by norm_num) ht₁.1, ht₁.2.trans_lt (by norm_num)⟩
  have hy₁' : y₁ < -(5 / 8) := hy₁.2.lt_of_ne fun e => by
    have := (hαR t₁ ht₁1 (x₁, y₁) ⟨by linarith, e.trans_le (by norm_num)⟩ hαt₁).1
    simp only at this
    exact ht₁.1.not_gt (this.trans_lt (e.trans_lt (by norm_num)))
  have hy₁'' : -(7 / 8) < y₁ := by nlinarith [sq_nonneg (x₁ - π / 2)]
  have ht₁h : 1 / 2 < t₁ := by
    by_contra hle
    have e := (hαlow t₁ ⟨by linarith [ht₁.1], not_lt.1 hle⟩).symm.trans hαt₁
    obtain ⟨h2, -⟩ := hG.injective _ (x₁, y₁) ht₁1 hyb e
    simp only at h2
    exact ht₁.1.not_gt (h2.trans_lt (hy₁'.trans_le (by norm_num)))
  have ht₁u : t₁ < 7 / 8 := ht₁.2.lt_of_ne fun e => by
    rw [e] at hαt₁
    obtain ⟨h2, -⟩ := hG.injective (π / 2, 7 / 8) (x₁, y₁) (by norm_num [abs_of_pos]) hyb
      (hφ1.symm.trans hαt₁)
    simp only at h2
    exact hy₁'.not_ge (le_of_le_of_eq (by norm_num) h2)
  -- the coordinates of the arc near the cut
  have hlocG := hG.isLocalDiffeomorphAt (x₁, y₁) hyb
  set β : ℝ → ℝ × ℝ := hlocG.localInverse ∘ α
  set O := α ⁻¹' hlocG.localInverse.source
  have hOo : IsOpen O := hlocG.localInverse_open_source.preimage hαs.continuous
  have ht₁O : t₁ ∈ O := by
    show α t₁ ∈ hlocG.localInverse.source
    rw [hαt₁]
    exact hlocG.localInverse_mem_source
  have hβ₁ : β t₁ = (x₁, y₁) := by
    show hlocG.localInverse (α t₁) = _
    rw [hαt₁]
    exact hlocG.localInverse_left_inv hlocG.localInverse_mem_target
  have hβs : ContDiffOn ℝ ∞ β O := contMDiffOn_iff_contDiffOn.1
    (hlocG.localInverse_contMDiffOn.comp hαs.contMDiffOn fun t ht => ht)
  have hβα : ∀ t ∈ O, G (β t) = α t := fun t ht => hlocG.localInverse_right_inv ht
  set X := fun t => (β t).1
  set Y := fun t => (β t).2
  have hXs : ContDiffOn ℝ ∞ X O := contDiff_fst.comp_contDiffOn hβs
  have hYs : ContDiffOn ℝ ∞ Y O := contDiff_snd.comp_contDiffOn hβs
  have hdβ : ∀ t ∈ O, HasDerivAt β (deriv X t, deriv Y t) t := fun t ht =>
    (((hXs.contDiffAt (hOo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt).prodMk
      (((hYs.contDiffAt (hOo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt)
  have hbox : ∀ᶠ t in 𝓝 t₁, t ∈ O ∧ t ∈ Ioo (0 : ℝ) (7 / 8) ∧ |X t - π / 2| < 1 ∧
      Y t ∈ Ioo (-(7 / 8) : ℝ) (-(5 / 8)) := by
    have hcX := (hXs.continuousOn.continuousAt (hOo.mem_nhds ht₁O))
    have hcY := (hYs.continuousOn.continuousAt (hOo.mem_nhds ht₁O))
    have hX₁ : X t₁ = x₁ := congrArg Prod.fst hβ₁
    have hY₁ : Y t₁ = y₁ := congrArg Prod.snd hβ₁
    filter_upwards [hOo.mem_nhds ht₁O, isOpen_Ioo.mem_nhds (show t₁ ∈ Ioo (0 : ℝ) (7 / 8) from
      ⟨lt_of_le_of_lt (by norm_num) ht₁h, ht₁u⟩),
          (show ContinuousAt (fun t => |X t - π / 2|) t₁ from
      (hcX.sub continuousAt_const).abs).eventually_lt continuousAt_const
      (show |X t₁ - π / 2| < 1 by rw [hX₁]; exact hxb), hcY.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (show Y t₁ ∈ Ioo (-(7 / 8) : ℝ) (-(5 / 8)) from hY₁ ▸ ⟨hy₁'', hy₁'⟩))] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hX₁ : X t₁ = x₁ := congrArg Prod.fst hβ₁
  have hY₁ : Y t₁ = y₁ := congrArg Prod.snd hβ₁
  have hdX : deriv X t₁ ≠ 0 := by
    intro h0
    have hd : HasDerivAt (fun t => ψ (β t)) (deriv Y t₁) t₁ := by
      have h1 := (hdβ t₁ ht₁O)
      have hXd : HasDerivAt X (deriv X t₁) t₁ :=
        ((hXs.contDiffAt (hOo.mem_nhds ht₁O)).differentiableAt (by simp)).hasDerivAt
      have hYd : HasDerivAt Y (deriv Y t₁) t₁ :=
        ((hYs.contDiffAt (hOo.mem_nhds ht₁O)).differentiableAt (by simp)).hasDerivAt
      exact (hYd.sub ((hXd.sub_const (π / 2)).pow 2)).congr_deriv (by rw [h0]; simp)
    have hm : IsLocalMax (fun t => ψ (β t)) t₁ := by
      filter_upwards [hbox] with t ht
      rw [hβ₁]
      obtain ⟨a1, a2⟩ := abs_lt.1 ht.2.2.1
      exact hmax ⟨⟨⟨by linarith, sub_le_iff_le_add'.1 a2.le⟩, ht.2.2.2.1.le, ht.2.2.2.2.le⟩,
        t, Ioo_subset_Icc_self ht.2.1, (hβα t ht.1).symm⟩
    have hY0 : deriv Y t₁ = 0 := hm.hasDerivAt_eq_zero hd
    have hb : HasDerivAt β 0 t₁ := by simpa [h0, hY0, Prod.mk_zero_zero] using hdβ t₁ ht₁O
    refine hαd t₁ ht₁1 ?_
    rw [((Filter.eventuallyEq_of_mem (hOo.mem_nhds ht₁O) fun t ht => (hβα t ht).symm) :
      α =ᶠ[𝓝 t₁] G ∘ β).mfderiv_eq, mfderiv_comp t₁ (hG.contMDiff.mdifferentiable (by simp) _)
      hb.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hb.hasFDerivAt.fderiv]
    ext
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (β t₁) ((1 : ℝ) • (0 : ℝ × ℝ)) = 0
    rw [smul_zero]
    exact map_zero _
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, ∀ t, |t - t₁| < ρ → (t ∈ O ∧ t ∈ Ioo (0 : ℝ) (7 / 8) ∧
      |X t - π / 2| < 1 ∧ Y t ∈ Ioo (-(7 / 8) : ℝ) (-(5 / 8))) ∧ deriv X t ≠ 0 := by
    have hne : ∀ᶠ t in 𝓝 t₁, deriv X t ≠ 0 :=
      ((hXs.continuousOn_deriv_of_isOpen hOo (by simp)).continuousAt
        (hOo.mem_nhds ht₁O)).eventually_ne hdX
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (hbox.and hne)
    exact ⟨ρ, hρ, fun t ht => h (by rwa [Real.dist_eq])⟩
  refine ⟨α, X, Y, O, t₁, ρ,
    { smooth := hαs
      deriv_ne := hαd
      injective := fun t t' ht ht' e => hαi ht ht' e
      mapsTo := fun t ht => ?_
      low := hαlow
      band := hαR
      isOpen := hOo
      contDiffOn_fst := hXs
      contDiffOn_snd := hYs
      lift := hβα
      cut := ⟨ht₁h, ht₁u⟩
      radius_pos := hρ
      near := fun t ht => hρs t ht
      above := fun t ht y hy hy' e => ?_ }⟩
  · by_contra hout
    have e : φ (α t) = α t := hfix _ fun hm => hout hm.1
    have e' : α t = G (π / 2, t) := φ.injective e
    exact hout (e' ▸ hGW _ ht)
  · have hmem : ((X t₁, y) : ℝ × ℝ) ∈ Z₀ := by
      rw [hX₁]
      exact ⟨⟨hx₁, by linarith [hy₁.1], hy'⟩, t, ht, hX₁ ▸ e⟩
    have := hmax hmem
    simp only [ψ, mem_ofPred_eq, hX₁] at this
    linarith

/-- **The closing curve.**  The cut arc turned upwards by a rounded corner into the fibre. -/
theorem exists_closing_curve (hG : IsBand G) (hW : IsOpen W)
    (hGW : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ W)
    (hWc : IsPreconnected (W \ range fun s => G (s, (0 : ℝ)))) :
    ∃ (F : ℝ → S) (P : ℝ), 1 < P ∧
      (∀ s ∈ Ioo (-(1 / 2)) (P + 1 / 2), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ F s) ∧
      (∀ s ∈ Ico 0 P, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) F s ≠ 0) ∧ InjOn F (Ico 0 P) ∧
      (∀ s ∈ Icc (-(5 / 8) : ℝ) (1 / 2), F s = G (π / 2, s)) ∧
      (∀ s, -(1 / 2) ≤ s → s < 1 / 2 → F (s + P) = G (π / 2, s)) ∧ MapsTo F (Ico 0 P) W ∧
      ∀ s ∈ Ico 0 P, ∀ q : ℝ × ℝ, |q.2| ≤ 1 / 2 → G q = F s →
        F s ∈ G '' ({π / 2} ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
  obtain ⟨α, X, Y, O, t₁, ρ, hC⟩ := exists_isCutArc hG hW hGW hWc
  obtain ⟨hαs, hαd, hαi, hαW, hαlow, hαR, hOo, hXs, hYs, hβα, ⟨ht₁h, ht₁u⟩, hρ, hρs, habove⟩ := hC
  obtain ⟨⟨ht₁O, -, hxb, hy₁'', hy₁'⟩, -⟩ := hρs t₁ (by simpa using hρ)
  set x₁ := X t₁ with hX₁'
  set y₁ := Y t₁ with hY₁'
  have hX₁ : X t₁ = x₁ := rfl
  have hY₁ : Y t₁ = y₁ := rfl
  have ht₁1 : |t₁| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hαt₁ : α t₁ = G (x₁, y₁) := (hβα t₁ ht₁O).symm
  have hXinj : InjOn X (Ioo (t₁ - ρ) (t₁ + ρ)) := by
    have key : ∀ u ∈ Ioo (t₁ - ρ) (t₁ + ρ), ∀ v ∈ Ioo (t₁ - ρ) (t₁ + ρ), u < v → X u ≠ X v := by
      intro u hu v hv huv e
      have hin : ∀ z ∈ Icc u v, |z - t₁| < ρ := fun z hz =>
        abs_lt.2 ⟨by linarith [hu.1, hz.1], by linarith [hv.2, hz.2]⟩
      obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero huv
        (hXs.continuousOn.mono fun z hz => (hρs z (hin z hz)).1.1) e
      exact (hρs z (hin z (Ioo_subset_Icc_self hz))).2 hz0
    intro u hu v hv e
    rcases lt_trichotomy u v with h | h | h
    exacts [absurd e (key u hu v hv h), h, absurd e.symm (key v hv u hu h)]
  obtain ⟨w, hw, hwρ, hwt, hwy, hnear⟩ : ∃ w > 0, 4 * w < ρ ∧ 4 * w < t₁ - 1 / 2 ∧
      4 * w < -(5 / 8) - y₁ ∧ ∀ t v, |t - t₁| ≤ 4 * w → 0 ≤ v → v ≤ 4 * w →
        G (X t, Y t + v) ∉ α '' Icc 0 (t₁ - ρ) ∧ Y t + v < -(5 / 8) := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => (X p.1, Y p.1 + p.2)) (t₁, 0) :=
      (ContinuousAt.comp (x := ((t₁, 0) : ℝ × ℝ)) (hXs.continuousOn.continuousAt
        (hOo.mem_nhds ht₁O)) continuousAt_fst).prodMk
      ((ContinuousAt.comp (x := ((t₁, 0) : ℝ × ℝ)) (hYs.continuousOn.continuousAt
        (hOo.mem_nhds ht₁O)) continuousAt_fst).add continuousAt_snd)
    have hno : (fun q : ℝ × ℝ => G q) ⁻¹' (α '' Icc 0 (t₁ - ρ))ᶜ ∩ {q | q.2 < -(5 / 8)} ∈
        𝓝 ((X t₁, Y t₁ + 0) : ℝ × ℝ) := by
      refine (((isCompact_Icc.image hαs.continuous).isClosed.isOpen_compl.preimage
        hG.contMDiff.continuous).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ?_
      rw [hX₁, hY₁, add_zero]
      refine ⟨fun ⟨t, ht, e⟩ => ?_, hy₁'⟩
      have := hαi _ _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2, ht₁u]⟩) ht₁1
        (e.trans hαt₁.symm)
      linarith [ht.2]
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds hno)
    obtain ⟨m, hm, hm1, hm2, hm3, hm4⟩ : ∃ m > 0, m < r ∧ m < ρ ∧ m < t₁ - 1 / 2 ∧
        m < -(5 / 8) - y₁ := by
      obtain ⟨m, hm0, hm⟩ := exists_between (show (0 : ℝ) <
        min (min r ρ) (min (t₁ - 1 / 2) (-(5 / 8) - y₁)) by
        simp only [lt_min_iff]; exact ⟨⟨hr, hρ⟩, by linarith, by linarith⟩)
      simp only [lt_min_iff] at hm
      exact ⟨m, hm0, hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩
    refine ⟨m / 4, by linarith, by linarith, by linarith, by linarith, fun t v ht hv hv' => ?_⟩
    have := hrs (show ((t, v) : ℝ × ℝ) ∈ Metric.ball ((t₁, 0) : ℝ × ℝ) r by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg hv]
      constructor <;> linarith)
    exact this
  -- the pieces
  set τ : ℝ → ℝ := fun s => t₁ - cornerRamp w (t₁ - s)
  set ν : ℝ → ℝ := fun s => cornerRamp w (s - (t₁ - w))
  set yy : ℝ → ℝ := fun s => Y (τ s) + ν s
  set xx : ℝ → ℝ := fun s =>
    X (τ s) + (π / 2 - x₁) * Real.smoothTransition (8 * (yy s + 5 / 8))
  set F : ℝ → S := fun s => if s ≤ t₁ - w then α (τ s) else G (xx s, yy s) with hFdef
  set P := t₁ - w - y₁ with hPdef
  have hτle : ∀ s, τ s ≤ t₁ := fun s => sub_le_self _ (cornerRamp_nonneg hw)
  have hτge : ∀ s, s ≤ t₁ → s ≤ τ s := fun s hs => by
    have := cornerRamp_le (w := w) (sub_nonneg.2 hs)
    simp only [τ]
    linarith
  have hτ₁ : ∀ s, t₁ ≤ s → τ s = t₁ := fun s hs => by
    simp only [τ, cornerRamp_of_nonpos hw (sub_nonpos.2 hs), sub_zero]
  have hτid : ∀ s, s ≤ t₁ - 2 * w → τ s = s := fun s hs => by
    simp only [τ, cornerRamp_of_ge hw (show 2 * w ≤ t₁ - s by linarith), sub_sub_cancel]
  have hτlt : ∀ s, s < t₁ → τ s < t₁ := fun s hs =>
    sub_lt_self _ (cornerRamp_pos hw (sub_pos.2 hs))
  have hτinj : ∀ {s s'}, s < t₁ → s' < t₁ → τ s = τ s' → s = s' := fun hs hs' e => by
    have := injOn_cornerRamp hw (sub_pos.2 hs) (sub_pos.2 hs') (by simpa [τ] using e)
    linarith
  have hτρ : ∀ s, t₁ - ρ < s → |τ s - t₁| < ρ := fun s hs => by
    refine abs_lt.2 ⟨?_, by linarith [hτle s]⟩
    rcases le_total s t₁ with h | h
    · linarith [hτge s h]
    · rw [hτ₁ s h]; linarith
  have hν0 : ∀ s, s ≤ t₁ - w → ν s = 0 := fun s hs => cornerRamp_of_nonpos hw (by linarith)
  have hyY : ∀ s, yy s = Y (τ s) + ν s := fun _ => rfl
  have hνr : ∀ s, ν s = cornerRamp w (s - (t₁ - w)) := fun _ => rfl
  have hxX : ∀ s, yy s ≤ -(5 / 8) → xx s = X (τ s) := fun s hs => by
    simp only [xx, Real.smoothTransition.zero_of_nonpos
      (show 8 * (yy s + 5 / 8) ≤ 0 by linarith), mul_zero, add_zero]
  have hcorner : ∀ s, t₁ - ρ < s → s < t₁ + w → yy s < -(5 / 8) ∧
      xx s = X (τ s) := fun s hs hs' => by
    have hy : yy s < -(5 / 8) := by
      by_cases h : s ≤ t₁ - w
      · simp only [yy, hν0 s h, add_zero]
        exact (hρs _ (hτρ s hs)).1.2.2.2.2
      · have h' : t₁ - w < s := not_le.1 h
        refine (hnear (τ s) (ν s) ?_ (cornerRamp_nonneg hw) ?_).2
        · rw [abs_le]
          refine ⟨?_, by linarith [hτle s]⟩
          rcases le_total s t₁ with h'' | h''
          · linarith [hτge s h'']
          · rw [hτ₁ s h'']; linarith
        · exact (cornerRamp_le (by linarith)).trans (by linarith)
    exact ⟨hy, hxX s hy.le⟩
  have hlin : ∀ s, t₁ + w ≤ s → yy s = y₁ + (s - (t₁ - w)) := fun s hs => by
    simp only [yy, ν, hτ₁ s (by linarith), hY₁, cornerRamp_of_ge hw
      (show 2 * w ≤ s - (t₁ - w) by linarith)]
  have hxbox : ∀ s, t₁ - ρ < s → |xx s - π / 2| < 1 := fun s hs => by
    rcases lt_or_ge s (t₁ + w) with h | h
    · rw [(hcorner s hs h).2]
      exact (hρs _ (hτρ s hs)).1.2.2.1
    · simp only [xx, hτ₁ s (by linarith), hX₁]
      set r := Real.smoothTransition (8 * (yy s + 5 / 8))
      have hr0 : 0 ≤ r := Real.smoothTransition.nonneg _
      have hr1 : r ≤ 1 := Real.smoothTransition.le_one _
      rw [show x₁ + (π / 2 - x₁) * r - π / 2 = (1 - r) * (x₁ - π / 2) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 hr1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt hxb
  have hybd : ∀ s, t₁ - ρ < s → s < P + 1 / 2 → |yy s| < 1 := fun s hs hs' => by
    rcases lt_or_ge s (t₁ + w) with h | h
    · have h1 := (hρs _ (hτρ s hs)).1.2.2.2.1
      have h2 : (0 : ℝ) ≤ ν s := cornerRamp_nonneg hw
      exact abs_lt.2 ⟨by simp only [yy]; linarith, by linarith [(hcorner s hs h).1]⟩
    · rw [hlin s h]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hfibre : ∀ s, t₁ + w ≤ s → -(1 / 2) ≤ yy s → xx s = π / 2 := fun s hs hy => by
    simp only [xx, hτ₁ s (by linarith), hX₁, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 8 * (yy s + 5 / 8) by linarith)]
    ring
  have hFα : ∀ s, s ≤ t₁ - w → F s = α (τ s) := fun s hs => if_pos hs
  have hFG : ∀ s, t₁ - ρ < s → F s = G (xx s, yy s) := fun s hs => by
    simp only [hFdef]
    split_ifs with h
    · rw [← hβα _ (hρs _ (hτρ s hs)).1.1, (hcorner s hs (by linarith)).2]
      simp only [yy, hν0 s h, add_zero]
    · rfl
  have hτs : ContDiff ℝ ∞ τ :=
    contDiff_const.sub ((contDiff_cornerRamp w).comp (contDiff_const.sub contDiff_id))
  have hνs : ContDiff ℝ ∞ ν := (contDiff_cornerRamp w).comp (contDiff_id.sub contDiff_const)
  have hZs : ∀ s, t₁ - ρ < s → ContDiffAt ℝ ∞ (fun s => ((xx s, yy s) : ℝ × ℝ)) s := fun s hs => by
    have hn := hOo.mem_nhds (hρs _ (hτρ s hs)).1.1
    have hy : ContDiffAt ℝ ∞ yy s :=
      ((hYs.contDiffAt hn).comp s hτs.contDiffAt).add hνs.contDiffAt
    exact (((hXs.contDiffAt hn).comp s hτs.contDiffAt).add (contDiffAt_const.mul
      (Real.smoothTransition.contDiff.contDiffAt.comp s
        (contDiffAt_const.mul (hy.add contDiffAt_const))))).prodMk hy
  have hFZ : ∀ s, t₁ - ρ < s → F =ᶠ[𝓝 s] G ∘ fun s => ((xx s, yy s) : ℝ × ℝ) := fun s hs =>
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun u hu => hFG u hu
  have hFτ : ∀ s, s < t₁ - w → F =ᶠ[𝓝 s] α ∘ τ := fun s hs =>
    Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun u hu => hFα u (le_of_lt hu)
  have hP1 : t₁ + w + 1 / 2 < P := by simp only [hPdef]; linarith
  have hFlow : ∀ s ∈ Icc (-(5 / 8) : ℝ) (1 / 2), F s = G (π / 2, s) := fun s hs => by
    rw [hFα s (by linarith [hs.2]), hτid s (by linarith [hs.2]), hαlow s hs]
  have hFhigh : ∀ s, -(1 / 2) ≤ s → s < 1 / 2 → F (s + P) = G (π / 2, s) := fun s h1 h2 => by
    have hy : yy (s + P) = s := by rw [hlin _ (by linarith), hPdef]; ring
    rw [hFG _ (by linarith), hy, hfibre _ (by linarith) (by rwa [hy])]
  have hτ0 : ∀ s, 0 ≤ s → s ≤ t₁ - w → 0 ≤ τ s ∧ τ s < t₁ ∧ |τ s| < 1 := fun s h0 hs => by
    have h1 := hτge s (by linarith)
    have h2 := hτlt s (by linarith)
    exact ⟨by linarith, h2, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  -- an arc point is no point of the corner or of the rise
  have hsep : ∀ s s', 0 ≤ s → s ≤ t₁ - w → t₁ - w < s' → s' < P → F s ≠ F s' := by
    clear_value F P xx yy ν τ
    intro s s' h0 hs hs' hs'P e
    obtain ⟨ht0, htlt, htabs⟩ := hτ0 s h0 hs
    rw [hFα s hs, hFG s' (by linarith)] at e
    rcases lt_or_ge s' (t₁ + w) with h | h
    · obtain ⟨hyc, hxc⟩ := hcorner s' (by linarith) h
      rw [hxc] at e
      have hτ'abs : |τ s' - t₁| ≤ 4 * w := by
        rw [abs_le]
        refine ⟨?_, by linarith [hτle s']⟩
        rcases le_total s' t₁ with h' | h'
        · linarith [hτge s' h']
        · rw [hτ₁ s' h']; linarith
      by_cases htρ : τ s ≤ t₁ - ρ
      · rw [hyY, hνr] at e
        exact (hnear (τ s') _ hτ'abs (cornerRamp_nonneg hw)
          ((cornerRamp_le (by linarith)).trans (by linarith))).1 ⟨τ s, ⟨ht0, htρ⟩, e⟩
      have hts : |τ s - t₁| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
      obtain ⟨⟨hO', -, hbx, hby⟩, -⟩ := hρs _ hts
      rw [← hβα _ hO'] at e
      have e' := eq_of_band_eq hG (p := (X (τ s), Y (τ s))) (q := (X (τ s'), yy s'))
        (abs_lt.2 ⟨by linarith [hby.1], by linarith [hby.2]⟩) (hybd s' (by linarith) (by linarith))
        hbx.le (hρs _ (hτρ s' (by linarith))).1.2.2.1.le e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
      have hττ : τ s = τ s' := hXinj
        (abs_lt.1 hts |> fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        ⟨by linarith [(abs_le.1 hτ'abs).1], by linarith [(abs_le.1 hτ'abs).2]⟩ e1
      have hν : 0 < ν s' := hνr s' ▸ cornerRamp_pos hw (by linarith)
      have e3 : Y (τ s') = Y (τ s') + ν s' := (congrArg Y hττ).symm.trans (e2.trans (hyY s'))
      linarith
    · have hy := hlin s' h
      have hy0 : yy s' < 0 := by rw [hy]; linarith
      by_cases hlow : yy s' ≤ -(5 / 8)
      · rw [hxX s' hlow, hτ₁ s' (by linarith), hX₁] at e
        exact habove (τ s) ⟨ht0, by linarith⟩ (yy s') (by rw [hy]; linarith) hlow e
      · have := (hαR (τ s) htabs (xx s', yy s')
          ⟨(not_le.1 hlow).le, by linarith⟩ e).1
        simp only at this
        linarith
  have hinj : InjOn F (Ico 0 P) := by
    clear_value F P xx yy ν τ
    intro s hs s' hs' e
    rcases le_or_gt s (t₁ - w) with h | h <;> rcases le_or_gt s' (t₁ - w) with h' | h'
    · rw [hFα s h, hFα s' h'] at e
      exact hτinj (by linarith) (by linarith)
        (hαi _ _ (hτ0 s hs.1 h).2.2 (hτ0 s' hs'.1 h').2.2 e)
    · exact absurd e (hsep s s' hs.1 h h' hs'.2)
    · exact absurd e.symm (hsep s' s hs'.1 h' h hs.2)
    rw [hFG s (by linarith), hFG s' (by linarith)] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (eq_of_band_eq hG (p := (xx s, yy s)) (q := (xx s', yy s'))
      (hybd s (by linarith) (by linarith [hs.2])) (hybd s' (by linarith) (by linarith [hs'.2]))
      (hxbox s (by linarith)).le (hxbox s' (by linarith)).le e)
    simp only at e1 e2
    have key : ∀ u v, t₁ - w < u → t₁ - w < v → u < t₁ → xx u = xx v → yy u = yy v → u = v := by
      intro u v hu hv hut ex ey
      have hz := (hcorner u (by linarith) (by linarith)).1.le
      rw [hxX u hz, hxX v (ey ▸ hz)] at ex
      have hττ : τ u = τ v := hXinj
        (abs_lt.1 (hτρ u (by linarith)) |> fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        (abs_lt.1 (hτρ v (by linarith)) |> fun h => ⟨by linarith [h.1], by linarith [h.2]⟩) ex
      rcases lt_or_ge v t₁ with hvt | hvt
      · exact hτinj hut hvt hττ
      · exact absurd (hττ.trans (hτ₁ v hvt)) (hτlt u hut).ne
    rcases lt_or_ge s t₁ with ha | ha
    · exact key s s' h h' ha e1 e2
    rcases lt_or_ge s' t₁ with hb | hb
    · exact (key s' s h' h hb e1.symm e2.symm).symm
    rw [hyY, hyY, hτ₁ s ha, hτ₁ s' hb, add_right_inj, hνr, hνr] at e2
    have := injOn_cornerRamp hw (show 0 < s - (t₁ - w) by linarith)
      (show 0 < s' - (t₁ - w) by linarith) e2
    linarith
  refine ⟨F, P, by linarith, fun s hs => ?_, fun s hs => ?_, hinj, hFlow, hFhigh, ?_, ?_⟩
  · rcases lt_or_ge s (t₁ - w) with h | h
    · exact (hαs.contMDiffAt.comp s hτs.contMDiff.contMDiffAt).congr_of_eventuallyEq (hFτ s h)
    · exact (hG.contMDiff.contMDiffAt.comp s
        (hZs s (by linarith)).contMDiffAt).congr_of_eventuallyEq (hFZ s (by linarith))
  · rcases lt_or_ge s (t₁ - w) with h | h
    · have hdτ : HasDerivAt τ (deriv (cornerRamp w) (t₁ - s)) s := by
        simpa using ((hasDerivAt_cornerRamp w (t₁ - s)).comp s
          ((hasDerivAt_id s).const_sub t₁)).const_sub t₁
      intro h0
      rw [(hFτ s h).mfderiv_eq, mfderiv_comp s (hαs.mdifferentiable (by simp) _)
        hdτ.differentiableAt.mdifferentiableAt] at h0
      refine hαd (τ s) (hτ0 s hs.1 h.le).2.2 (ContinuousLinearMap.ext_ring ?_)
      have hne := deriv_cornerRamp_pos hw (show 0 < t₁ - s by linarith)
      have h1 := DFunLike.congr_fun h0 ((deriv (cornerRamp w) (t₁ - s))⁻¹ : ℝ)
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ s ((deriv (cornerRamp w) (t₁ - s))⁻¹ : ℝ) = (1 : ℝ) := by
        rw [mfderiv_eq_fderiv, hdτ.hasFDerivAt.fderiv]
        show (deriv (cornerRamp w) (t₁ - s))⁻¹ • deriv (cornerRamp w) (t₁ - s) = 1
        exact inv_mul_cancel₀ hne.ne'
      exact (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) α (τ s)) h2.symm).trans h1
    have hsρ : t₁ - ρ < s := by linarith
    rw [(hFZ s hsρ).mfderiv_eq]
    refine mfderiv_band_comp_ne_zero hG (hybd s hsρ (by linarith [hs.2]))
      ((hZs s hsρ).differentiableAt (by simp)).hasDerivAt fun h0 => ?_
    have hn := hOo.mem_nhds (hρs _ (hτρ s hsρ)).1.1
    have hd := ((hZs s hsρ).differentiableAt (by simp)).hasDerivAt
    rw [h0] at hd
    have hdy : HasDerivAt yy 0 s := by
      simpa [comp_def] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
    have hdx : HasDerivAt xx 0 s := by
      simpa [comp_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
    have hdτ : HasDerivAt τ (deriv (cornerRamp w) (t₁ - s)) s := by
      simpa using ((hasDerivAt_cornerRamp w (t₁ - s)).comp s
        ((hasDerivAt_id s).const_sub t₁)).const_sub t₁
    rcases lt_or_ge s t₁ with hst | hst
    · have hev : xx =ᶠ[𝓝 s] X ∘ τ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hsρ (show s < t₁ + w by linarith))
          fun u hu => (hcorner u hu.1 hu.2).2
      have h1 := (((hXs.contDiffAt hn).differentiableAt (by simp)).hasDerivAt.comp s hdτ
        ).congr_of_eventuallyEq hev
      exact mul_ne_zero (hρs _ (hτρ s hsρ)).2
        (deriv_cornerRamp_pos hw (sub_pos.2 hst)).ne' (h1.unique hdx)
    · rw [deriv_cornerRamp_of_nonpos hw (sub_nonpos.2 hst)] at hdτ
      have h1 := (((hYs.contDiffAt hn).differentiableAt (by simp)).hasDerivAt.comp s hdτ).add
        ((hasDerivAt_cornerRamp w (s - (t₁ - w))).comp s ((hasDerivAt_id s).sub_const (t₁ - w)))
      have h2 := h1.unique hdy
      simp only [mul_zero, mul_one, zero_add] at h2
      exact (deriv_cornerRamp_pos hw (show 0 < s - (t₁ - w) by linarith)).ne' h2
  · intro s hs
    by_cases h : s ≤ t₁ - w
    · rw [hFα s h]
      exact hαW _ (hτ0 s hs.1 h).2.2
    · rw [hFG s (by linarith [not_le.1 h])]
      exact hGW _ (hybd s (by linarith [not_le.1 h]) (by linarith [hs.2]))
  · intro s hs q hq e
    obtain ⟨hq1, hq2⟩ := abs_le.1 (show |q.2| ≤ 1 / 2 from hq)
    by_cases h : s ≤ t₁ - w
    · rw [hFα s h] at e ⊢
      obtain ⟨ht, e'⟩ := hαR (τ s) (hτ0 s hs.1 h).2.2 q ⟨by linarith, hq2⟩ e.symm
      exact ⟨(π / 2, τ s), ⟨rfl, by rw [ht]; exact ⟨hq1, hq2⟩⟩, e'.symm.trans e⟩
    have h' : t₁ - ρ < s := by linarith [not_le.1 h]
    rw [hFG s h'] at e ⊢
    obtain ⟨h2, -⟩ := hG.injective q (xx s, yy s) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (hybd s h' (by linarith [hs.2])) e
    simp only at h2
    have hsw : t₁ + w ≤ s := not_lt.1 fun hlt => by linarith [(hcorner s h' hlt).1]
    exact ⟨(π / 2, yy s), ⟨rfl, by rw [← h2]; exact ⟨hq1, hq2⟩⟩, by rw [hfibre s hsw (by linarith)]⟩

/-- **The circle along a fibre.**  In an open set holding a band whose core does not separate it,
an embedded circle meets the middle of the band in the fibre over `π / 2` alone. -/
theorem exists_circle_through_band (hG : IsBand G) (hW : IsOpen W)
    (hGW : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ W)
    (hWc : IsPreconnected (W \ range fun s => G (s, (0 : ℝ)))) :
    ∃ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ range c ⊆ W ∧
      range c ∩ G '' {p | |p.2| ≤ 1 / 2} = G '' ({π / 2} ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
  obtain ⟨F, P, hP, hs, hd, hinj, hlow, hhigh, hFW, hmid⟩ := exists_closing_curve hG hW hGW hWc
  obtain ⟨c, hc, hcr⟩ := exists_circle_of_closing hP hs hd hinj fun s hs =>
    (hhigh s hs.1.le hs.2).trans (hlow s ⟨le_trans (by norm_num) hs.1.le, hs.2.le⟩).symm
  refine ⟨c, hc, hcr ▸ hFW.image_subset, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, q, hq, e⟩
    obtain ⟨s, hs, rfl⟩ := hcr ▸ hy
    exact hmid s hs q hq e
  · rintro _ ⟨⟨x, t⟩, ⟨rfl, ht⟩, rfl⟩
    refine ⟨hcr ▸ ?_, (π / 2, t), show |t| ≤ 1 / 2 from abs_le.2 ht, rfl⟩
    rcases le_or_gt 0 t with h | h
    · exact ⟨t, ⟨h, ht.2.trans_lt (lt_of_le_of_lt (by norm_num) hP)⟩, hlow t
        ⟨le_trans (by norm_num) h, ht.2⟩⟩
    · exact ⟨t + P, ⟨by linarith [ht.1], by linarith⟩, hhigh t ht.1 (by linarith)⟩

end FloerTheory.AbsoluteGrading

end
