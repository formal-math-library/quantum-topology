/-
The collar of a planar handlebody next to its banded points.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.TipChart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation

/-!
# The collar next to the banded points

A banded point of a planar handlebody is the end of a strip of the graph.  Next to it the surface
lies on one side of this end only, so that the level collar over the banded point runs in the strip.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_interval_eq`: every end of the graph is a
  banded point.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_collar_mem_strip`: the collar over the
  middle part of a banded point lies in the strip.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter FurtherTheory.ColouredRelExists

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A function with a derivative other than zero which vanishes on the imaginary axis and is
positive on its left is not positive on its right. -/
theorem eventually_re_neg {f : ℂ → ℝ} {f' : ℂ →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' 0)
    (hne : f' ≠ 0) (h0 : ∀ᶠ z in 𝓝 (0 : ℂ), z.re = 0 → f z = 0)
    (hpos : ∀ᶠ z in 𝓝 (0 : ℂ), z.re < 0 → 0 < f z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), 0 < f z → z.re < 0 := by
  have hI : f' Complex.I = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => f (t * Complex.I)) (f' Complex.I) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
      have h3 := hf.hasFDerivAt
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) * Complex.I by simp] at h3
      exact h3.comp_hasDerivAt (0 : ℝ) h2
    have h2 : (fun t : ℝ => f (t * Complex.I)) =ᶠ[𝓝 0] fun _ => 0 := by
      have h3 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
        have h4 : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
        simpa using h4.tendsto 0
      filter_upwards [h3.eventually h0] with t ht using ht (by simp)
    exact h1.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h2)
  have hre : ∀ z : ℂ, f' z = z.re * f' 1 := fun z => by
    have h1 : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, hI, smul_zero, add_zero, smul_eq_mul]
  have h1 : f' 1 ≠ 0 := fun h => hne (ContinuousLinearMap.ext fun z => by
    rw [hre, h, mul_zero]
    rfl)
  have hest : ∀ᶠ z in 𝓝 (0 : ℂ), |f z - z.re * f' 1| ≤ |f' 1| / 2 * |z.re| := by
    have h2 := hf.isLittleO.def (half_pos (abs_pos.2 h1))
    have h3 : Tendsto (fun z : ℂ => (z, (z.im : ℂ) * Complex.I)) (𝓝 0) (𝓝 (0, 0)) := by
      have h4 : Continuous fun z : ℂ => (z, (z.im : ℂ) * Complex.I) := by fun_prop
      simpa using h4.tendsto 0
    have h5 : Tendsto (fun z : ℂ => (z.im : ℂ) * Complex.I) (𝓝 0) (𝓝 0) :=
      (continuous_snd.tendsto _).comp h3
    filter_upwards [h3.eventually h2, h5.eventually h0] with z hz hz0
    have h6 : z - z.im * Complex.I = (z.re : ℂ) := sub_eq_iff_eq_add.2 (Complex.re_add_im z).symm
    rw [hz0 (by simp), sub_zero, h6, hre, Complex.ofReal_re, Complex.norm_real] at hz
    exact hz
  have hneg : f' 1 < 0 := by
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨h3, h4⟩, ht : t < 0⟩ :=
      (((h2.eventually hest).and (h2.eventually hpos)).and self_mem_nhdsWithin).exists
    have h5 := h4 (by simpa using ht)
    rw [Complex.ofReal_re, abs_of_neg ht, abs_le] at h3
    by_contra h
    rw [abs_of_nonneg (not_lt.1 h)] at h3
    have h6 : 0 < f' 1 := lt_of_le_of_ne (not_lt.1 h) h1.symm
    nlinarith [h3.2]
  filter_upwards [hest] with z hz hfz
  by_contra h
  rw [abs_of_neg hneg, abs_of_nonneg (not_lt.1 h), abs_le] at hz
  nlinarith [hz.2, mul_nonneg (not_lt.1 h) (neg_nonneg.2 hneg.le)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {S E : ExtendedSurface}
  {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

/-- **Every end of the graph is a banded point** of the colour of its vertex. -/
theorem IsFlatPresentation.exists_interval_eq (hκ : IsFlatPresentation G o point P H κ)
    {h : Fin nE × Bool} (hh : h ∈ G.pointEnds) :
    ∃ i, point (G.ends h.1 h.2) = P.colour i ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) =
        (G.strip h.1 (if h.2 then 1 else 0, ε * t), 0) := by
  obtain ⟨i, hi⟩ := hκ.points h hh
  obtain ⟨h', -, hc, ε, hε, heq⟩ := hκ.ends i
  have hb : ∀ b : Bool, ((if b then 1 else 0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    simp
  have h1 := heq 0 (by simp)
  rw [hi, mul_zero] at h1
  obtain ⟨h2, h3⟩ := G.strip_injective _ _ _ (hb _) _ (hb _) (Prod.mk.inj h1).1
  obtain rfl : h = h' := Prod.ext h2 (by
    have h4 := (Prod.mk.inj h3).1
    cases hx : h.2 <;> cases hy : h'.2 <;> simp_all)
  exact ⟨i, hc, ε, hε, heq⟩

/-- **Next to an end of the graph the surface of the handlebody lies in the strip.** -/
theorem IsFlatPresentation.eventually_mem_strip [T2Space F]
    (hκ : IsFlatPresentation G o point P H κ) {h : Fin nE × Bool} (hh : h ∈ G.pointEnds) {y₀ : ℝ}
    (hy : y₀ ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ x in 𝓝 (G.strip h.1 (if h.2 then 1 else 0, y₀)), ∀ y, κ y = (x, 0) →
      (𝓡∂ (2 + 1)).IsInteriorPoint y → x ∈ G.strip h.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
  obtain ⟨ρ, hρ, hr, -, h0⟩ := hκ.range_eq
  have hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) := fun y => by
    obtain ⟨A, hA, -⟩ := hκ.preserves y
    rw [show (⇑(mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y)) = A from
      funext fun v => (hA v).symm]
    exact A.bijective
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hbij hρ hr h0
  obtain ⟨i, -, ε, hε, hi⟩ := hκ.exists_interval_eq hh
  have hsign : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ∀ {y}, y ∈ Icc (-1 : ℝ) 1 → ε * y ∈ Icc (-1 : ℝ) 1 := by
    rintro _ (rfl | rfl) y hy
    exacts [by simpa using hy, ⟨by linarith [hy.2], by linarith [hy.1]⟩]
  have hend : ∀ y ∈ Icc (-1 : ℝ) 1, ρ (G.strip h.1 (if h.2 then 1 else 0, y)) = 0 := fun y hy => by
    have h1 := hsign hε hy
    have h2 := hi _ h1
    rw [← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul] at h2
    have hb : H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i (ε * y)) ∈
        (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := by
      rw [H.toBordismB.boundary_eq]
      exact Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    have h3 := mt (hint _).2 ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb)
    have h4 := hr.subset (mem_range_self (H.toBordismB.outCollar
      (Manifold.halfLineMk 0, P.interval i (ε * y))))
    rw [mem_ofPred_eq, h2] at h4
    rw [h2] at h3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, not_lt] at h3 h4
    exact le_antisymm h3 h4
  have hin : ∀ x ∈ G.strip h.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1), 0 < ρ x := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
    obtain ⟨y, hy, hyb⟩ := hκ.inside (G.strip h.1 q) (Or.inr (mem_iUnion.2 ⟨h.1, q, hq', rfl⟩))
    have h1 : (𝓡∂ (2 + 1)).IsInteriorPoint y := by
      by_contra h1
      obtain ⟨j, t, ht, rfl⟩ := hyb
        ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 h1)
      obtain ⟨h', -, -, ε', hε', heq⟩ := hκ.ends j
      rw [heq t ht] at hy
      obtain ⟨-, rfl⟩ := G.strip_injective _ _ _ ⟨by split_ifs <;> simp, hsign hε' ht⟩ q hq'
        (Prod.mk.inj hy).1
      have h2 := hq.1
      split_ifs at h2 <;> simp at h2
    simpa [hy] using (hint y).1 h1
  obtain ⟨c, hc, hc', hc0, hcx, hct⟩ := exists_tipChart G h.1 h.2 hy
  have hx : G.strip h.1 (if h.2 then 1 else 0, y₀) ∈ c.source := hcx ▸ c.map_target hc0
  have hcx' : c (G.strip h.1 (if h.2 then 1 else 0, y₀)) = 0 := by rw [← hcx, c.right_inv hc0]
  have hf : ContDiffAt ℝ ∞ (ρ ∘ c.symm) 0 :=
    (hρ.contMDiffAt.comp 0 (hc'.contMDiffAt (c.open_target.mem_nhds hc0))).contDiffAt
  have hcomp : ρ =ᶠ[𝓝 (G.strip h.1 (if h.2 then 1 else 0, y₀))] (ρ ∘ c.symm) ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with x hx
    simp [c.left_inv hx]
  have hne : fderiv ℝ (ρ ∘ c.symm) 0 ≠ 0 := fun h1 => by
    refine h0 _ (hend y₀ (Ioo_subset_Icc_self hy)).le ?_
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (ρ ∘ c.symm)
        (c (G.strip h.1 (if h.2 then 1 else 0, y₀))) (0 : ℂ →L[ℝ] ℝ) := by
      rw [hcx', ← h1]
      exact (hf.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have h3 := (h2.comp _ ((hc.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)).hasMFDerivAt).congr_of_eventuallyEq hcomp
    exact h3.mfderiv.trans (ContinuousLinearMap.zero_comp _)
  have key := eventually_re_neg (hf.hasStrictFDerivAt (by simp)) hne
    (by
      filter_upwards [c.open_target.mem_nhds hc0] with z hz hz0
      obtain ⟨h1, h2⟩ := (hct z hz).2.2 hz0.le
      rw [comp_apply, h2, hz0, neg_zero, endCoord_zero]
      exact hend _ h1.2)
    (by
      filter_upwards [c.open_target.mem_nhds hc0] with z hz hz0
      exact hin _ ((hct z hz).1.2 hz0))
  filter_upwards [c.open_source.mem_nhds hx,
    (c.continuousAt hx).eventually (hcx'.symm ▸ key)] with x hxs hx y hy hyi
  rw [comp_apply, c.left_inv hxs] at hx
  have h1 := (hint y).1 hyi
  rw [hy] at h1
  rw [← c.left_inv hxs]
  exact (hct _ (c.map_source hxs)).1.2 (hx (by simpa using h1))

/-- **The collar over the middle part of a banded point lies in the strip** which ends there. -/
theorem IsFlatPresentation.exists_collar_mem_strip [T2Space F]
    (hκ : IsFlatPresentation G o point P H κ) {h : Fin nE × Bool} (hh : h ∈ G.pointEnds)
    {i : Fin P.count} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hi : ∀ t ∈ Icc (-1 : ℝ) 1, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) =
      (G.strip h.1 (if h.2 then 1 else 0, ε * t), 0)) {t₀ : ℝ} (ht₀ : t₀ < 1) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ∀ t ∈ Icc (-t₀) t₀,
      κ (H.toBordismB.outCollar (Manifold.halfLineMk r, P.interval i t)) ∈
        (G.strip h.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) ×ˢ {0} := by
  obtain ⟨δ, hδ, hlevel⟩ := hκ.level
  have hc : Continuous fun q : EuclideanHalfSpace 1 × S.surface.carrier =>
      (κ (H.toBordismB.outCollar q)).1 := continuous_fst.comp
    (hκ.contMDiff.continuous.comp H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous)
  have key := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (K := Icc (-t₀) t₀) (P := fun r t => 0 < r →
      (κ (H.toBordismB.outCollar (Manifold.halfLineMk r, P.interval i t))).1 ∈
        G.strip h.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) fun t ht => ?_
  · obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1 key
    refine ⟨min δ δ', lt_min hδ hδ', fun r hr t ht => ⟨hball ?_ t ht hr.1, ?_⟩⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_le (min_le_right _ _)
    · exact hlevel i r ⟨hr.1.le, hr.2.trans_le (min_le_left _ _)⟩ t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hεt : ε * t ∈ Ioo (-1 : ℝ) 1 := by
    rcases hε with rfl | rfl
    exacts [by simpa using ht1, ⟨by linarith [ht1.2], by linarith [ht1.1]⟩]
  have h1 : ContinuousAt (fun q : ℝ × ℝ =>
      (κ (H.toBordismB.outCollar (Manifold.halfLineMk q.1, P.interval i q.2))).1) (0, t) := by
    refine hc.continuousAt.comp (Manifold.continuous_halfLineMk.continuousAt.fst''.prodMk ?_)
    exact ((P.contMDiffOn_interval i).continuousOn.continuousAt
      (Icc_mem_nhds ht1.1 ht1.2)).comp continuousAt_snd
  have h2 := hκ.eventually_mem_strip hh hεt
  have h3 := hi t (Ioo_subset_Icc_self ht1)
  have h4 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t), q.1 < δ ∧ q.2 ∈ Icc (-1 : ℝ) 1 :=
    (continuousAt_fst.eventually_lt continuousAt_const hδ).and
      (continuousAt_snd.eventually (Icc_mem_nhds ht1.1 ht1.2))
  rw [← (Prod.mk.inj h3).1] at h2
  filter_upwards [h1.eventually h2, h4] with q hq hq' hpos
  refine hq _ (Prod.ext rfl (hlevel i _ ⟨hpos.le, hq'.1⟩ _ hq'.2)) ?_
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  rcases H.toBordismB.boundary_eq.subset hb with hb | ⟨p, hp, hpq⟩
  · exact H.toBordismB.outCollar_notMem_image_inCollar _ _ hb
  · have h5 := (congrArg (Manifold.halfLineCoord ∘ Prod.fst)
      (H.toBordismB.injective_outCollar hpq)).symm.trans hp
    rw [comp_apply, Manifold.halfLineCoord_mk_of_nonneg hpos.le] at h5
    exact hpos.ne' h5

end FurtherTheorems.GraphLikeBasis
