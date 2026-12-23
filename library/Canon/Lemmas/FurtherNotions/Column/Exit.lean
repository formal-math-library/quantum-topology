/-
Curves that leave the side of a dent under a disc of a column.
-/
import Canon.Lemmas.FurtherNotions.Column.Dent
import Canon.Lemmas.FurtherNotions.Column.InwardPush
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.FurtherNotions.TransverseEnds.Inclusion
import Canon.Lemmas.FurtherNotions.TransverseEnds.Strict

/-!
# Curves that leave the side of a dent

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, and let `N` be a region of `W` which
in the column below the height `3/4` is the complement of the open disc times `[0, 1]`.  Two
functions support the region at the side of the dent: the square of the radius minus `1` and, at the
edge of height `0`, the height.  A curve from a point of the side along which both grow with
positive speed leaves the boundary of the region at once.  So the region can be pushed inwards near
the side.

## Main results

* `FurtherNotions.Column.IsColumn.isPushable_dent`: the region can be pushed inwards near the side of
  the dent.
* `FurtherNotions.Column.IsColumn.isEnlargement_dented`: the region with the handle agrees with the
  region without the handle near framed points on the side of the dent.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Column

open Skein TransverseEnds

/-- A function of `[0, 1]` which vanishes at `0` and has a positive derivative there is positive for
small positive times. -/
theorem eventually_pos_of_derivWithin_pos {g : ℝ → ℝ} (h0 : g 0 = 0)
    (hg : 0 < derivWithin g (Icc 0 1) 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g s := by
  have hd : HasDerivWithinAt g (derivWithin g (Icc 0 1) 0) (Icc 0 1) 0 :=
    (differentiableWithinAt_of_derivWithin_ne_zero hg.ne').hasDerivWithinAt
  have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 hd).eventually (eventually_gt_nhds hg)
  have h2 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1 \ {0}] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono _ fun s hs => ⟨⟨hs.1.le, hs.2⟩, hs.1.ne'⟩
  filter_upwards [h2 h1, self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, h0, sub_zero, sub_zero] at hs
  have hs0' : (0 : ℝ) < s := hs0
  exact (div_pos_iff_of_pos_right hs0').1 hs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A function with a nonzero derivative along a curve has a nonzero differential. -/
theorem mfderiv_ne_zero_of_curve {f : W → ℝ} {c : ℝ → W}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c 0))
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c (Icc 0 1) 0)
    (h : derivWithin (f ∘ c) (Icc 0 1) 0 ≠ 0) : mfderiv I 𝓘(ℝ, ℝ) f (c 0) ≠ 0 := by
  intro h0
  have h1 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt (0 : ℝ) hc.hasMFDerivWithinAt
  obtain ⟨L, hL, hL0⟩ : ∃ L : ℝ →L[ℝ] ℝ, HasFDerivWithinAt (f ∘ c) L (Icc 0 1) 0 ∧ L 1 = 0 :=
    ⟨_, h1.hasFDerivWithinAt, by
      show mfderiv I 𝓘(ℝ, ℝ) f (c 0) _ = 0
      rw [h0]
      rfl⟩
  exact h ((hL.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))).trans hL0)

variable {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} {N : Set W}

namespace IsColumn

/-- The square of the radius minus `1` supports the region at the side of the dent. -/
theorem isSupportFunction_radius (hΦ : IsColumn I Φ)
    (hN : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, (p.2 : ℝ) < 3 / 4 →
      (Φ p ∈ N ↔ 1 ≤ ‖p.1‖)) {p : EuclideanSpace ℝ (Fin 2) × unitInterval} (hp : ‖p.1‖ = 1)
    (ht : (p.2 : ℝ) < 3 / 4) : IsSupportFunction I N (Φ p) fun x => ‖shadow Φ x‖ ^ 2 - 1 := by
  have hinj : Injective Φ := hΦ.injective
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => ‖shadow Φ x‖ ^ 2 - 1) (Φ p) := by
    have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2 - 1 :=
      (contDiff_norm_sq ℝ).sub contDiff_const
    exact h1.contMDiff.contMDiffAt.comp (Φ p) (hΦ.contMDiffAt_shadow (mem_range_self p))
  refine ⟨hs, by rw [shadow_apply hinj, hp]; norm_num, ?_, ?_⟩
  · have hopen : IsOpen (Φ '' (univ ×ˢ {t : unitInterval | (t : ℝ) < 3 / 4})) :=
      hΦ.isOpenEmbedding.isOpenMap _
        (isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const))
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨p, ⟨mem_univ _, ht⟩, rfl⟩),
      self_mem_nhdsWithin] with x hx hxN
    obtain ⟨q, hq, rfl⟩ := hx
    have h2 := (hN q hq.2).1 hxN
    rw [shadow_apply hinj]
    nlinarith
  · -- the derivative along the radius
    set c : ℝ → W := fun s => Φ ((1 + s) • p.1, p.2) with hc
    have hc0 : c 0 = Φ p := by rw [hc]; simp
    have hcs : ContMDiff 𝓘(ℝ, ℝ) I ∞ c :=
      hΦ.contMDiff.comp (((contDiff_const.add contDiff_id).smul contDiff_const).contMDiff.prodMk
        contMDiff_const)
    rw [← hc0] at hs ⊢
    refine mfderiv_ne_zero_of_curve (hs.mdifferentiableAt (by simp))
      ((hcs 0).mdifferentiableAt (by simp)).mdifferentiableWithinAt ?_
    have h4 : (fun x => ‖shadow Φ x‖ ^ 2 - 1) ∘ c = fun s => (1 + s) ^ 2 - 1 := by
      funext s
      rw [comp_apply, shadow_apply hinj, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
    have h5 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 - 1) 2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1
    rw [h4, h5.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]
    norm_num

/-- The height supports every region at the points of height `0`. -/
theorem isSupportFunction_height (hΦ : IsColumn I Φ) (N : Set W)
    {p : EuclideanSpace ℝ (Fin 2) × unitInterval} (ht : (p.2 : ℝ) = 0) :
    IsSupportFunction I N (Φ p) (height Φ) := by
  have hinj : Injective Φ := hΦ.injective
  have hs := hΦ.contMDiffAt_height (mem_range_self p)
  refine ⟨hs, (height_apply hinj p).trans ht,
    Eventually.of_forall fun x => (invFun Φ x).2.2.1, ?_⟩
  set c : ℝ → W := fun s => Φ (p.1, projIcc 0 1 zero_le_one s) with hc
  have hc0 : c 0 = Φ p :=
    congrArg Φ (Prod.ext rfl ((projIcc_left zero_le_one).trans (Subtype.ext ht.symm)))
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c (Icc 0 1) :=
    hΦ.contMDiff.comp_contMDiffOn (contMDiffOn_const.prodMk _root_.contMDiffOn_projIcc)
  rw [← hc0] at hs ⊢
  refine mfderiv_ne_zero_of_curve (hs.mdifferentiableAt (by simp))
    ((hcs 0 (left_mem_Icc.2 zero_le_one)).mdifferentiableWithinAt (by simp)) ?_
  have h1 : EqOn (height Φ ∘ c) id (Icc 0 1) := fun s hs => by
    rw [comp_apply, height_apply hinj]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  rw [derivWithin_congr h1 (h1 (left_mem_Icc.2 zero_le_one)), derivWithin_id _ _
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]
  exact one_ne_zero

/-- **Curves leave the side of a dent at once** if every function that supports the region at their
first point grows along them with positive speed. -/
theorem eventually_notMem_regionBoundary (hΦ : IsColumn I Φ)
    (hN : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, (p.2 : ℝ) < 3 / 4 →
      (Φ p ∈ N ↔ 1 ≤ ‖p.1‖)) {p : EuclideanSpace ℝ (Fin 2) × unitInterval} (hp : ‖p.1‖ = 1)
    (ht : (p.2 : ℝ) < 3 / 4) {c : ℝ → W} (hc : ContinuousWithinAt c (Icc 0 1) 0)
    (hc0 : c 0 = Φ p) (hpos : ∀ f, IsSupportFunction I N (Φ p) f →
      0 < derivWithin (fun s => f (c s)) (Icc 0 1) 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∉ regionBoundary I N := by
  have hinj : Injective Φ := hΦ.injective
  have hf := hΦ.isSupportFunction_radius hN hp ht
  have h1 := eventually_pos_of_derivWithin_pos (by rw [hc0, hf.apply_eq]) (hpos _ hf)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono _ fun s hs => ⟨hs.1.le, hs.2⟩
  have h2 : Tendsto c (𝓝[>] 0) (𝓝 (Φ p)) := hc0 ▸ hc.mono_left hle
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < height Φ (c s) := by
    rcases eq_or_lt_of_le p.2.2.1 with h | h
    · have hg := hΦ.isSupportFunction_height N h.symm
      exact eventually_pos_of_derivWithin_pos (by rw [hc0, hg.apply_eq]) (hpos _ hg)
    · exact h2.eventually ((hΦ.contMDiffAt_height (mem_range_self p)).continuousAt.eventually
        (by rw [height_apply hinj]; exact eventually_gt_nhds h))
  have hopen : IsOpen (Φ '' (univ ×ˢ {t : unitInterval | (t : ℝ) < 3 / 4})) :=
    hΦ.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const))
  have h4 := h2.eventually (hopen.mem_nhds ⟨p, ⟨mem_univ _, ht⟩, rfl⟩)
  filter_upwards [h1, h3, h4] with s hs1 hs3 hs4
  obtain ⟨q, hq, hqs⟩ := hs4
  have hq2 : (q.2 : ℝ) < 3 / 4 := hq.2
  rw [← hqs] at hs1 hs3 ⊢
  rw [shadow_apply hinj] at hs1
  rw [height_apply hinj] at hs3
  exact (mem_diff_regionBoundary_iff.2 ⟨hΦ.apply_mem_interior hN
    (by nlinarith [norm_nonneg q.1]) hq2, hΦ.isInteriorPoint_apply ⟨hs3, by linarith⟩⟩).2

variable [T2Space W] [IsManifold I ∞ W]

/-- **A three-manifold with a dent can be pushed inwards** near the side of the dent.  In the column
below the height `3/4` the region `N` is the complement of the open disc times `[0, 1]`. -/
theorem isPushable_dent (hΦ : IsColumn I Φ)
    (hN : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, (p.2 : ℝ) < 3 / 4 →
      (Φ p ∈ N ↔ 1 ≤ ‖p.1‖)) :
    IsPushable I N (Φ '' (Metric.sphere 0 1 ×ˢ {t : unitInterval | (t : ℝ) ≤ 5 / 8})) := by
  refine ⟨⟨_, hΦ.isInwardPush_dentPush hN⟩, fun {k n m ξ b a} hK h ha => ha.velocity_ne h.2.2.1
    (fun j q hq => (h.2.2.2.2.2.2.1 j q hq).1) fun j q hq hq1 c hc hc0 hpos => ?_⟩
  have hmem : a j q ∈ Φ '' (Metric.sphere 0 1 ×ˢ {t : unitInterval | (t : ℝ) ≤ 5 / 8}) := by
    obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
    obtain ⟨s, t⟩ := q
    rcases hq1 with h1 | h1 <;> simp only at h1 <;> subst h1
    · rw [(hi t hq.2).1]
      exact hK i _ ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩
    · rw [(hi t hq.2).2]
      exact hK i' _ hq.2
  obtain ⟨p, ⟨hp, ht⟩, hpa⟩ := hmem
  have ht' : (p.2 : ℝ) ≤ 5 / 8 := ht
  rw [← hpa] at hc0 hpos
  exact hΦ.eventually_notMem_regionBoundary hN (mem_sphere_zero_iff_norm.1 hp) (by linarith)
    (hc 0 (left_mem_Icc.2 zero_le_one)).continuousWithinAt hc0 hpos

/-- **The region with the handle agrees with the outer region near the framed points.** -/
theorem isEnlargement_dented (hΦ : IsColumn I Φ) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ) :
    IsEnlargement I (outer Φ) (dented Φ) ξ where
  subset := subset_union_left
  isFramedPoints := hΦ.isFramedPoints_dented hξ hc
  exists_isOpen := by
    have hcl : IsClosed (handle Φ) :=
      (((isCompact_closedBall _ _).prod (isClosed_le continuous_const
        continuous_subtype_val).isCompact).image hΦ.contMDiff.continuous).isClosed
    refine ⟨(handle Φ)ᶜ, hcl.isOpen_compl, fun i t ht hh => ?_, ?_⟩
    · have h1 := height_lt_of_mem_lowCircle hΦ.injective (hc i t ht)
      obtain ⟨p, hp, hpx⟩ := hh
      have h2 : 3 / 4 ≤ (p.2 : ℝ) := hp.2
      rw [← hpx, height_apply hΦ.injective] at h1
      linarith
    · rw [dented, union_inter_distrib_right, inter_compl_self, union_empty]

end IsColumn

end FurtherNotions.Column
