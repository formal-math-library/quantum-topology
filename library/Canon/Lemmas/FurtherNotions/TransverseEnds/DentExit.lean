/-
Curves that leave the side of a dent under a disc.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.DentPush

/-!
# Curves that leave the side of a dent

Let `N` be a region of the thickened surface `F × [0, 1]` which below the height `3/4` is the
complement of the open disc `D (unit disc)` times `[0, 1]`.  Below this height two functions support
the region at the side `D (unit circle) × [0, 3/4)` of the dent: the square of the radius minus `1`,
and, at the edge of height `0`, the height.  A curve from a point of the side along which both grow
with positive speed leaves the boundary of the region at once.

## Main results

* `FurtherNotions.TransverseEnds.eventually_pos_of_derivWithin_pos`: a function with positive speed is
  positive for small positive times.
* `FurtherNotions.TransverseEnds.eventually_notMem_regionBoundary_dent`: a curve along which every
  supporting function grows with positive speed leaves the boundary of the region at once.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein Skein.CocorePush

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

/-- A function with a nonzero derivative along a curve has a nonzero differential. -/
theorem mfderiv_ne_zero_of_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {f : W → ℝ} {c : ℝ → W} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c 0))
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

variable {F : Type*} {D : EuclideanSpace ℝ (Fin 2) → F} {E' H' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace F]
  [ChartedSpace H' F] [IsManifold J ∞ F] {N : Set (F × unitInterval)}

/-- The square of the radius minus `1`, as a function on the thickened surface. -/
def radiusExcess (D : EuclideanSpace ℝ (Fin 2) → F) (x : F × unitInterval) : ℝ :=
  ‖invFun D x.1‖ ^ 2 - 1

/-- The square of the radius minus `1` supports the region at the side of the dent. -/
theorem isSupportFunction_radiusExcess (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hN : ∀ x : F × unitInterval, (x.2 : ℝ) < 3 / 4 → (x ∈ N ↔ x ∈ Dent.outer D))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {t : unitInterval} (ht : (t : ℝ) < 3 / 4) :
    IsSupportFunction (J.prod (𝓡∂ 1)) N (D u, t) (radiusExcess D) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hopen := (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range
  have hval : ∀ v s, radiusExcess D (D v, s) = ‖v‖ ^ 2 - 1 := fun v s => by
    rw [radiusExcess, leftInverse_invFun hinj v]
  have hs : ContMDiffAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (radiusExcess D) (D u, t) := by
    have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2 - 1 :=
      (contDiff_norm_sq ℝ).sub contDiff_const
    exact h1.contMDiff.contMDiffAt.comp (D u, t)
      ((contMDiffAt_invFun_of_isSmoothEmbedding hJ hD (D u) (mem_range_self u)).comp (D u, t)
        contMDiffAt_fst)
  refine ⟨hs, by rw [hval, hu]; norm_num, ?_, ?_⟩
  · have h1 : ∀ᶠ x in 𝓝[N] ((D u, t) : F × unitInterval), x.1 ∈ range D ∧ (x.2 : ℝ) < 3 / 4 :=
      nhdsWithin_le_nhds (((hopen.preimage continuous_fst).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).mem_nhds
          ⟨mem_range_self u, ht⟩)
    filter_upwards [h1, self_mem_nhdsWithin] with x hx hxN
    obtain ⟨⟨v, hv⟩, hx2⟩ := hx
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    have h2 : D v ∉ D '' Metric.ball 0 1 := hv ▸ ((hN x hx2).1 hxN).1
    rw [Dent.notMem_image_ball_iff hinj] at h2
    rw [hx', hval]
    nlinarith
  · -- the derivative along the radius
    set c : ℝ → F × unitInterval := fun s => (D ((1 + s) • u), t) with hc
    have hc0 : c 0 = (D u, t) := by rw [hc]; simp
    have hcs : ContMDiff 𝓘(ℝ, ℝ) (J.prod (𝓡∂ 1)) ∞ c :=
      (hD.contMDiff.comp ((contDiff_const.add contDiff_id).smul contDiff_const).contMDiff).prodMk
        contMDiff_const
    rw [← hc0] at hs ⊢
    refine mfderiv_ne_zero_of_curve (hs.mdifferentiableAt (by simp))
      ((hcs 0).mdifferentiableAt (by simp)).mdifferentiableWithinAt ?_
    have h4 : radiusExcess D ∘ c = fun s => (1 + s) ^ 2 - 1 := by
      funext s
      rw [comp_apply, hval, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    have h5 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 - 1) 2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1
    rw [h4, h5.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]
    norm_num

omit [IsManifold J ∞ F] in
/-- The height supports every region at the points of height `0`. -/
theorem isSupportFunction_height (N : Set (F × unitInterval)) (y : F) {t : unitInterval}
    (ht : (t : ℝ) = 0) :
    IsSupportFunction (J.prod (𝓡∂ 1)) N (y, t) fun x => (x.2 : ℝ) := by
  have hs : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun x : F × unitInterval => (x.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  refine ⟨hs _, ht, Eventually.of_forall fun x => x.2.2.1, ?_⟩
  set c : ℝ → F × unitInterval := fun s => (y, projIcc 0 1 zero_le_one s) with hc
  have hc0 : c 0 = (y, t) :=
    Prod.ext rfl ((projIcc_left zero_le_one).trans (Subtype.ext ht.symm))
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) (J.prod (𝓡∂ 1)) ∞ c (Icc 0 1) :=
    contMDiffOn_const.prodMk contMDiffOn_projIcc
  rw [← hc0]
  refine mfderiv_ne_zero_of_curve ((hs _).mdifferentiableAt (by simp))
    ((hcs 0 (left_mem_Icc.2 zero_le_one)).mdifferentiableWithinAt (by simp)) ?_
  have h1 : EqOn ((fun x : F × unitInterval => (x.2 : ℝ)) ∘ c) id (Icc 0 1) := fun s hs =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  rw [derivWithin_congr h1 (h1 (left_mem_Icc.2 zero_le_one)), derivWithin_id _ _
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]
  exact one_ne_zero

/-- **Curves leave the side of a dent at once** if every function that supports the region at their
first point grows along them with positive speed. -/
theorem eventually_notMem_regionBoundary_dent [T2Space F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hN : ∀ x : F × unitInterval, (x.2 : ℝ) < 3 / 4 → (x ∈ N ↔ x ∈ Dent.outer D))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {t : unitInterval} (ht : (t : ℝ) < 3 / 4)
    {c : ℝ → F × unitInterval} (hc : ContinuousWithinAt c (Icc 0 1) 0) (hc0 : c 0 = (D u, t))
    (hpos : ∀ f, IsSupportFunction (J.prod (𝓡∂ 1)) N (D u, t) f →
      0 < derivWithin (fun s => f (c s)) (Icc 0 1) 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∉ regionBoundary (J.prod (𝓡∂ 1)) N := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hopen := (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range
  have hf := isSupportFunction_radiusExcess hJ hD hN hu ht
  have h1 := eventually_pos_of_derivWithin_pos (by rw [hc0, hf.apply_eq]) (hpos _ hf)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono _ fun s hs => ⟨hs.1.le, hs.2⟩
  have h2 : Tendsto c (𝓝[>] 0) (𝓝 (D u, t)) := hc0 ▸ hc.mono_left hle
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ((c s).2 : ℝ) := by
    rcases eq_or_lt_of_le t.2.1 with h | h
    · have hg := isSupportFunction_height (J := J) N (D u) h.symm
      exact eventually_pos_of_derivWithin_pos (by rw [hc0, hg.apply_eq]) (hpos _ hg)
    · exact h2.eventually ((isOpen_lt continuous_const
        (continuous_subtype_val.comp continuous_snd)).mem_nhds h)
  have h4 := h2.eventually (((hopen.preimage continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).mem_nhds
      (show ((D u, t) : F × unitInterval) ∈ Prod.fst ⁻¹' range D ∩
        {x : F × unitInterval | (x.2 : ℝ) < 3 / 4} from ⟨mem_range_self u, ht⟩))
  filter_upwards [h1, h3, h4] with s hs1 hs3 hs4
  obtain ⟨⟨v, hv⟩, hs2⟩ := hs4
  have hv1 : v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun h => by
    have h5 : ‖invFun D (c s).1‖ ^ 2 - 1 = ‖v‖ ^ 2 - 1 := by
      rw [← hv, leftInverse_invFun hinj v]
    have h6 := mem_closedBall_zero_iff.1 h
    have h7 : 0 < ‖v‖ ^ 2 - 1 := h5 ▸ hs1
    nlinarith [norm_nonneg v]
  have hv2 : (c s).1 ∉ D '' Metric.closedBall 0 1 := by rwa [← hv, hinj.mem_set_image]
  have hs2' : ((c s).2 : ℝ) < 3 / 4 := hs2
  exact (mem_diff_regionBoundary_iff.2 ⟨mem_interior_of_notMem_closedBall hD.contMDiff.continuous
    hN hv2 hs2', (isInteriorPoint_thickened_iff _).2
      ⟨hv ▸ isInteriorPoint_plane hJ hD v, hs3, by linarith⟩⟩).2

end FurtherNotions.TransverseEnds
