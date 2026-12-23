/-
The trace model of two collars is regular.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.ArcUnion
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.Arcs
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.CollarModel
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.NormalForm

/-!
# Regularity of the trace model of two collars

The collars meet the boundary in their bottoms only, and each whole orbit is an arc from one
bottom to the other, so the model is regular when the intersection of the collars is dense.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.OrbitCollars.isRegular_traceModel`: regularity.
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

/-- The interior points of the half line are those of positive coordinate. -/
theorem isInteriorPoint_halfLine_iff (s : EuclideanHalfSpace 1) :
    (𝓡∂ 1).IsInteriorPoint s ↔ 0 < halfLineCoord s := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isBoundaryPoint_iff]
  simp only [extChartAt, chartAt_self_eq, mfld_simps]
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  show ¬(0 : ℝ) = halfLineCoord s ↔ _
  exact ⟨fun h => (halfLineCoord_nonneg s).lt_of_ne h, fun h e => h.ne e⟩

theorem orbitTime_eq_zero_iff {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    orbitTime u s = 0 ↔ s = 0 :=
  ⟨fun h => by rw [← orbitCoord_orbitTime hu hs, h]; simp [orbitCoord],
    fun h => by rw [h, orbitTime_zero]⟩

theorem orbitTime_pos_iff {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) : 0 < orbitTime u s ↔ 0 < s := by
  rw [(orbitTime_nonneg hu hs).lt_iff_ne, hs.lt_iff_ne, ne_comm, ne_eq,
    orbitTime_eq_zero_iff hu hs, ne_comm]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {N : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

namespace OrbitCollars

variable (D : OrbitCollars X M N)

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A point of a collar is interior when it is off the bottom. -/
theorem isInteriorPoint_low_iff (s : EuclideanHalfSpace 1) (y : M) :
    (𝓡∂ 4).IsInteriorPoint (D.low (s, y)) ↔ 0 < halfLineCoord s := by
  rw [← (D.isLocalDiffeomorph_low (s, y)).isInteriorPoint_iff (by simp)]
  show (s, y) ∈ ((𝓡∂ 1).prod (𝓡 3)).interior (EuclideanHalfSpace 1 × M) ↔ _
  rw [ModelWithCorners.interior_prod, mem_prod]
  exact ⟨fun h => (isInteriorPoint_halfLine_iff s).1 h.1, fun h =>
    ⟨(isInteriorPoint_halfLine_iff s).2 h, BoundarylessManifold.isInteriorPoint⟩⟩

variable [Nonempty M] [Nonempty N]

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A point seen from `M` off the collar of `M` is a bottom of the other. -/
theorem exists_high_eq {x : X} (hx : x ∈ D.domain) (hl : x ∉ range D.low) :
    ∃ z ∉ D.symm.core, D.high (halfLineMk 0, z) = x ∧ D.across (D.foot x) = z := by
  obtain ⟨⟨s', z⟩, ⟨-, hz⟩, rfl⟩ := hx.resolve_left hl
  obtain ⟨hy, hback, -⟩ := D.symm.across_symm hz
  have hs : halfLineCoord s' = 0 := le_antisymm (not_lt.1 fun h =>
    hl ((D.symm.mem_range_high_iff (s := s') (y := z)).2 ⟨h, hz⟩)) (halfLineCoord_nonneg s')
  refine ⟨z, hz, ?_, ?_⟩
  · rw [show halfLineMk 0 = s' from hs ▸ halfLineMk_coord s']
  · rw [(D.foot_high s' z).1]
    exact hback

/-- The whole orbit of a foot, from `0` to `1`. -/
def orbitArc (y : M) (r : ℝ) : X :=
  if r < 1 then D.low (halfLineMk (r / (1 - r)), y)
  else D.high (halfLineMk ((1 - r) / (D.ratio y * r)), D.across y)

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [Nonempty M] in
/-- An inner point of a whole orbit in the collar of `N`. -/
theorem orbitArc_eq_high {y : M} (hy : y ∉ D.core) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    D.orbitArc y r = D.high (halfLineMk ((1 - r) / (D.ratio y * r)), D.across y) := by
  rcases hr.2.lt_or_eq with h | h
  · have hs : 0 < r / (1 - r) := div_pos hr.1 (by linarith)
    obtain ⟨⟨s', z⟩, hz⟩ := (D.mem_range_high_iff (s := halfLineMk (r / (1 - r))) (y := y)).2
      ⟨by rwa [halfLineCoord_mk_of_nonneg hs.le], hy⟩
    obtain ⟨-, hzy, hu⟩ := D.eq_of_low_eq_high hz.symm
    rw [halfLineCoord_mk_of_nonneg hs.le] at hu
    rw [orbitArc, if_pos h, ← hz, hzy]
    refine congrArg (fun s => D.high (s, z)) (halfLine_ext ?_)
    have hu0 : D.ratio y ≠ 0 := fun e => by rw [e, zero_mul, zero_mul] at hu; exact zero_ne_one hu
    rw [halfLineCoord_mk_of_nonneg
      (div_nonneg (by linarith) (mul_nonneg (D.ratio_nonneg y) hr.1.le))]
    have h1 : (1 : ℝ) - r ≠ 0 := by linarith
    have h2 : r ≠ 0 := hr.1.ne'
    field_simp at hu ⊢
    linear_combination hu
  · rw [orbitArc, if_neg (by linarith)]

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [Nonempty M] in
/-- The inner points of the whole orbits are interior. -/
theorem isInteriorPoint_orbitArc {y : M} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (𝓡∂ 4).IsInteriorPoint (D.orbitArc y r) := by
  have hs : 0 < r / (1 - r) := div_pos hr.1 (by linarith [hr.2])
  rw [orbitArc, if_pos hr.2]
  exact (D.isInteriorPoint_low_iff _ _).2 (by rwa [halfLineCoord_mk_of_nonneg hs.le])

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [Nonempty N] in
/-- The coordinate of a half line smooth in a parameter. -/
theorem contMDiffWithinAt_halfLineMk {f : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ ∞ f r) (h0 : ∀ᶠ t in 𝓝[s] r, 0 ≤ f t) (hr : 0 ≤ f r) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t => halfLineMk (f t)) s r := by
  rw [contMDiffWithinAt_iff_halfLineCoord_comp]
  exact hf.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq
    (h0.mono fun t ht => halfLineCoord_mk_of_nonneg ht) (halfLineCoord_mk_of_nonneg hr)

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [Nonempty M] in
/-- A whole orbit is smooth. -/
theorem contMDiffOn_orbitArc {y : M} (hy : y ∉ D.core) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (D.orbitArc y) (Icc 0 1) := by
  intro r hr
  rcases hr.2.lt_or_eq with h | h
  · refine ((D.isLocalDiffeomorph_low.contMDiff _).comp_contMDiffWithinAt r
      ((contMDiffWithinAt_halfLineMk (f := fun t => t / (1 - t)) ?_ ?_ ?_).prodMk
        contMDiffWithinAt_const)).congr_of_eventuallyEq ?_ (if_pos h)
    · exact contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 h.ne')
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg ht.1 (by linarith [ht.2])
    · exact div_nonneg hr.1 (by linarith)
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h)] with t ht
      exact if_pos ht
  · subst h
    have hu := D.ratio_pos hy
    refine ((D.isLocalDiffeomorph_high.contMDiff _).comp_contMDiffWithinAt 1
      ((contMDiffWithinAt_halfLineMk (f := fun t => (1 - t) / (D.ratio y * t)) ?_ ?_ ?_).prodMk
        contMDiffWithinAt_const)).congr_of_eventuallyEq ?_ (if_neg (lt_irrefl _))
    · exact (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.mul contDiffAt_id)
        (mul_ne_zero hu.ne' one_ne_zero)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (by linarith [ht.2]) (mul_nonneg hu.le ht.1)
    · simp
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_gt_nhds (zero_lt_one' ℝ))] with t ht ht0
      exact D.orbitArc_eq_high hy ⟨ht0, ht.2⟩

/-- A whole orbit is immersed. -/
theorem injective_mfderivWithin_orbitArc {y : M} (hy : y ∉ D.core) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (D.orbitArc y) (Icc 0 1) r) := by
  have hd := (D.contMDiffOn_orbitArc hy r hr).mdifferentiableWithinAt (by simp)
  rcases hr.2.lt_or_eq with h | h
  · have hx : D.orbitArc y r ∈ range D.low := ⟨_, (if_pos h).symm⟩
    refine injective_mfderivWithin_of_comp (L := fun x => halfLineCoord (D.lowInv x).1)
      (r := fun t => t / (1 - t)) (c := 1 / (1 - r) ^ 2) (uniqueDiffOn_Icc zero_lt_one r hr) hd
      ?_ ?_ hr ?_ (by have := sub_pos.2 h; positivity)
    · exact (contMDiff_halfLineCoord.contMDiffAt.comp _
        (contMDiffAt_fst.comp _ (D.contMDiffAt_lowInv hx))).mdifferentiableAt (by simp)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds h)] with t ht ht1
      show halfLineCoord (D.lowInv (D.orbitArc y t)).1 = _
      rw [orbitArc, if_pos ht1, lowInv_low,
        halfLineCoord_mk_of_nonneg (div_nonneg ht.1 (by linarith))]
    · refine ((hasDerivAt_id' r).div ((hasDerivAt_id' r).const_sub 1) (by linarith)).congr_deriv ?_
      field_simp
      ring
  · subst h
    have hu := D.ratio_pos hy
    have hx : D.orbitArc y 1 ∈ range D.symm.low := ⟨_, (if_neg (lt_irrefl _)).symm⟩
    refine injective_mfderivWithin_of_comp (L := fun x => halfLineCoord (D.symm.lowInv x).1)
      (r := fun t => (1 - t) / (D.ratio y * t)) (c := -1 / D.ratio y)
      (uniqueDiffOn_Icc zero_lt_one 1 hr) hd ?_ ?_ hr ?_ (div_ne_zero (by norm_num) hu.ne')
    · exact (contMDiff_halfLineCoord.contMDiffAt.comp _
        (contMDiffAt_fst.comp _ (D.symm.contMDiffAt_lowInv hx))).mdifferentiableAt (by simp)
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_gt_nhds (zero_lt_one' ℝ))] with t ht ht0
      show halfLineCoord (D.symm.lowInv (D.orbitArc y t)).1 = _
      rw [D.orbitArc_eq_high hy ⟨ht0, ht.2⟩, show D.high = D.symm.low from rfl, lowInv_low,
        halfLineCoord_mk_of_nonneg (div_nonneg (by linarith [ht.2]) (mul_nonneg hu.le ht0.le))]
    · refine (((hasDerivAt_id' (1 : ℝ)).const_sub 1).div ((hasDerivAt_id' (1 : ℝ)).const_mul
        (D.ratio y)) (mul_ne_zero hu.ne' one_ne_zero)).congr_deriv ?_
      field_simp
      ring

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A whole orbit consists of the points of its foot. -/
theorem foot_orbitArc {y : M} (hy : y ∉ D.core) (r : ℝ) : D.foot (D.orbitArc y r) = y := by
  unfold orbitArc
  split
  · exact (D.foot_low _ y).1
  · exact (D.foot_high _ _).1.trans (D.across_symm hy).2.1

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [Nonempty M] in
/-- A whole orbit meets itself nowhere. -/
theorem injOn_orbitArc {y : M} : InjOn (D.orbitArc y) (Icc 0 1) := by
  have key : ∀ r ∈ Icc (0 : ℝ) 1, r < 1 → D.orbitArc y r ≠ D.orbitArc y 1 := fun r hr h e => by
    rw [orbitArc, if_pos h, orbitArc, if_neg (lt_irrefl _)] at e
    obtain ⟨-, h2, -⟩ := D.scale e
    simp at h2
  intro r hr r' hr' e
  rcases hr.2.lt_or_eq with h | h <;> rcases hr'.2.lt_or_eq with h' | h'
  · rw [orbitArc, if_pos h, orbitArc, if_pos h'] at e
    have h0 := congrArg (fun q => halfLineCoord (Prod.fst q)) (D.injective_low e)
    simp only [halfLineCoord_mk_of_nonneg (div_nonneg hr.1 (by linarith : (0 : ℝ) ≤ 1 - r)),
      halfLineCoord_mk_of_nonneg (div_nonneg hr'.1 (by linarith : (0 : ℝ) ≤ 1 - r'))] at h0
    rw [div_eq_div_iff (by linarith) (by linarith)] at h0
    linarith
  · exact absurd (h' ▸ e) (key r hr h)
  · exact absurd (h ▸ e.symm) (key r' hr' h')
  · rw [h, h']

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A point of a whole orbit lies on its arc. -/
theorem mem_orbitArc {x : X} (hx : x ∈ D.domain) :
    x ∈ D.orbitArc (D.foot x) '' Icc 0 1 := by
  by_cases hl : x ∈ range D.low
  · obtain ⟨⟨s, y⟩, rfl⟩ := hl
    have h0 := halfLineCoord_nonneg s
    have h1 : halfLineCoord s / (1 + halfLineCoord s) < 1 :=
      (div_lt_one (by linarith)).2 (by linarith)
    refine ⟨halfLineCoord s / (1 + halfLineCoord s), ⟨by positivity, h1.le⟩, ?_⟩
    rw [(D.foot_low s y).1, orbitArc, if_pos h1]
    refine congrArg (fun t => D.low (t, y)) (halfLine_ext ?_)
    rw [halfLineCoord_mk_of_nonneg (div_nonneg (by positivity) (by linarith))]
    field_simp
    ring
  · obtain ⟨z, -, hx', hz⟩ := D.exists_high_eq hx hl
    refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    rw [orbitArc, if_neg (lt_irrefl _), hz, sub_self, zero_div, hx']

variable [CompactSpace M] [CompactSpace N] [T2Space X]
  {eM : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  (heM : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eM univ)
  {eN : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  (heN : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eN univ)

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [CompactSpace M]
  [CompactSpace N] [T2Space X] in
/-- The starting points of a collar are not interior. -/
theorem not_isInteriorPoint_of_time {x : X} (hx : x ∈ D.domain) (h : D.orbitTimeAt x = 0) :
    ¬(𝓡∂ 4).IsInteriorPoint x := by
  by_cases hl : x ∈ range D.low
  · obtain ⟨⟨s, y⟩, rfl⟩ := hl
    rw [(D.foot_low s y).2, orbitTime_eq_zero_iff (D.ratio_nonneg y) (halfLineCoord_nonneg s)] at h
    rw [D.isInteriorPoint_low_iff]
    exact h.not_gt
  · obtain ⟨z, hz, rfl, -⟩ := D.exists_high_eq hx hl
    exact fun hi => lt_irrefl (0 : ℝ)
      (lt_of_lt_of_eq ((D.symm.isInteriorPoint_low_iff _ _).1 hi)
        (halfLineCoord_mk_of_nonneg le_rfl))

/-- **The trace model of two collars with a dense intersection is regular.** -/
theorem isRegular_traceModel (hdense : Dense (range D.low ∩ range D.high)) :
    (D.traceModel heM heN).IsRegular where
  lower_end _ hx h := D.not_isInteriorPoint_of_time hx h
  upper_end _ hx h := D.symm.not_isInteriorPoint_of_time hx h
  interior_of_time x hx _ h0 h1 := by
    by_cases hl : x ∈ range D.low
    · obtain ⟨⟨s, y⟩, rfl⟩ := hl
      replace h0 : 0 < D.orbitTimeAt (D.low (s, y)) := h0
      rw [(D.foot_low s y).2, orbitTime_pos_iff (D.ratio_nonneg y) (halfLineCoord_nonneg s)] at h0
      exact (D.isInteriorPoint_low_iff _ _).2 h0
    · obtain ⟨z, hz, rfl, -⟩ := D.exists_high_eq hx hl
      refine absurd h1 (le_of_eq ?_).not_gt
      show orbitLength (D.ratio (D.foot _)) = D.orbitTimeAt _
      rw [(D.foot_high _ z).1, (D.foot_high _ z).2, halfLineCoord_mk_of_nonneg le_rfl,
        orbitTime_zero, sub_zero, show D.ratio (D.symm.across z) = D.symm.ratio z from
          (D.symm.across_symm hz).2.2]
  thin := by
    have hsub : range D.low ∩ range D.high ⊆
        (D.traceModel heM heN).lower.domain ∩ (D.traceModel heM heN).upper.domain :=
      inter_subset_inter subset_union_left subset_union_left
    rw [interior_compl, (hdense.mono hsub).closure_eq, compl_univ]
  upper_only x hx t ht hm := by
    obtain ⟨⟨s', z⟩, rfl⟩ : x ∈ range D.high := (hx.1.resolve_right fun ⟨q, _, hq⟩ =>
      hx.2 (Or.inl ⟨q, hq⟩))
    have hz : z ∈ D.symm.core := by_contra fun hz =>
      hx.2 (Or.inr ⟨(s', z), ⟨mem_univ _, hz⟩, rfl⟩)
    replace hm : D.symm.orbitPointAt t (D.symm.foot (D.high (s', z))) ∈ D.domain := hm
    rw [show D.symm.foot (D.high (s', z)) = z from (D.symm.foot_low s' z).1, orbitPointAt,
      if_pos fun h => absurd (D.symm.ratio_eq_zero.2 hz) h.ne'] at hm
    rcases hm with hm | ⟨⟨s, z'⟩, ⟨-, hz'⟩, h⟩
    · exact ((D.symm.mem_range_high_iff).1 hm).2 hz
    · exact hz' ((congrArg Prod.snd (D.injective_high h)) ▸ hz)
  lines F hF := by
    classical
    have hcpt : IsCompact (⋃ y ∈ F, D.orbitArc y '' Icc 0 1) :=
      F.finite_toSet.isCompact_biUnion fun y hy =>
        isCompact_Icc.image_of_continuousOn (D.contMDiffOn_orbitArc (hF y hy)).continuousOn
    have hc : D.centre ∉ ⋃ y ∈ F, D.orbitArc y '' Icc 0 1 := by
      simp only [mem_iUnion, mem_image, not_exists, not_and]
      intro y _ r _ e
      unfold orbitArc at e
      split at e
      · exact D.centre_notMem.1 ⟨_, e⟩
      · exact D.centre_notMem.2 ⟨_, e⟩
    obtain ⟨T, hT, hTi, hT0, hTO⟩ :=
      exists_centredChart D.isInterior_centre hcpt.isClosed.isOpen_compl hc
    let a : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    have ha : a ≠ 0 := fun h => by simpa [a] using congrArg (fun v => ‖v‖) h
    let γ : Option ↥F → ℝ → X := fun i =>
      i.elim (fun r => T (r • a)) fun y => D.orbitArc y
    have hγ0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (T ∘ fun r : ℝ => r • a) :=
      hT.contMDiff.comp (contMDiff_iff_contDiff.2 (by fun_prop))
    refine ⟨⋃ i, γ i '' Icc 0 1, isEmbeddedOneManifold_range γ ?_ ?_ ?_ ?_,
      mem_iUnion.2 ⟨none, 0, left_mem_Icc.2 zero_le_one, by
        show T ((0 : ℝ) • a) = _
        rw [zero_smul, hT0]
        rfl⟩,
      fun x hx hxF => mem_iUnion.2 ⟨some ⟨_, hxF⟩, D.mem_orbitArc hx⟩⟩
    · rintro (_ | y)
      · exact hγ0.contMDiffOn
      · exact D.contMDiffOn_orbitArc (hF _ y.2)
    · rintro (_ | y) r hr
      · have hd : HasFDerivAt (fun u : ℝ => u • a) ((ContinuousLinearMap.id ℝ ℝ).smulRight a) r :=
          (hasFDerivAt_id r).smul_const a
        show Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (T ∘ fun u : ℝ => u • a) (Icc 0 1) r)
        rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
          (uniqueDiffOn_Icc zero_lt_one r hr)) (hγ0.mdifferentiableAt (by simp)),
          ((hT.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp r
            hd.hasMFDerivAt).mfderiv]
        exact ((hT _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (f := fun u : ℝ => u • a) (smul_left_injective ℝ ha)
      · exact D.injective_mfderivWithin_orbitArc (hF _ y.2) hr
    · rintro (_ | y) r hr
      · exact ((hT _).contMDiffAt.mdifferentiableAt
          (by simp)).isInteriorPoint_of_surjective_mfderiv
          ((hT _).mfderivToContinuousLinearEquiv (by simp)).surjective
          BoundarylessManifold.isInteriorPoint
      · exact D.isInteriorPoint_orbitArc hr
    · rintro (_ | y) (_ | y') r hr r' hr' e
      · exact ⟨rfl, smul_left_injective ℝ ha (hTi e)⟩
      · exact (hTO ⟨r • a, rfl⟩ (mem_iUnion₂.2 ⟨y'.1, y'.2, r', hr', e.symm⟩)).elim
      · exact (hTO ⟨r' • a, rfl⟩ (mem_iUnion₂.2 ⟨y.1, y.2, r, hr, e⟩)).elim
      · have hyy : (y : M) = y' := by
          rw [← D.foot_orbitArc (hF _ y.2) r, ← D.foot_orbitArc (hF _ y'.2) r']
          exact congrArg D.foot e
        obtain rfl := Subtype.ext hyy
        exact ⟨rfl, D.injOn_orbitArc hr hr' e⟩

end OrbitCollars

end FloerTheory.NegativeDefinite.SpinC

end
