/-
Two collars whose lines are the orbits of one field with one zero.
-/
import Canon.Lemmas.DefectTQFT.Manifold.HalfLineRate
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.OrbitTime
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# Collars along the orbits

Two collars of the ends `M`, `N` of a four-manifold cover it but for one point, and where they
meet they have the same lines, `s s'` being constant along a line.  The reciprocal `u` of this
constant extends by zero over the core, the feet of the lines of `M` that do not meet the other
collar, as a continuous function.  So every point of an orbit has a foot and a time.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.OrbitCollars`: such collars.
* `OrbitCollars.foot`, `OrbitCollars.orbitTimeAt`, `OrbitCollars.orbitPointAt`: foot, time, point.
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (N : Type)
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Collars of two ends that cover all but one point and have the same lines where they meet. -/
structure OrbitCollars where
  /-- The collar of `M`. -/
  low : EuclideanHalfSpace 1 × M → X
  /-- The collar of `N`. -/
  high : EuclideanHalfSpace 1 × N → X
  isLocalDiffeomorph_low : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ low
  injective_low : Injective low
  isLocalDiffeomorph_high : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ high
  injective_high : Injective high
  /-- The missing point. -/
  centre : X
  isInterior_centre : (𝓡∂ 4).IsInteriorPoint centre
  centre_notMem : centre ∉ range low ∧ centre ∉ range high
  mem_or : ∀ x ≠ centre, x ∈ range low ∨ x ∈ range high
  scale : ∀ {s : EuclideanHalfSpace 1} {y : M} {s' : EuclideanHalfSpace 1} {z : N},
    low (s, y) = high (s', z) → 0 < halfLineCoord s ∧ 0 < halfLineCoord s' ∧ ∀ r : ℝ, 0 < r →
      low (halfLineMk (halfLineCoord s * r), y) = high (halfLineMk (halfLineCoord s' / r), z)

variable {X M N}

namespace OrbitCollars

variable (D : OrbitCollars X M N)

/-- The roles of the ends exchanged. -/
def symm : OrbitCollars X N M where
  low := D.high
  high := D.low
  isLocalDiffeomorph_low := D.isLocalDiffeomorph_high
  injective_low := D.injective_high
  isLocalDiffeomorph_high := D.isLocalDiffeomorph_low
  injective_high := D.injective_low
  centre := D.centre
  isInterior_centre := D.isInterior_centre
  centre_notMem := D.centre_notMem.symm
  mem_or x hx := (D.mem_or x hx).symm
  scale h := by
    obtain ⟨h1, h2, h3⟩ := D.scale h.symm
    refine ⟨h2, h1, fun r hr => ?_⟩
    have := (h3 r⁻¹ (inv_pos.2 hr)).symm
    simpa [div_eq_mul_inv] using this

/-- The open orbits from `M` form an open set. -/
theorem isOpen_range_low : IsOpen (range D.low) := D.isLocalDiffeomorph_low.isOpen_range

/-- The open orbits to `N` form an open set. -/
theorem isOpen_range_high : IsOpen (range D.high) := D.isLocalDiffeomorph_high.isOpen_range

/-- The feet whose lines do not meet the other collar. -/
def core : Set M := {y | D.low (halfLineMk 1, y) ∉ range D.high}

/-- The core is closed. -/
theorem isClosed_core : IsClosed D.core :=
  D.isOpen_range_high.isClosed_compl.preimage (D.isLocalDiffeomorph_low.contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id))

section Coordinates

variable [Nonempty M]

/-- The coordinates of a point in the collar of `M`. -/
def lowInv : X → EuclideanHalfSpace 1 × M := invFun D.low

/-- The coordinates of a point in the collar of `M` are its coordinates. -/
theorem lowInv_low (q : EuclideanHalfSpace 1 × M) : D.lowInv (D.low q) = q :=
  leftInverse_invFun D.injective_low q

/-- The coordinates in the collar of `M` are smooth. -/
theorem contMDiffAt_lowInv [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ M] {x : X}
    (hx : x ∈ range D.low) :
    ContMDiffAt (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡 3)) ∞ D.lowInv x :=
  (Manifold.contMDiffOn_invFun_of_isOpenEmbedding
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      D.isLocalDiffeomorph_low.contMDiff.continuous D.injective_low
      D.isLocalDiffeomorph_low.isLocalHomeomorph.isOpenMap)
    D.isLocalDiffeomorph_low.contMDiff
    fun p => ((D.isLocalDiffeomorph_low p).mfderivToContinuousLinearEquiv (by simp)).bijective
    ).contMDiffAt
      (D.isOpen_range_low.mem_nhds hx)

end Coordinates

/-- Where the collars meet, in the coordinates of `M`. -/
theorem mem_range_high_iff {s : EuclideanHalfSpace 1} {y : M} :
    D.low (s, y) ∈ range D.high ↔ 0 < halfLineCoord s ∧ y ∉ D.core := by
  constructor
  · rintro ⟨⟨s', z⟩, h⟩
    obtain ⟨hs, -, h3⟩ := D.scale h.symm
    have h1 := h3 _ (inv_pos.2 hs)
    rw [mul_inv_cancel₀ hs.ne'] at h1
    exact ⟨hs, fun hy => hy ⟨_, h1.symm⟩⟩
  · rintro ⟨hs, hy⟩
    obtain ⟨⟨s₀, z⟩, h⟩ := not_not.1 hy
    obtain ⟨-, -, h3⟩ := D.scale h.symm
    have h1 := h3 _ hs
    rw [halfLineCoord_mk_of_nonneg zero_le_one, one_mul, halfLineMk_coord] at h1
    exact ⟨_, h1.symm⟩

variable [Nonempty M] [Nonempty N]

/-- The crossing from `M` to `N`. -/
def across (y : M) : N := (D.symm.lowInv (D.low (halfLineMk 1, y))).2

open Classical in
/-- The reciprocal of the product of the two coordinates on a line, zero on the core. -/
def ratio (y : M) : ℝ :=
  if y ∈ D.core then 0 else (halfLineCoord (D.symm.lowInv (D.low (halfLineMk 1, y))).1)⁻¹

omit [Nonempty M] in
/-- The coordinates in both collars of a point of both. -/
theorem eq_of_low_eq_high {s : EuclideanHalfSpace 1} {y : M} {s' : EuclideanHalfSpace 1} {z : N}
    (h : D.low (s, y) = D.high (s', z)) : y ∉ D.core ∧ D.across y = z ∧
      D.ratio y * halfLineCoord s * halfLineCoord s' = 1 := by
  obtain ⟨hs, hs', h3⟩ := D.scale h
  have hy := ((D.mem_range_high_iff).1 ⟨_, h.symm⟩).2
  have h1 := h3 _ (inv_pos.2 hs)
  rw [mul_inv_cancel₀ hs.ne', div_inv_eq_mul] at h1
  have e : D.symm.lowInv (D.low (halfLineMk 1, y)) =
      (halfLineMk (halfLineCoord s' * halfLineCoord s), z) := by
    rw [h1]
    exact D.symm.lowInv_low _
  refine ⟨hy, congrArg Prod.snd e, ?_⟩
  rw [ratio, if_neg hy, e, halfLineCoord_mk_of_nonneg (mul_pos hs' hs).le]
  field_simp

omit [Nonempty M] in
/-- The ratio is positive off the core. -/
theorem ratio_pos {y : M} (hy : y ∉ D.core) : 0 < D.ratio y := by
  obtain ⟨⟨s', z⟩, h⟩ := not_not.1 hy
  obtain ⟨hs, hs', -⟩ := D.scale h.symm
  rw [ratio, if_neg hy, ← h, show D.high = D.symm.low from rfl, lowInv_low]
  exact inv_pos.2 hs'

omit [Nonempty M] in
/-- The ratio is not negative. -/
theorem ratio_nonneg (y : M) : 0 ≤ D.ratio y := by
  by_cases hy : y ∈ D.core
  · rw [ratio, if_pos hy]
  · exact (D.ratio_pos hy).le

omit [Nonempty M] in
/-- On the core the ratio is zero, and only there. -/
theorem ratio_eq_zero {y : M} : D.ratio y = 0 ↔ y ∈ D.core :=
  ⟨fun h => by_contra fun hy => (D.ratio_pos hy).ne' h, fun hy => by rw [ratio, if_pos hy]⟩

omit [Nonempty M] in
/-- The ratio is positive only off the core. -/
theorem notMem_core_of_ratio_pos {y : M} (h : 0 < D.ratio y) : y ∉ D.core :=
  fun hy => h.ne' (D.ratio_eq_zero.2 hy)

/-- The crossing back. -/
theorem across_symm {y : M} (hy : y ∉ D.core) :
    D.across y ∉ D.symm.core ∧ D.symm.across (D.across y) = y ∧
      D.symm.ratio (D.across y) = D.ratio y := by
  obtain ⟨⟨s', z⟩, h⟩ := not_not.1 hy
  obtain ⟨-, hz, hu⟩ := D.eq_of_low_eq_high h.symm
  obtain ⟨hz', hy', hu'⟩ := D.symm.eq_of_low_eq_high (s := s') (y := z) (s' := halfLineMk 1)
    (z := y) h
  rw [hz]
  refine ⟨hz', hy', mul_left_injective₀ (b := halfLineCoord s') ?_ ?_⟩
  · intro h0
    rw [h0, mul_zero] at hu
    exact zero_ne_one hu
  · rw [halfLineCoord_mk_of_nonneg zero_le_one, mul_one] at hu hu'
    exact hu'.trans hu.symm

/-- The points of orbits that are seen from `M`. -/
def domain : Set X := range D.low ∪ D.high '' (univ ×ˢ D.symm.coreᶜ)

omit [Nonempty M] [Nonempty N] in
/-- They form an open set. -/
theorem isOpen_domain : IsOpen D.domain :=
  D.isOpen_range_low.union (D.isLocalDiffeomorph_high.isLocalHomeomorph.isOpenMap _
    (isOpen_univ.prod D.symm.isClosed_core.isOpen_compl))

open Classical in
/-- The foot on `M` of the orbit of a point. -/
def foot (x : X) : M :=
  if x ∈ range D.low then (D.lowInv x).2 else D.symm.across (D.symm.lowInv x).2

open Classical in
/-- The time from `M` of a point. -/
def orbitTimeAt (x : X) : ℝ :=
  if x ∈ range D.low then orbitTime (D.ratio (D.lowInv x).2) (halfLineCoord (D.lowInv x).1)
  else orbitLength (D.symm.ratio (D.symm.lowInv x).2) -
    orbitTime (D.symm.ratio (D.symm.lowInv x).2) (halfLineCoord (D.symm.lowInv x).1)

/-- Foot and time in the collar of `M`. -/
theorem foot_low (s : EuclideanHalfSpace 1) (y : M) :
    D.foot (D.low (s, y)) = y ∧
      D.orbitTimeAt (D.low (s, y)) = orbitTime (D.ratio y) (halfLineCoord s) := by
  rw [foot, orbitTimeAt, if_pos (mem_range_self _), if_pos (mem_range_self _), lowInv_low]
  exact ⟨rfl, rfl⟩

/-- Foot and time in the collar of `N`. -/
theorem foot_high (s' : EuclideanHalfSpace 1) (z : N) :
    D.foot (D.high (s', z)) = D.symm.across z ∧ D.orbitTimeAt (D.high (s', z)) =
      orbitLength (D.symm.ratio z) - orbitTime (D.symm.ratio z) (halfLineCoord s') := by
  have hinv : D.symm.lowInv (D.high (s', z)) = (s', z) := D.symm.lowInv_low _
  by_cases hx : D.high (s', z) ∈ range D.low
  · obtain ⟨⟨s, y⟩, h⟩ := hx
    obtain ⟨hy, hyz, hu⟩ := D.eq_of_low_eq_high h
    obtain ⟨-, hback, hr⟩ := D.across_symm hy
    rw [hyz] at hback hr
    obtain ⟨h1, h2⟩ := D.foot_low s y
    rw [← h, h1, h2, hback, hr]
    exact ⟨rfl, eq_sub_of_add_eq (orbitTime_add (D.ratio_pos hy) (halfLineCoord_nonneg _)
      (halfLineCoord_nonneg _) hu)⟩
  · rw [foot, orbitTimeAt, if_neg hx, if_neg hx, hinv]
    exact ⟨rfl, rfl⟩

/-- The times that occur on the orbit of a foot. -/
def Admissible (t : ℝ) (y : M) : Prop :=
  0 ≤ t ∧ (0 < D.ratio y → t ≤ orbitLength (D.ratio y))

/-- The time of a point occurs on its orbit. -/
theorem admissible_orbitTimeAt {x : X} (hx : x ∈ D.domain) :
    D.Admissible (D.orbitTimeAt x) (D.foot x) := by
  rcases hx with ⟨⟨s, y⟩, rfl⟩ | ⟨⟨s', z⟩, ⟨-, hz⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := D.foot_low s y
    rw [h1, h2]
    exact ⟨orbitTime_nonneg (D.ratio_nonneg y) (halfLineCoord_nonneg s),
      fun hu => (orbitTime_lt_orbitLength hu (halfLineCoord_nonneg s)).le⟩
  · obtain ⟨h1, h2⟩ := D.foot_high s' z
    obtain ⟨-, -, hr⟩ := D.symm.across_symm hz
    rw [h1, h2, Admissible, show D.ratio (D.symm.across z) = D.symm.ratio z from hr]
    have hu := D.symm.ratio_pos hz
    exact ⟨sub_nonneg.2 (orbitTime_lt_orbitLength hu (halfLineCoord_nonneg s')).le,
      fun _ => sub_le_self _ (orbitTime_nonneg hu.le (halfLineCoord_nonneg s'))⟩

open Classical in
/-- The point of an orbit at a time. -/
def orbitPointAt (t : ℝ) (y : M) : X :=
  if 0 < D.ratio y → t < orbitLength (D.ratio y) then
    D.low (halfLineMk (orbitCoord (D.ratio y) t), y)
  else D.high (halfLineMk (orbitCoord (D.ratio y) (orbitLength (D.ratio y) - t)), D.across y)

/-- The point at a time has that time and foot. -/
theorem orbitPointAt_spec {t : ℝ} {y : M} (h : D.Admissible t y) :
    D.orbitPointAt t y ∈ D.domain ∧ D.foot (D.orbitPointAt t y) = y ∧
      D.orbitTimeAt (D.orbitPointAt t y) = t := by
  unfold orbitPointAt
  split_ifs with hlt
  · obtain ⟨-, h0, h1⟩ := orbitCoord_spec (D.ratio_nonneg y) h.1 hlt
    obtain ⟨h2, h3⟩ := D.foot_low (halfLineMk (orbitCoord (D.ratio y) t)) y
    rw [halfLineCoord_mk_of_nonneg h0, h1] at h3
    exact ⟨Or.inl ⟨_, rfl⟩, h2, h3⟩
  · rw [Classical.not_imp, not_lt] at hlt
    have ht : t = orbitLength (D.ratio y) := le_antisymm (h.2 hlt.1) hlt.2
    obtain ⟨hz, hback, hr⟩ := D.across_symm (D.notMem_core_of_ratio_pos hlt.1)
    obtain ⟨-, h0, h1⟩ := orbitCoord_spec (D.ratio_nonneg y) (sub_nonneg.2 ht.le)
      fun hu => by rw [ht, sub_self]; exact orbitLength_pos hu
    obtain ⟨h2, h3⟩ := D.foot_high
      (halfLineMk (orbitCoord (D.ratio y) (orbitLength (D.ratio y) - t))) (D.across y)
    rw [halfLineCoord_mk_of_nonneg h0, hr, h1, sub_sub_cancel] at h3
    exact ⟨Or.inr ⟨(halfLineMk (orbitCoord (D.ratio y) (orbitLength (D.ratio y) - t)), D.across y),
      ⟨mem_univ _, hz⟩, rfl⟩, h2.trans hback, h3⟩

/-- A point is the point of its foot and time. -/
theorem orbitPointAt_orbitTimeAt {x : X} (hx : x ∈ D.domain) :
    D.orbitPointAt (D.orbitTimeAt x) (D.foot x) = x := by
  by_cases hl : x ∈ range D.low
  · obtain ⟨⟨s, y⟩, rfl⟩ := hl
    obtain ⟨h1, h2⟩ := D.foot_low s y
    rw [h1, h2, orbitPointAt,
      if_pos fun hu => orbitTime_lt_orbitLength hu (halfLineCoord_nonneg s),
      orbitCoord_orbitTime (D.ratio_nonneg y) (halfLineCoord_nonneg s), halfLineMk_coord]
  · obtain ⟨⟨s', z⟩, ⟨-, hz⟩, rfl⟩ := hx.resolve_left hl
    have hs : halfLineCoord s' = 0 := le_antisymm (not_lt.1 fun h =>
      hl ((D.symm.mem_range_high_iff (s := s') (y := z)).2 ⟨h, hz⟩)) (halfLineCoord_nonneg s')
    obtain ⟨h1, h2⟩ := D.foot_high s' z
    obtain ⟨hy, hback, hr⟩ := D.symm.across_symm hz
    rw [hs, orbitTime_zero, sub_zero] at h2
    rw [h1, h2, orbitPointAt, show D.ratio (D.symm.across z) = D.symm.ratio z from hr,
      if_neg fun h => (h (D.symm.ratio_pos hz)).false, sub_self,
      show D.across (D.symm.across z) = z from hback]
    refine congrArg (fun s => D.high (s, z)) (halfLine_ext ?_)
    simp [hs, orbitCoord]

section Continuity

variable [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ N]

omit [Nonempty M] in
/-- Off the core the crossing is smooth. -/
theorem contMDiffAt_across {y : M} (hy : y ∉ D.core) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ D.across y :=
  contMDiffAt_snd.comp y ((D.symm.contMDiffAt_lowInv (not_not.1 hy)).comp y
    ((D.isLocalDiffeomorph_low.contMDiff _).comp y (contMDiffAt_const.prodMk contMDiffAt_id)))

omit [Nonempty M] in
/-- The ratio is continuous. -/
theorem continuous_ratio [CompactSpace N] [T2Space X] : Continuous D.ratio := by
  have hlow : Continuous fun y => D.low (halfLineMk 1, y) :=
    D.isLocalDiffeomorph_low.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ D.core
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    rw [D.ratio_eq_zero.2 hy]
    have hK : IsCompact (D.high '' ((halfLineMk '' Icc 0 ε⁻¹) ×ˢ univ)) :=
      ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
        D.isLocalDiffeomorph_high.contMDiff.continuous
    filter_upwards [hlow.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds fun hm => hy (image_subset_range _ _ hm))] with y' hy'
    rw [dist_zero_right, Real.norm_of_nonneg (D.ratio_nonneg y'), ratio]
    split_ifs with hc
    · exact hε
    · obtain ⟨⟨s', z⟩, h⟩ := not_not.1 hc
      obtain ⟨-, hs', -⟩ := D.scale h.symm
      rw [← h, show D.high = D.symm.low from rfl, lowInv_low]
      exact inv_lt_of_inv_lt₀ hε (lt_of_not_ge fun hle => hy' ⟨(s', z),
        ⟨⟨halfLineCoord s', ⟨hs'.le, hle⟩, halfLineMk_coord s'⟩, mem_univ _⟩, h⟩)
  · have hev := D.isClosed_core.isOpen_compl.mem_nhds hy
    obtain ⟨⟨s', z⟩, h⟩ := not_not.1 hy
    obtain ⟨-, hs', -⟩ := D.scale h.symm
    have hc : ContinuousAt
        (fun y' => halfLineCoord (D.symm.lowInv (D.low (halfLineMk 1, y'))).1) y :=
      continuous_halfLineCoord.continuousAt.comp (continuous_fst.continuousAt.comp
        (ContinuousAt.comp (f := fun y' => D.low (halfLineMk 1, y'))
          (D.symm.contMDiffAt_lowInv (not_not.1 hy)).continuousAt hlow.continuousAt))
    refine (hc.inv₀ ?_).congr ?_
    · rw [← h, show D.high = D.symm.low from rfl, lowInv_low]
      exact hs'.ne'
    · filter_upwards [hev] with y' hy'
      rw [ratio, if_neg hy', Pi.inv_apply]

variable [IsManifold (𝓡 3) ∞ M]

/-- The foot is smooth. -/
theorem contMDiffAt_foot {x : X} (hx : x ∈ D.domain) : ContMDiffAt (𝓡∂ 4) (𝓡 3) ∞ D.foot x := by
  rcases hx with hx | ⟨⟨s', z⟩, ⟨-, hz⟩, rfl⟩
  · refine (contMDiffAt_snd.comp x (D.contMDiffAt_lowInv hx)).congr_of_eventuallyEq ?_
    filter_upwards [D.isOpen_range_low.mem_nhds hx] with x' hx'
    exact if_pos hx'
  · have h : ContMDiffAt (𝓡∂ 4) (𝓡 3) ∞ (fun x => D.symm.across (D.symm.lowInv x).2)
        (D.high (s', z)) := by
      refine ContMDiffAt.comp (g := D.symm.across) (f := fun x => (D.symm.lowInv x).2) _ ?_
        (contMDiffAt_snd.comp _ (D.symm.contMDiffAt_lowInv ⟨_, rfl⟩))
      rw [show D.symm.lowInv (D.high (s', z)) = (s', z) from D.symm.lowInv_low _]
      exact D.symm.contMDiffAt_across hz
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(D.isLocalDiffeomorph_high.isLocalHomeomorph.isOpenMap _
      (isOpen_univ.prod D.symm.isClosed_core.isOpen_compl)).mem_nhds
        (mem_image_of_mem D.high (mk_mem_prod (mem_univ s') hz))] with x' hx'
    obtain ⟨⟨s₁, z₁⟩, ⟨-, hz₁⟩, rfl⟩ := hx'
    rw [(D.foot_high s₁ z₁).1, show D.symm.lowInv (D.high (s₁, z₁)) = (s₁, z₁) from
      D.symm.lowInv_low _]

/-- The time is continuous. -/
theorem continuousOn_orbitTimeAt [CompactSpace M] [CompactSpace N] [T2Space X] :
    ContinuousOn D.orbitTimeAt D.domain := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases hx with hx | ⟨⟨s', z⟩, ⟨-, hz⟩, rfl⟩
  · have hc := (D.contMDiffAt_lowInv hx).continuousAt
    refine ContinuousAt.congr (f := fun x => orbitTime (D.ratio (D.lowInv x).2)
      (halfLineCoord (D.lowInv x).1)) ?_ ?_
    · exact continuousAt_orbitTime_comp
        (D.continuous_ratio.continuousAt.comp (continuous_snd.continuousAt.comp hc))
        (continuous_halfLineCoord.continuousAt.comp (continuous_fst.continuousAt.comp hc))
        (fun _ => D.ratio_nonneg _) fun _ => halfLineCoord_nonneg _
    · filter_upwards [D.isOpen_range_low.mem_nhds hx] with x' hx'
      exact (if_pos hx').symm
  · have hc := (D.symm.contMDiffAt_lowInv (x := D.high (s', z)) ⟨_, rfl⟩).continuousAt
    have hu : ContinuousAt (fun x => D.symm.ratio (D.symm.lowInv x).2) (D.high (s', z)) :=
      D.symm.continuous_ratio.continuousAt.comp (continuous_snd.continuousAt.comp hc)
    have hpos : 0 < D.symm.ratio (D.symm.lowInv (D.high (s', z))).2 := by
      rw [show D.symm.lowInv (D.high (s', z)) = (s', z) from D.symm.lowInv_low _]
      exact D.symm.ratio_pos hz
    refine ContinuousAt.congr (f := fun x => orbitLength (D.symm.ratio (D.symm.lowInv x).2) -
      orbitTime (D.symm.ratio (D.symm.lowInv x).2) (halfLineCoord (D.symm.lowInv x).1)) ?_ ?_
    · exact (continuousAt_orbitLength_comp hu hpos).sub (continuousAt_orbitTime_comp hu
        (continuous_halfLineCoord.continuousAt.comp (continuous_fst.continuousAt.comp hc))
        (fun _ => D.symm.ratio_nonneg _) fun _ => halfLineCoord_nonneg _)
    · filter_upwards [(D.isLocalDiffeomorph_high.isLocalHomeomorph.isOpenMap _
        (isOpen_univ.prod D.symm.isClosed_core.isOpen_compl)).mem_nhds
          (mem_image_of_mem D.high (mk_mem_prod (mem_univ s') hz))] with x' hx'
      obtain ⟨⟨s₁, z₁⟩, ⟨-, hz₁⟩, rfl⟩ := hx'
      rw [(D.foot_high s₁ z₁).2, show D.symm.lowInv (D.high (s₁, z₁)) = (s₁, z₁) from
        D.symm.lowInv_low _]

omit [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- The point depends continuously on time and foot. -/
theorem continuousOn_orbitPointAt [CompactSpace N] [T2Space X] :
    ContinuousOn (fun q : ℝ × M => D.orbitPointAt q.1 q.2) {q | D.Admissible q.1 q.2} := by
  rintro ⟨t, y⟩ ⟨ht0, htL⟩
  have hu : ContinuousAt (fun q : ℝ × M => D.ratio q.2) (t, y) :=
    D.continuous_ratio.continuousAt.comp continuous_snd.continuousAt
  by_cases hlt : 0 < D.ratio y → t < orbitLength (D.ratio y)
  · obtain ⟨hd, -, -⟩ := orbitCoord_spec (D.ratio_nonneg y) ht0 hlt
    have hev : ∀ᶠ q : ℝ × M in 𝓝 (t, y), 0 < D.ratio q.2 → q.1 < orbitLength (D.ratio q.2) := by
      rcases (D.ratio_nonneg y).lt_or_eq with hy | hy
      · filter_upwards [((continuousAt_orbitLength_comp hu hy).sub
          continuous_fst.continuousAt).eventually (eventually_gt_nhds (sub_pos.2 (hlt hy)))]
            with q hq
        exact fun _ => sub_pos.1 hq
      · have h0 : Tendsto (fun q : ℝ × M => D.ratio q.2) (𝓝 (t, y)) (𝓝 0) := hy ▸ hu.tendsto
        filter_upwards [h0.eventually (eventually_lt_orbitLength (t + 1)),
          (continuous_fst.continuousAt (x := (t, y))).eventually
            (eventually_lt_nhds (lt_add_one t))] with q hq hq' hpos
        exact hq'.trans (hq hpos)
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr (f := fun q : ℝ × M =>
      D.low (halfLineMk (orbitCoord (D.ratio q.2) q.1), q.2)) ?_
        (hev.mono fun q hq => (if_pos hq).symm))
    exact D.isLocalDiffeomorph_low.contMDiff.continuous.continuousAt.comp
      ((continuous_halfLineMk.continuousAt.comp
        (continuousAt_orbitCoord_comp hu continuous_fst.continuousAt hd.ne')).prodMk
          continuous_snd.continuousAt)
  · rw [Classical.not_imp, not_lt] at hlt
    obtain ⟨hy, hle⟩ := hlt
    have ht : t = orbitLength (D.ratio y) := le_antisymm (htL hy) hle
    have hL : ContinuousAt (fun q : ℝ × M => orbitLength (D.ratio q.2)) (t, y) :=
      continuousAt_orbitLength_comp hu hy
    obtain ⟨hd, -, -⟩ := orbitCoord_spec (D.ratio_nonneg y) (sub_nonneg.2 ht.le)
      fun hu => by rw [ht, sub_self]; exact orbitLength_pos hu
    have hc : ContinuousAt (fun q : ℝ × M => D.high
        (halfLineMk (orbitCoord (D.ratio q.2) (orbitLength (D.ratio q.2) - q.1)), D.across q.2))
        (t, y) := by
      refine D.isLocalDiffeomorph_high.contMDiff.continuous.continuousAt.comp
        (ContinuousAt.prodMk (continuous_halfLineMk.continuousAt.comp
          (continuousAt_orbitCoord_comp hu (hL.sub continuous_fst.continuousAt) hd.ne')) ?_)
      exact ContinuousAt.comp (g := D.across) (f := Prod.snd) (x := (t, y))
        (D.contMDiffAt_across (D.notMem_core_of_ratio_pos hy)).continuousAt
        continuous_snd.continuousAt
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_
      (if_neg fun h => (h hy).not_ge hle)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hu.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hy)), nhdsWithin_le_nhds ((continuous_fst.continuousAt
          (x := (t, y))).preimage_mem_nhds (isOpen_Ioi.mem_nhds
            (ht ▸ orbitLength_pos hy : 0 < t)))] with q hq hpos htpos
    change 0 < D.ratio q.2 at hpos
    by_cases hq' : q.1 < orbitLength (D.ratio q.2)
    · rw [orbitPointAt, if_pos fun _ => hq']
      obtain ⟨-, h0, h1⟩ := orbitCoord_spec (D.ratio_nonneg q.2) hq.1 fun _ => hq'
      set s := orbitCoord (D.ratio q.2) q.1
      have hs : 0 < s := h0.lt_of_ne fun h => (show 0 < q.1 from htpos).ne'
        (by rw [← h1, ← h, orbitTime_zero])
      obtain ⟨⟨s', z⟩, hsz⟩ := (D.mem_range_high_iff (s := halfLineMk s) (y := q.2)).2
        ⟨by rwa [halfLineCoord_mk_of_nonneg h0], D.notMem_core_of_ratio_pos hpos⟩
      obtain ⟨-, hz, hus⟩ := D.eq_of_low_eq_high hsz.symm
      rw [halfLineCoord_mk_of_nonneg h0] at hus
      have hadd := orbitTime_add hpos h0 (halfLineCoord_nonneg s') hus
      rw [h1] at hadd
      rw [← hsz, hz, show orbitLength (D.ratio q.2) - q.1 =
          orbitTime (D.ratio q.2) (halfLineCoord s') by rw [← hadd]; ring,
        orbitCoord_orbitTime (D.ratio_nonneg q.2) (halfLineCoord_nonneg s'), halfLineMk_coord]
    · rw [orbitPointAt, if_neg fun h => hq' (h hpos)]

end Continuity

end OrbitCollars

end FloerTheory.NegativeDefinite.SpinC

end
