/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Relative
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.FurtherTheory.TwoHandle.Coordinates

/-!
# The attaching annulus of a 2-handle

Let `h` be a 2-handle attached to a closed region `N` of a three-manifold `W`, presented by an
embedding `η` of the standard handle.  By invariance of domain, the points of the handle inside the
open cylinder are interior points of the handle, its top and its bottom lie on the boundary of
`N ∪ h`, and, if `N` is itself a topological manifold of dimension three, the attaching annulus
lies on the boundary of `N` and its points off the two end circles are interior points of `N ∪ h`.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TwoHandle

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

section Domain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ E]

/-- **Invariance of domain in a manifold with boundary.**  A map from an open subset of a vector
space to a manifold of the same dimension, possibly with boundary and corners, which is continuous
and injective has an open image, and its values are interior points. -/
theorem isOpen_image_and_isInteriorPoint (hdim : finrank ℝ V = finrank ℝ E) {U : Set V}
    (hU : IsOpen U) {f : V → W} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) ∧ ∀ x ∈ U, I.IsInteriorPoint (f x) := by
  have key : ∀ x ∈ U, f '' U ∈ 𝓝 (f x) ∧ I.IsInteriorPoint (f x) := by
    intro x hx
    set φ := extChartAt I (f x) with hφ
    have hopen : IsOpen ((fun v => φ (f v)) '' (U ∩ f ⁻¹' φ.source)) := by
      refine Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim
        (hf.isOpen_inter_preimage hU (isOpen_extChartAt_source (f x)))
        ((continuousOn_extChartAt (f x)).comp (hf.mono inter_subset_left) fun v hv => hv.2)
        fun a ha b hb hab => hi ha.1 hb.1 (φ.injOn ha.2 hb.2 hab)
    have hmem : φ (f x) ∈ (fun v => φ (f v)) '' (U ∩ f ⁻¹' φ.source) :=
      ⟨x, ⟨hx, mem_extChartAt_source (f x)⟩, rfl⟩
    refine ⟨?_, I.isInteriorPoint_iff.2 (mem_interior.2 ⟨_, ?_, hopen, hmem⟩)⟩
    · filter_upwards [extChartAt_source_mem_nhds (I := I) (f x),
        (continuousAt_extChartAt (I := I) (f x)).preimage_mem_nhds (hopen.mem_nhds hmem)]
        with y hy hy'
      obtain ⟨v, hv, hvy⟩ := hy'
      exact ⟨v, hv.1, φ.injOn hv.2 hy hvy⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact φ.map_source hv.2
  exact ⟨isOpen_iff_mem_nhds.2 (by rintro _ ⟨x, hx, rfl⟩; exact (key x hx).1),
    fun x hx => (key x hx).2⟩

end Domain

variable [IsManifold I ∞ W] [T2Space W] {N h γ : Set W} {η : EuclideanSpace ℝ (Fin 3) → W}

omit [IsManifold I ∞ W] in
/-- A 2-handle is compact. -/
theorem isCompact_handle (hP : IsHandleParam I N h γ η) : IsCompact h :=
  hP.2.2.2.1 ▸ isCompact_standardHandle.image_of_continuousOn hP.1.continuousOn

omit [IsManifold I ∞ W] in
/-- A point of the standard handle is sent to the handle. -/
theorem apply_mem_handle (hP : IsHandleParam I N h γ η) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandle) : η p ∈ h :=
  hP.2.2.2.1 ▸ mem_image_of_mem η hp

omit [IsManifold I ∞ W] in
/-- A point of the standard handle is sent to the region `N` exactly when it lies on the attaching
annulus. -/
theorem apply_mem_region_iff (hP : IsHandleParam I N h γ η) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandle) : η p ∈ N ↔ radiusSq p = 1 := by
  constructor
  · intro hpN
    have h1 : η p ∈ h ∩ N := ⟨apply_mem_handle hP hp, hpN⟩
    rw [hP.2.2.2.2.1] at h1
    obtain ⟨q, hq, hqp⟩ := h1
    rw [← hP.2.2.1 ⟨hq.1.le, hq.2⟩ hp hqp]
    exact hq.1
  · intro hpr
    have h1 : η p ∈ h ∩ N := by
      rw [hP.2.2.2.2.1]
      exact ⟨p, ⟨hpr, hp.2⟩, rfl⟩
    exact h1.2

/-- The open cylinder inside the standard handle. -/
def openHandle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | radiusSq p < 1 ∧ |p 2| < 1}

/-- The open cylinder is open. -/
theorem isOpen_openHandle : IsOpen openHandle :=
  (isOpen_lt contDiff_radiusSq.continuous continuous_const).inter
    (isOpen_lt (SlabBand.continuous_apply 2).abs continuous_const)

/-- The open cylinder lies in the standard handle. -/
theorem openHandle_subset : openHandle ⊆ standardHandle := fun _ hp => ⟨hp.1.le, hp.2.le⟩

omit [IsManifold I ∞ W] in
/-- **The inside of a 2-handle.**  The points of a handle inside the open cylinder form an open set
of interior points of the manifold. -/
theorem isOpen_image_openHandle (hE : finrank ℝ E = 3) (hP : IsHandleParam I N h γ η) :
    IsOpen (η '' openHandle) ∧ ∀ p ∈ openHandle, I.IsInteriorPoint (η p) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact isOpen_image_and_isInteriorPoint (by simp [hE]) isOpen_openHandle
    (hP.1.continuousOn.mono openHandle_subset) (hP.2.2.1.mono openHandle_subset)

/-- A point of space with its first two coordinates scaled by `t`. -/
def shrink (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t * p 0, t * p 1, p 2]

/-- The squared distance to the axis is scaled by `t ^ 2`. -/
theorem radiusSq_shrink (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    radiusSq (shrink p t) = t ^ 2 * radiusSq p := by
  simp only [radiusSq, shrink, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Scaling horizontally keeps the height. -/
theorem shrink_apply_two (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : shrink p t 2 = p 2 := by
  simp [shrink]

/-- The scaled point depends continuously on the factor. -/
theorem continuous_shrink (p : EuclideanSpace ℝ (Fin 3)) : Continuous (shrink p) := by
  unfold shrink
  fun_prop

/-- Scaling by `1` is the identity. -/
theorem shrink_one (p : EuclideanSpace ℝ (Fin 3)) : shrink p 1 = p := by
  ext i
  fin_cases i <;> simp [shrink]

/-- Points scaled by a factor in `[0, 1)` lie at a distance less than `1` from the axis. -/
theorem radiusSq_shrink_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandle) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) : radiusSq (shrink p t) < 1 := by
  rw [radiusSq_shrink]
  have h1 : radiusSq p ≤ 1 := hp.1
  have h2 : t ^ 2 < 1 := pow_lt_one₀ ht ht1 (by norm_num)
  calc t ^ 2 * radiusSq p ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
    _ < 1 := by rwa [mul_one]

/-- Points of the standard handle scaled by a factor in `[0, 1)` lie in the standard handle. -/
theorem shrink_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandle) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) : shrink p t ∈ standardHandle :=
  ⟨(radiusSq_shrink_lt hp ht ht1).le, (shrink_apply_two p t).symm ▸ hp.2⟩

/-- The factors slightly less than `1`. -/
theorem eventually_mem_Ico : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 ≤ t ∧ t < 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with t ht ht0
  exact ⟨le_of_lt ht0, ht⟩

omit [IsManifold I ∞ W] in
/-- Moving a point of a handle towards the axis is continuous at the point itself. -/
theorem tendsto_apply_shrink (hP : IsHandleParam I N h γ η) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandle) : Tendsto (fun t => η (shrink p t)) (𝓝[<] 1) (𝓝 (η p)) := by
  refine (hP.1.continuousOn p hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h1 := ((continuous_shrink p).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [shrink_one] at h1
  · filter_upwards [eventually_mem_Ico] with t ht
    exact shrink_mem hp ht.1 ht.2

omit [IsManifold I ∞ W] in
/-- **The attaching annulus lies on the boundary of the region**: no point of the handle is an
inner point of `N` in the sense of topology. -/
theorem region_notMem_nhds (hP : IsHandleParam I N h γ η) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandle) : N ∉ 𝓝 (η p) := by
  intro hN
  obtain ⟨t, htN, ht⟩ := (((tendsto_apply_shrink hP hp).eventually hN).and
    eventually_mem_Ico).exists
  exact (radiusSq_shrink_lt hp ht.1 ht.2).ne
    ((apply_mem_region_iff hP (shrink_mem hp ht.1 ht.2)).1 htN)

omit [IsManifold I ∞ W] in
/-- The standard handle is not a neighbourhood of a point of its top or its bottom. -/
theorem standardHandle_notMem_nhds {p : EuclideanSpace ℝ (Fin 3)} (hp2 : |p 2| = 1) :
    standardHandle ∉ 𝓝 p := by
  intro hp
  have hc : Continuous fun t : ℝ => p + t • EuclideanSpace.single (2 : Fin 3) (p 2) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • EuclideanSpace.single (2 : Fin 3) (p 2) ∈ standardHandle :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (by simpa using hp))
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have h2 : |(p + t • EuclideanSpace.single (2 : Fin 3) (p 2)) 2| = 1 + t := by
    have h3 : (p + t • EuclideanSpace.single (2 : Fin 3) (p 2)) 2 = (1 + t) * p 2 := by
      simp
      ring
    rw [h3, abs_mul, hp2, mul_one, abs_of_pos (by linarith)]
  have h4 := ht.2
  rw [h2] at h4
  linarith

/-- **The top and the bottom of a handle lie on the boundary.**  Let the 2-handle `h` be attached
to the closed region `N`.  The points of the handle at the heights `1` and `-1` lie on the boundary
of the region `N ∪ h`. -/
theorem apply_mem_regionBoundary (hE : finrank ℝ E = 3) (hP : IsHandleParam I N h γ η)
    (hN : IsClosed N) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandle)
    (hp2 : |p 2| = 1) : η p ∈ regionBoundary I (N ∪ h) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hN' : IsClosed (N ∪ h) := hN.union (isCompact_handle hP).isClosed
  have hB : IsClosed (regionBoundary I (N ∪ h)) :=
    isClosed_frontier.union (hN'.inter (I.isClosed_boundary (n := ∞) (by simp)))
  -- the points off the attaching annulus
  have key : ∀ q ∈ standardHandle, |q 2| = 1 → radiusSq q < 1 →
      η q ∈ regionBoundary I (N ∪ h) := by
    intro q hq hq2 hqr
    by_contra hcon
    have hqN' : η q ∈ N ∪ h := Or.inr (apply_mem_handle hP hq)
    have hint : N ∪ h ∈ 𝓝 (η q) := by
      rw [← mem_interior_iff_mem_nhds]
      by_contra h1
      exact hcon (Or.inl (by rw [hN'.frontier_eq]; exact ⟨hqN', h1⟩))
    have hqI : I.IsInteriorPoint (η q) := by
      by_contra h1
      exact hcon (Or.inr ⟨hqN', by rw [← I.compl_interior]; exact h1⟩)
    have hh : h ∈ 𝓝 (η q) := by
      filter_upwards [hint, hN.isOpen_compl.mem_nhds fun h1 =>
        hqr.ne ((apply_mem_region_iff hP hq).1 h1)] with y hy hyN
      exact hy.resolve_left hyN
    set φ := extChartAt I (η q) with hφ
    set ζ := invFunOn η standardHandle with hζ
    have hζc : ContinuousOn ζ h := by
      rw [hP.2.2.2.1]
      exact Jordan.continuousOn_invFunOn isCompact_standardHandle hP.1.continuousOn hP.2.2.1
    have hζm : ∀ y ∈ h, ζ y ∈ standardHandle ∧ η (ζ y) = y := fun y hy => by
      rw [hP.2.2.2.1] at hy
      exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
    have hUo : IsOpen (interior φ.target ∩ φ.symm ⁻¹' interior h) :=
      ((continuousOn_extChartAt_symm (η q)).mono interior_subset).isOpen_inter_preimage
        isOpen_interior isOpen_interior
    have hopen : IsOpen ((fun y => ζ (φ.symm y)) ''
        (interior φ.target ∩ φ.symm ⁻¹' interior h)) := by
      refine Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp [hE]) hUo
        (hζc.comp ((continuousOn_extChartAt_symm (η q)).mono fun y hy => interior_subset hy.1)
          fun y hy => interior_subset hy.2) fun a ha b hb hab => ?_
      have h1 : η (ζ (φ.symm a)) = η (ζ (φ.symm b)) := congrArg η hab
      rw [(hζm _ (interior_subset ha.2)).2, (hζm _ (interior_subset hb.2)).2] at h1
      exact φ.symm.injOn (interior_subset ha.1) (interior_subset hb.1) h1
    refine standardHandle_notMem_nhds hq2 (mem_of_superset (hopen.mem_nhds
      ⟨φ (η q), ⟨I.isInteriorPoint_iff.1 hqI, ?_⟩, ?_⟩) ?_)
    · show φ.symm (φ (η q)) ∈ interior h
      rw [φ.left_inv (mem_extChartAt_source (η q))]
      exact mem_interior_iff_mem_nhds.2 hh
    · show ζ (φ.symm (φ (η q))) = q
      rw [φ.left_inv (mem_extChartAt_source (η q))]
      exact hP.2.2.1.leftInvOn_invFunOn hq
    · rintro _ ⟨y, hy, rfl⟩
      exact (hζm _ (interior_subset hy.2)).1
  refine hB.mem_of_tendsto (tendsto_apply_shrink hP hp) ?_
  filter_upwards [eventually_mem_Ico] with t ht
  exact key _ (shrink_mem hp ht.1 ht.2) (by rwa [shrink_apply_two])
    (radiusSq_shrink_lt hp ht.1 ht.2)

omit [T2Space W] in
/-- A point of a region which has a chart in `ℝ³` is an inner point of the region. -/
theorem region_mem_nhds_of_chart (I : ModelWithCorners ℝ E H) (hE : finrank ℝ E = 3) {N : Set W}
    (Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) {x : N} (hx : x ∈ Ψ.source) :
    N ∈ 𝓝 (x : W) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h1 := (isOpen_image_and_isInteriorPoint (I := I) (f := fun v => (Ψ.symm v : W))
    (by simp [hE]) Ψ.open_target (continuous_subtype_val.comp_continuousOn Ψ.symm.continuousOn)
    fun a ha b hb hab => Ψ.symm.injOn ha hb (Subtype.ext hab)).1
  refine mem_of_superset (h1.mem_nhds ⟨Ψ x, Ψ.map_source hx, ?_⟩) ?_
  · show (Ψ.symm (Ψ x) : W) = x
    rw [Ψ.left_inv hx]
  · rintro _ ⟨v, -, rfl⟩
    exact (Ψ.symm v).2

omit [IsManifold I ∞ W] in
/-- **The attaching annulus consists of boundary points of the manifold `N`.** -/
theorem mem_boundary_of_mem_handle (hE : finrank ℝ E = 3) (hP : IsHandleParam I N h γ η)
    (hN : TopManifold.IsTopologicalManifold 3 N) (x : N) (hx : (x : W) ∈ h) :
    x ∈ TopManifold.boundary 3 N := by
  rw [hN.mem_boundary_iff]
  rintro ⟨Ψ, hΨ⟩
  rw [hP.2.2.2.1] at hx
  obtain ⟨p, hp, hpx⟩ := hx
  exact region_notMem_nhds hP hp (hpx ▸ region_mem_nhds_of_chart I hE Ψ hΨ)

/-- Coordinates of space near a point `p` at the distance `1` from the axis: the distance from the
cylinder of radius `1`, a coordinate along the unit circle, and the height. -/
def annulusCoord (p : EuclideanSpace ℝ (Fin 3)) (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + x.1) / √(1 + x.2.1 ^ 2) * (p 0 - x.2.1 * p 1),
    (1 + x.1) / √(1 + x.2.1 ^ 2) * (p 1 + x.2.1 * p 0), x.2.2]

/-- These coordinates are continuous. -/
theorem continuous_annulusCoord (p : EuclideanSpace ℝ (Fin 3)) : Continuous (annulusCoord p) := by
  have h : ∀ x : ℝ × ℝ × ℝ, √(1 + x.2.1 ^ 2) ≠ 0 := fun x =>
    (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : Continuous fun x : ℝ × ℝ × ℝ => (1 + x.1) / √(1 + x.2.1 ^ 2) :=
    (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => 1 + x.1).div (by fun_prop) h
  unfold annulusCoord
  fun_prop

/-- The squared distance to the axis in these coordinates. -/
theorem radiusSq_annulusCoord {p : EuclideanSpace ℝ (Fin 3)} (hp : radiusSq p = 1)
    (x : ℝ × ℝ × ℝ) : radiusSq (annulusCoord p x) = (1 + x.1) ^ 2 := by
  have h0 : (0 : ℝ) < 1 + x.2.1 ^ 2 := by positivity
  have h1 : √(1 + x.2.1 ^ 2) ^ 2 = 1 + x.2.1 ^ 2 := Real.sq_sqrt h0.le
  have h2 : radiusSq (annulusCoord p x) =
      ((1 + x.1) / √(1 + x.2.1 ^ 2)) ^ 2 * ((1 + x.2.1 ^ 2) * radiusSq p) := by
    simp only [radiusSq, annulusCoord, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h2, hp, mul_one, div_pow, h1, div_mul_cancel₀ _ h0.ne']

/-- The height in these coordinates. -/
theorem annulusCoord_apply_two (p : EuclideanSpace ℝ (Fin 3)) (x : ℝ × ℝ × ℝ) :
    annulusCoord p x 2 = x.2.2 := by
  simp [annulusCoord]

/-- The point itself has the coordinates `(0, 0, p 2)`. -/
theorem annulusCoord_zero (p : EuclideanSpace ℝ (Fin 3)) : annulusCoord p (0, 0, p 2) = p := by
  ext i
  fin_cases i <;> simp [annulusCoord]

/-- These coordinates are injective where the first one is greater than `-1`. -/
theorem injOn_annulusCoord {p : EuclideanSpace ℝ (Fin 3)} (hp : radiusSq p = 1) :
    InjOn (annulusCoord p) {x | -1 < x.1} := by
  rintro ⟨t, u, v⟩ ht ⟨t', u', v'⟩ ht' heq
  have hpos : ∀ u : ℝ, 0 < √(1 + u ^ 2) := fun u => Real.sqrt_pos.2 (by positivity)
  have ht : 0 < 1 + t := by
    have : -1 < t := ht
    linarith
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) heq
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) heq
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) heq
  simp only [annulusCoord, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  have hp' : p 0 * p 0 + p 1 * p 1 = 1 := hp
  have hs : (1 + t) / √(1 + u ^ 2) = (1 + t') / √(1 + u' ^ 2) := by
    linear_combination p 0 * h0 + p 1 * h1 -
      ((1 + t) / √(1 + u ^ 2) - (1 + t') / √(1 + u' ^ 2)) * hp'
  have hsu : (1 + t) / √(1 + u ^ 2) * u = (1 + t') / √(1 + u' ^ 2) * u' := by
    linear_combination p 0 * h1 - p 1 * h0 -
      ((1 + t) / √(1 + u ^ 2) * u - (1 + t') / √(1 + u' ^ 2) * u') * hp'
  rw [← hs] at hsu
  have hu : u = u' := mul_left_cancel₀ (div_pos ht (hpos u)).ne' hsu
  subst hu
  have ht' : 1 + t = 1 + t' := (div_left_inj' (hpos u).ne').1 hs
  rw [add_left_cancel ht', h2]

omit [IsManifold I ∞ W] in
/-- **The attaching annulus lies inside the region with the handle attached.**  Let the 2-handle `h`
be attached to the region `N`, which is a topological manifold of dimension three.  The points of
the attaching annulus at heights of absolute value less than `1` are inner points of `N ∪ h` and
interior points of `W`. -/
theorem union_mem_nhds_annulus (hE : finrank ℝ E = 3) (hP : IsHandleParam I N h γ η)
    (hN : TopManifold.IsTopologicalManifold 3 N) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : radiusSq p = 1) (hp2 : |p 2| < 1) : N ∪ h ∈ 𝓝 (η p) ∧ I.IsInteriorPoint (η p) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  -- the attaching annulus near `p`, as a surface in `N`
  have hclamp : ∀ v : ℝ, |max (-1) (min v 1)| ≤ 1 := fun v =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hclamp' : ∀ v : ℝ, |v| < 1 → max (-1) (min v 1) = v := fun v hv => by
    rw [min_eq_left (abs_lt.1 hv).2.le, max_eq_right (abs_lt.1 hv).1.le]
  have hAr : ∀ q : ℝ × ℝ, radiusSq (annulusCoord p (0, q.1, max (-1) (min q.2 1))) = 1 := by
    intro q
    rw [radiusSq_annulusCoord hp]
    norm_num
  have hAm : ∀ q : ℝ × ℝ, annulusCoord p (0, q.1, max (-1) (min q.2 1)) ∈ standardHandle := fun q =>
    ⟨(hAr q).le, by
      show |annulusCoord p (0, q.1, max (-1) (min q.2 1)) 2| ≤ 1
      rw [annulusCoord_apply_two]
      exact hclamp q.2⟩
  let α : ℝ × ℝ → N := fun q => ⟨η (annulusCoord p (0, q.1, max (-1) (min q.2 1))),
    (apply_mem_region_iff hP (hAm q)).2 (hAr q)⟩
  have hα : Continuous α := (hP.1.continuousOn.comp_continuous
    ((continuous_annulusCoord p).comp (by fun_prop)) hAm).subtype_mk _
  obtain ⟨Φ, hΦ⟩ := hN.exists_halfSpace_chart (α (0, p 2))
  have hα0 : ∀ q, α q ∈ Φ.source → (Φ (α q)).1 0 = 0 := fun q hq =>
    (TopManifold.mem_boundary_iff_of_mem_source Φ hq).1
      (mem_boundary_of_mem_handle hE hP hN (α q) (apply_mem_handle hP (hAm q)))
  -- moving into the half-space
  let j : EuclideanHalfSpace 3 × ℝ → EuclideanHalfSpace 3 := fun y =>
    ⟨y.1.1 + max y.2 0 • EuclideanSpace.single (0 : Fin 3) 1, by
      have h1 := y.1.2
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
      exact add_nonneg h1 (le_max_right _ _)⟩
  have hj : Continuous j := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).add
      ((continuous_snd.max continuous_const).smul continuous_const)
  have hj0 : ∀ y : EuclideanHalfSpace 3, ∀ t : ℝ, t ≤ 0 → j (y, t) = y := fun y t ht =>
    Subtype.ext (by simp [j, max_eq_right ht])
  -- the open set of coordinates on which both sides are defined
  set D₀ : Set (ℝ × ℝ × ℝ) := {x | -1 < x.1 ∧ |x.2.2| < 1 ∧ α x.2 ∈ Φ.source} with hD₀
  have hD₀o : IsOpen D₀ := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_snd.snd.abs continuous_const).inter
      (Φ.open_source.preimage (hα.comp continuous_snd)))
  have hΦα : ContinuousOn (fun x : ℝ × ℝ × ℝ => j (Φ (α x.2), x.1)) D₀ :=
    hj.comp_continuousOn ((Φ.continuousOn.comp (hα.comp continuous_snd).continuousOn
      fun x hx => hx.2.2).prodMk continuousOn_fst)
  set D : Set (ℝ × ℝ × ℝ) := D₀ ∩ (fun x => j (Φ (α x.2), x.1)) ⁻¹' Φ.target with hD
  have hDo : IsOpen D := hΦα.isOpen_inter_preimage hD₀o Φ.open_target
  -- the two sides together
  let G₁ : ℝ × ℝ × ℝ → W := fun x => η (annulusCoord p x)
  let G₂ : ℝ × ℝ × ℝ → W := fun x => (Φ.symm (j (Φ (α x.2), x.1)) : W)
  let G : ℝ × ℝ × ℝ → W := fun x => if x.1 ≤ 0 then G₁ x else G₂ x
  have h12 : ∀ x ∈ D, x.1 = 0 → G₁ x = G₂ x := by
    rintro ⟨t, u, v⟩ hx (rfl : t = 0)
    show η (annulusCoord p (0, u, v)) = (Φ.symm (j (Φ (α (u, v)), 0)) : W)
    rw [hj0 _ 0 le_rfl, Φ.left_inv hx.1.2.2]
    show _ = η (annulusCoord p (0, u, max (-1) (min v 1)))
    rw [hclamp' v hx.1.2.1]
  have hmem : ∀ x ∈ D, x.1 ≤ 0 → annulusCoord p x ∈ standardHandle := fun x hx hx0 => by
    refine ⟨?_, ?_⟩
    · show radiusSq (annulusCoord p x) ≤ 1
      rw [radiusSq_annulusCoord hp]
      have h1 : -1 < x.1 := hx.1.1
      nlinarith
    · show |annulusCoord p x 2| ≤ 1
      rw [annulusCoord_apply_two]
      exact hx.1.2.1.le
  have hGc : ContinuousOn G D := by
    have hle : IsClosed {x : ℝ × ℝ × ℝ | x.1 ≤ 0} := isClosed_le continuous_fst continuous_const
    refine ContinuousOn.if (fun x hx => h12 x hx.1 ?_) ?_ ?_
    · exact frontier_le_subset_eq (f := fun x : ℝ × ℝ × ℝ => x.1) (g := fun _ => (0 : ℝ))
        continuous_fst continuous_const hx.2
    · rw [hle.closure_eq]
      exact hP.1.continuousOn.comp (continuous_annulusCoord p).continuousOn fun x hx =>
        hmem x hx.1 hx.2
    · exact (continuous_subtype_val.comp_continuousOn (Φ.symm.continuousOn.comp
        (hΦα.mono inter_subset_left) fun x hx => hx.2)).mono inter_subset_left
  have hG₁ : ∀ x, x.1 ≤ 0 → G x = G₁ x := fun x hx => if_pos hx
  have hG₂ : ∀ x ∈ D, 0 ≤ x.1 → G x = G₂ x := fun x hx hx0 => by
    rcases hx0.eq_or_lt with h | h
    · rw [hG₁ x h.symm.le, h12 x hx h.symm]
    · exact if_neg (not_le.2 h)
  have hinj₂ : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ x.1 → 0 ≤ y.1 → G₂ x = G₂ y → x = y := by
    intro x hx y hy hx0 hy0 hxy
    have h1 : j (Φ (α x.2), x.1) = j (Φ (α y.2), y.1) :=
      Φ.symm.injOn hx.2 hy.2 (Subtype.ext hxy)
    have h2 : (Φ (α x.2)).1 + x.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
        (Φ (α y.2)).1 + y.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      have h3 := congrArg Subtype.val h1
      simpa only [j, max_eq_left hx0, max_eq_left hy0] using h3
    have h3 : x.1 = y.1 := by
      have h4 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h2
      simpa [hα0 x.2 hx.1.2.2, hα0 y.2 hy.1.2.2] using h4
    rw [h3] at h2
    have h4 : α x.2 = α y.2 := Φ.injOn hx.1.2.2 hy.1.2.2 (Subtype.ext (add_right_cancel h2))
    have h5 := injOn_annulusCoord hp (by simp) (by simp)
      (hP.2.2.1 (hAm x.2) (hAm y.2) (congrArg Subtype.val h4))
    rw [hclamp' _ hx.1.2.1, hclamp' _ hy.1.2.1] at h5
    exact Prod.ext h3 (Prod.mk.inj h5).2
  -- a point on the side of the handle which lies in `N` is on the annulus
  have hside : ∀ x ∈ D, x.1 ≤ 0 → G₁ x ∈ N → x.1 = 0 := fun x hx hx0 hxN => by
    have h1 := (apply_mem_region_iff hP (hmem x hx hx0)).1 hxN
    rw [radiusSq_annulusCoord hp] at h1
    have h2 : -1 < x.1 := hx.1.1
    nlinarith
  have hG₂N : ∀ x, G₂ x ∈ N := fun x => (Φ.symm (j (Φ (α x.2), x.1))).2
  have hGi : InjOn G D := by
    intro x hx y hy hxy
    rcases le_total x.1 0 with hx0 | hx0 <;> rcases le_total y.1 0 with hy0 | hy0
    · rw [hG₁ x hx0, hG₁ y hy0] at hxy
      exact injOn_annulusCoord hp hx.1.1 hy.1.1
        (hP.2.2.1 (hmem x hx hx0) (hmem y hy hy0) hxy)
    · have h1 : x.1 = 0 := hside x hx hx0 (by rw [← hG₁ x hx0, hxy, hG₂ y hy hy0]; exact hG₂N y)
      rw [hG₂ x hx h1.ge, hG₂ y hy hy0] at hxy
      exact hinj₂ x hx y hy h1.ge hy0 hxy
    · have h1 : y.1 = 0 := hside y hy hy0 (by rw [← hG₁ y hy0, ← hxy, hG₂ x hx hx0]; exact hG₂N x)
      rw [hG₂ x hx hx0, hG₂ y hy h1.ge] at hxy
      exact hinj₂ x hx y hy hx0 h1.ge hxy
    · rw [hG₂ x hx hx0, hG₂ y hy hy0] at hxy
      exact hinj₂ x hx y hy hx0 hy0 hxy
  obtain ⟨hopen, hint⟩ := isOpen_image_and_isInteriorPoint (I := I) (by simp [hE]) hDo hGc hGi
  have hpD : ((0, 0, p 2) : ℝ × ℝ × ℝ) ∈ D := by
    refine ⟨⟨by norm_num, hp2, hΦ⟩, ?_⟩
    show j (Φ (α (0, p 2)), 0) ∈ Φ.target
    rw [hj0 _ 0 le_rfl]
    exact Φ.map_source hΦ
  have hGp : G (0, 0, p 2) = η p := by
    rw [hG₁ _ le_rfl]
    show η (annulusCoord p (0, 0, p 2)) = η p
    rw [annulusCoord_zero]
  refine ⟨mem_of_superset (hopen.mem_nhds ⟨_, hpD, hGp⟩) ?_, hGp ▸ hint _ hpD⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total x.1 0 with hx0 | hx0
  · rw [hG₁ x hx0]
    exact Or.inr (apply_mem_handle hP (hmem x hx hx0))
  · rw [hG₂ x hx hx0]
    exact Or.inl (hG₂N x)

end FurtherTheory.TwoHandle
