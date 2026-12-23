/-
A bordism of one two-handle seen along the orbits of a field with one zero.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.PairClass
import Canon.Lemmas.Manifold.TangentSection

/-!
# Fields on a bordism with one critical point

Let a field `T` on a four-manifold with boundary vanish at one point only and let every other
point be carried by it to one of two ends `M`, `N`, which have frames.  A field independent of `T`
is then read modulo `T` as a map to `ℝ × ℂ` along the orbits from either end.  Conversely maps on
the two ends, joined by a homotopy along the common exterior, give such a field: the orbit through
a point of the exterior spends its middle third on the homotopy.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.OrbitReading X Y T`: the orbits seen from one end.
* `FloerTheory.NegativeDefinite.SpinC.TraceModel X M N`: the two ends together.
* `FloerTheory.NegativeDefinite.SpinC.TraceModel.mixed`: the field of readings from both ends.
* `FloerTheory.NegativeDefinite.SpinC.TraceModel.glue`: the field of maps and a homotopy.
* `FloerTheory.NegativeDefinite.SpinC.TraceModel.gluedFields`: with `T`, as independent fields.
-/

open Module Set Filter Bundle FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The points that the orbits of `T` join to the end `Y`, with their feet and times, and their
tangent spaces modulo `T` read in a frame of `Y`. -/
structure OrbitReading (Y : Type) [TopologicalSpace Y]
    (T : ∀ x : X, TangentSpace (𝓡∂ 4) x) where
  /-- The points joined to the end. -/
  domain : Set X
  /-- They form an open set. -/
  isOpen_domain : IsOpen domain
  /-- The foot. -/
  base : X → Y
  /-- The time from the end. -/
  time : X → ℝ
  /-- The foot is continuous. -/
  continuousOn_base : ContinuousOn base domain
  /-- The time is continuous. -/
  continuousOn_time : ContinuousOn time domain
  /-- The time is not negative. -/
  time_nonneg : ∀ x ∈ domain, 0 ≤ time x
  /-- The point of a foot and a time. -/
  point : ℝ → Y → X
  /-- It is continuous where it is used. -/
  continuousOn_point : ContinuousOn (fun q : ℝ × Y => point q.1 q.2)
    {q | ∃ x ∈ domain, base x = q.2 ∧ q.1 ∈ Icc 0 (time x)}
  /-- It inverts foot and time. -/
  point_time : ∀ x ∈ domain, point (time x) (base x) = x
  /-- Earlier points of an orbit belong to it. -/
  point_mem : ∀ x ∈ domain, ∀ t ∈ Icc 0 (time x),
    point t (base x) ∈ domain ∧ base (point t (base x)) = base x ∧ time (point t (base x)) = t
  /-- Every point of the end is a foot. -/
  exists_foot : ∀ y, ∃ x ∈ domain, base x = y
  /-- Vectors of the end pushed along the orbit. -/
  push : ∀ x : X, (ℝ × ℂ) →L[ℝ] TangentSpace (𝓡∂ 4) x
  /-- Vectors read at the end modulo `T`. -/
  read : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] ℝ × ℂ
  /-- Pushing is continuous. -/
  continuousOn_push : ContinuousOn (fun q : X × ℝ × ℂ =>
    (⟨q.1, push q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X)) (domain ×ˢ univ)
  /-- Reading is continuous. -/
  continuousOn_read : ContinuousOn (fun w : TangentBundle (𝓡∂ 4) X => read w.1 w.2)
    (Bundle.TotalSpace.proj ⁻¹' domain)
  /-- Reading inverts pushing. -/
  read_push : ∀ x ∈ domain, ∀ u, read x (push x u) = u
  /-- The field itself reads as zero. -/
  read_T : ∀ x ∈ domain, read x (T x) = 0
  /-- Nothing else does. -/
  exists_eq_add : ∀ x ∈ domain, ∀ w, ∃ c : ℝ, w = push x (read x w) + c • T x

/-- A field with one zero and the readings of its orbits from two ends `M`, `N`. -/
structure TraceModel (M N : Type) [TopologicalSpace M] [TopologicalSpace N] where
  /-- The field. -/
  T : ∀ x : X, TangentSpace (𝓡∂ 4) x
  /-- Its zero. -/
  centre : X
  /-- The zero is interior. -/
  isInterior_centre : (𝓡∂ 4).IsInteriorPoint centre
  /-- The field is continuous elsewhere. -/
  continuousOn_T : ContinuousOn (fun x => (⟨x, T x⟩ : TangentBundle (𝓡∂ 4) X)) {centre}ᶜ
  /-- It is not zero elsewhere. -/
  T_ne_zero : ∀ x ≠ centre, T x ≠ 0
  /-- The orbits from `M`. -/
  lower : OrbitReading X M T
  /-- The orbits to `N`. -/
  upper : OrbitReading X N T
  /-- The centre is on neither. -/
  centre_notMem : centre ∉ lower.domain ∧ centre ∉ upper.domain
  /-- Every other point is on one. -/
  mem_or : ∀ x ≠ centre, x ∈ lower.domain ∨ x ∈ upper.domain
  /-- The feet of the orbits ending at the centre. -/
  core : Set M
  /-- The orbits from the other feet reach `N`. -/
  mem_upper_iff : ∀ x ∈ lower.domain, x ∈ upper.domain ↔ lower.base x ∉ core
  /-- The core is closed. -/
  isClosed_core : IsClosed core
  /-- The crossing of the exterior. -/
  across : M → N
  /-- The feet agree. -/
  base_eq : ∀ x ∈ lower.domain ∩ upper.domain, upper.base x = across (lower.base x)
  /-- The whole time of an orbit. -/
  length : M → ℝ
  /-- The times add up. -/
  time_add : ∀ x ∈ lower.domain ∩ upper.domain,
    lower.time x + upper.time x = length (lower.base x)
  /-- The whole time is positive. -/
  length_pos : ∀ y ∉ core, 0 < length y
  /-- It is continuous. -/
  continuousOn_length : ContinuousOn length coreᶜ
  /-- The whole orbit is seen from `M`. -/
  point_length : ∀ y ∉ core, ∀ t ∈ Icc 0 (length y), lower.point t y ∈ lower.domain ∧
    lower.base (lower.point t y) = y ∧ lower.time (lower.point t y) = t
  /-- Near the core the whole time is long. -/
  length_long : ∀ y ∈ core, ∀ n : ℝ, ∀ᶠ y' in 𝓝 y, y' ∉ core → n < length y'
  /-- The orbit of a point that only reaches `N` is long. -/
  length_long_upper : ∀ x ∈ upper.domain \ lower.domain, ∀ n : ℝ,
    ∀ᶠ x' in 𝓝 x, x' ∈ lower.domain → n < lower.time x'
  /-- The change of frame along the exterior. -/
  transfer : M → (ℝ × ℂ) →L[ℝ] ℝ × ℂ
  /-- It is continuous. -/
  continuousOn_transfer : ContinuousOn transfer coreᶜ
  /-- It compares the two readings. -/
  read_eq : ∀ x ∈ lower.domain ∩ upper.domain, ∀ w,
    upper.read x w = transfer (lower.base x) (lower.read x w)

variable {X}

namespace OrbitReading

variable {Y : Type} [TopologicalSpace Y] {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}
  (R : OrbitReading X Y T)

/-- A field with a reading other than zero is independent of `T`. -/
theorem linearIndependent {x : X} (hx : x ∈ R.domain) (hT : T x ≠ 0)
    {w : TangentSpace (𝓡∂ 4) x} (hw : R.read x w ≠ 0) : LinearIndependent ℝ ![T x, w] := by
  refine LinearIndependent.pair_iff.2 fun a c h => ?_
  have h' := congrArg (R.read x) h
  simp only [map_add, map_smul, R.read_T x hx, smul_zero, zero_add, map_zero] at h'
  obtain rfl := (smul_eq_zero.1 h').resolve_right hw
  rw [zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right hT, rfl⟩

/-- Pushing a continuous map is continuous. -/
theorem continuousAt_push {Z : Type*} [TopologicalSpace Z] {b : Z → X} {u : Z → ℝ × ℂ} {z : Z}
    (hb : ContinuousAt b z) (hu : ContinuousAt u z) (hz : b z ∈ R.domain) :
    ContinuousAt (fun z => (⟨b z, R.push (b z) (u z)⟩ : TangentBundle (𝓡∂ 4) X)) z :=
  (R.continuousOn_push.continuousAt (x := (b z, u z))
    ((R.isOpen_domain.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).comp
    (f := fun z => (b z, u z)) (hb.prodMk hu)

end OrbitReading

namespace TraceModel

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (D : TraceModel X M N)

/-- The homotopy parameter of a point of a whole orbit: zero on the first third, one on the
last. -/
def phase (x : X) : ℝ :=
  max 0 (min 1 (3 * D.lower.time x / D.length (D.lower.base x) - 1))

/-- The parameter lies in the unit interval. -/
theorem phase_mem (x : X) : D.phase x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Over the exterior the parameter is continuous. -/
theorem continuousAt_phase {x : X} (hl : x ∈ D.lower.domain) (hu : x ∈ D.upper.domain) :
    ContinuousAt D.phase x := by
  have hb := D.lower.continuousOn_base.continuousAt (D.lower.isOpen_domain.mem_nhds hl)
  have hc : D.lower.base x ∉ D.core := (D.mem_upper_iff x hl).1 hu
  have hL := (D.continuousOn_length.continuousAt (D.isClosed_core.isOpen_compl.mem_nhds hc)).comp hb
  exact continuousAt_const.max (continuousAt_const.min (((continuousAt_const.mul
    (D.lower.continuousOn_time.continuousAt (D.lower.isOpen_domain.mem_nhds hl))).div hL
      (D.length_pos _ hc).ne').sub continuousAt_const))

/-- Near a point that only joins `M` the parameter is zero. -/
theorem eventually_phase_eq_zero {x : X} (hl : x ∈ D.lower.domain) (hu : x ∉ D.upper.domain) :
    ∀ᶠ x' in 𝓝 x, x' ∈ D.lower.domain ∧ (x' ∈ D.upper.domain → D.phase x' = 0) := by
  have hc : D.lower.base x ∈ D.core := by_contra fun h => hu ((D.mem_upper_iff x hl).2 h)
  have hn := D.lower.isOpen_domain.mem_nhds hl
  have hb := D.lower.continuousOn_base.continuousAt hn
  filter_upwards [hn, hb.eventually (D.length_long _ hc (3 * (D.lower.time x + 1))),
    (D.lower.continuousOn_time.continuousAt hn).eventually (eventually_lt_nhds (lt_add_one _))]
    with x' hl' hlong htime
  refine ⟨hl', fun hu' => max_eq_left ((min_le_right _ _).trans ?_)⟩
  have hc' := (D.mem_upper_iff x' hl').1 hu'
  rw [sub_nonpos, div_le_one (D.length_pos _ hc')]
  linarith [hlong hc']

/-- Near a point that only joins `N` the parameter is one. -/
theorem eventually_phase_eq_one {x : X} (hu : x ∈ D.upper.domain) (hl : x ∉ D.lower.domain) :
    ∀ᶠ x' in 𝓝 x, x' ∈ D.upper.domain ∧ (x' ∈ D.lower.domain → D.phase x' = 1) := by
  have hn := D.upper.isOpen_domain.mem_nhds hu
  filter_upwards [hn, D.length_long_upper x ⟨hu, hl⟩ (2 * (D.upper.time x + 1)),
    (D.upper.continuousOn_time.continuousAt hn).eventually (eventually_lt_nhds (lt_add_one _))]
    with x' hu' hlong htime
  refine ⟨hu', fun hl' => ?_⟩
  have h1 := D.time_add x' ⟨hl', hu'⟩
  have hc' := (D.mem_upper_iff x' hl').1 hu'
  have : 2 ≤ 3 * D.lower.time x' / D.length (D.lower.base x') := by
    rw [le_div_iff₀ (D.length_pos _ hc')]
    linarith [hlong hl']
  rw [phase, min_eq_left (by linarith), max_eq_right zero_le_one]

open Classical in
/-- The field with the values `u` seen from `M` and `u'` seen from `N`, passing from the one to the
other in the middle of the whole orbits. -/
def mixed (x : X) (u u' : ℝ × ℂ) : TangentSpace (𝓡∂ 4) x :=
  if x ∈ D.lower.domain then
    if x ∈ D.upper.domain then
      (1 - D.phase x) • D.lower.push x u + D.phase x • D.upper.push x u'
    else D.lower.push x u
  else D.upper.push x u'

/-- A mixed field is read from `M` as its value there. -/
theorem read_mixed {x : X} (hl : x ∈ D.lower.domain) {u u' : ℝ × ℂ}
    (h : x ∈ D.upper.domain → u' = D.transfer (D.lower.base x) u) :
    D.lower.read x (D.mixed x u u') = u := by
  by_cases hu : x ∈ D.upper.domain
  · rw [mixed, if_pos hl, if_pos hu, h hu]
    obtain ⟨c, hc⟩ := D.upper.exists_eq_add x hu (D.lower.push x u)
    rw [D.read_eq x ⟨hl, hu⟩, D.lower.read_push x hl] at hc
    have e := congrArg (D.lower.read x) hc
    rw [map_add, map_smul, D.lower.read_T x hl, smul_zero, add_zero,
      D.lower.read_push x hl] at e
    rw [map_add, map_smul, map_smul, D.lower.read_push x hl, ← e]
    module
  · rw [mixed, if_pos hl, if_neg hu, D.lower.read_push x hl]

/-- A mixed field of values without zeros is independent of `T`. -/
theorem linearIndependent_mixed {x : X} (hx : x ≠ D.centre) {u u' : ℝ × ℂ}
    (h : x ∈ D.lower.domain → x ∈ D.upper.domain → u' = D.transfer (D.lower.base x) u)
    (h0 : x ∈ D.lower.domain → u ≠ 0) (h0' : x ∉ D.lower.domain → u' ≠ 0) :
    LinearIndependent ℝ ![D.T x, D.mixed x u u'] := by
  by_cases hl : x ∈ D.lower.domain
  · refine D.lower.linearIndependent hl (D.T_ne_zero x hx) ?_
    rw [D.read_mixed hl (h hl)]
    exact h0 hl
  · have hu := (D.mem_or x hx).resolve_left hl
    refine D.upper.linearIndependent hu (D.T_ne_zero x hx) ?_
    rw [mixed, if_neg hl, D.upper.read_push x hu]
    exact h0' hl

/-- **A mixed field of continuous values is continuous.** -/
theorem continuousAt_mixed {Z : Type*} [TopologicalSpace Z] {b : Z → X} {u u' : Z → ℝ × ℂ}
    {z : Z} (hb : ContinuousAt b z) (hz : b z ≠ D.centre)
    (hu : b z ∈ D.lower.domain → ContinuousAt u z)
    (hu' : b z ∈ D.upper.domain → ContinuousAt u' z) :
    ContinuousAt (fun z => (⟨b z, D.mixed (b z) (u z) (u' z)⟩ : TangentBundle (𝓡∂ 4) X)) z := by
  by_cases hl : b z ∈ D.lower.domain
  · have hpl := D.lower.continuousAt_push hb (hu hl) hl
    by_cases hr : b z ∈ D.upper.domain
    · have hphase : ContinuousAt (fun z => D.phase (b z)) z :=
        (D.continuousAt_phase hl hr).comp hb
      have hmix : ContinuousAt (fun z => (⟨b z, (1 - D.phase (b z)) • D.lower.push (b z) (u z) +
          D.phase (b z) • D.upper.push (b z) (u' z)⟩ : TangentBundle (𝓡∂ 4) X)) z := by
        rw [← continuousWithinAt_univ]
        exact Manifold.continuousWithinAt_tangent_smul_add_smul hpl.continuousWithinAt
          (D.upper.continuousAt_push hb (hu' hr) hr).continuousWithinAt
          (continuousAt_const.sub hphase).continuousWithinAt hphase.continuousWithinAt
      refine hmix.congr ?_
      filter_upwards [hb.preimage_mem_nhds (D.lower.isOpen_domain.mem_nhds hl),
        hb.preimage_mem_nhds (D.upper.isOpen_domain.mem_nhds hr)] with w hwl hwr
      rw [mixed, if_pos (mem_preimage.1 hwl), if_pos (mem_preimage.1 hwr)]
    · refine hpl.congr ?_
      filter_upwards [hb.eventually (D.eventually_phase_eq_zero hl hr)] with w ⟨hwl, hw⟩
      rw [mixed, if_pos hwl]
      by_cases hwr : b w ∈ D.upper.domain
      · rw [if_pos hwr, hw hwr, zero_smul, add_zero, sub_zero, one_smul]
      · rw [if_neg hwr]
  · have hr := (D.mem_or _ hz).resolve_left hl
    refine (D.upper.continuousAt_push hb (hu' hr) hr).congr ?_
    filter_upwards [hb.eventually (D.eventually_phase_eq_one hr hl)] with w ⟨hwr, hw⟩
    rw [mixed]
    by_cases hwl : b w ∈ D.lower.domain
    · rw [if_pos hwl, if_pos hwr, hw hwl, sub_self, zero_smul, one_smul, zero_add]
    · rw [if_neg hwl]

open Classical in
/-- The values seen from `M` of a map there and a homotopy along the exterior. -/
def lowerValue (a : M → ℝ × ℂ) (H : ℝ → M → ℝ × ℂ) (x : X) : ℝ × ℂ :=
  if x ∈ D.upper.domain then H (D.phase x) (D.lower.base x) else a (D.lower.base x)

open Classical in
/-- The values seen from `N` of a map there and a homotopy along the exterior. -/
def upperValue (b : N → ℝ × ℂ) (H : ℝ → M → ℝ × ℂ) (x : X) : ℝ × ℂ :=
  if x ∈ D.lower.domain then D.transfer (D.lower.base x) (H (D.phase x) (D.lower.base x))
  else b (D.upper.base x)

/-- The field of maps `a` on `M`, `b` on `N` and a homotopy `H` along the exterior. -/
def glue (a : M → ℝ × ℂ) (b : N → ℝ × ℂ) (H : ℝ → M → ℝ × ℂ) (x : X) : TangentSpace (𝓡∂ 4) x :=
  D.mixed x (D.lowerValue a H x) (D.upperValue b H x)

/-- Maps on the ends and a homotopy along the exterior, without zeros off the points `P`, which
lie over the open interval. -/
structure JoinData (P : Set (ℝ × M)) where
  /-- The map on `M`. -/
  lowerMap : M → ℝ × ℂ
  /-- The map on `N`. -/
  upperMap : N → ℝ × ℂ
  /-- The homotopy. -/
  joining : ℝ → M → ℝ × ℂ
  /-- The map on `M` is continuous. -/
  continuous_lowerMap : Continuous lowerMap
  /-- The map on `N` is continuous. -/
  continuous_upperMap : Continuous upperMap
  /-- The points lie over the open interval. -/
  mem_Ioo : ∀ q ∈ P, q.1 ∈ Ioo (0 : ℝ) 1
  /-- The homotopy is continuous off the points. -/
  continuousOn_joining : ContinuousOn (fun q : ℝ × M => joining q.1 q.2)
    ((Icc 0 1 ×ˢ D.coreᶜ) \ P)
  /-- The map on `M` has no zero. -/
  lowerMap_ne_zero : ∀ y, lowerMap y ≠ 0
  /-- The map on `N` has no zero. -/
  upperMap_ne_zero : ∀ y, upperMap y ≠ 0
  /-- The homotopy has no zero off the points. -/
  joining_ne_zero : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ D.coreᶜ) \ P, joining q.1 q.2 ≠ 0
  /-- It begins at the map on `M`. -/
  joining_zero : ∀ y ∉ D.core, joining 0 y = lowerMap y
  /-- It ends at the map on `N`. -/
  joining_one : ∀ y ∉ D.core, D.transfer y (joining 1 y) = upperMap (D.across y)

variable {D}

/-- The point of a whole orbit at a parameter. -/
def phasePoint (D : TraceModel X M N) (q : ℝ × M) : X :=
  D.lower.point ((1 + q.1) * D.length q.2 / 3) q.2

/-- A parameter strictly between zero and one determines the point of its orbit. -/
theorem eq_phasePoint {x : X} (hl : x ∈ D.lower.domain) (hu : x ∈ D.upper.domain)
    (h : D.phase x ∈ Ioo (0 : ℝ) 1) : x = D.phasePoint (D.phase x, D.lower.base x) := by
  have hc := (D.mem_upper_iff x hl).1 hu
  have hL := D.length_pos _ hc
  have h' : D.phase x = 3 * D.lower.time x / D.length (D.lower.base x) - 1 := by
    unfold phase at h ⊢
    rcases le_total (3 * D.lower.time x / D.length (D.lower.base x) - 1) 0 with h0 | h0
    · rw [max_eq_left ((min_le_right _ _).trans h0)] at h
      exact absurd h.1 (lt_irrefl _)
    rcases le_total 1 (3 * D.lower.time x / D.length (D.lower.base x) - 1) with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one] at h
      exact absurd h.2 (lt_irrefl _)
    · rw [min_eq_right h1, max_eq_right h0]
  rw [phasePoint, h']
  refine (congrArg (fun t => D.lower.point t (D.lower.base x)) ?_).symm.trans
    (D.lower.point_time x hl) |>.symm
  field_simp
  ring

variable {P : Finset (ℝ × M)} (F : D.JoinData (P : Set (ℝ × M)))


open Classical in
/-- The reading of a glued field from `M`, off the singular points. -/
theorem read_glue_lower {x : X} (hl : x ∈ D.lower.domain) :
    D.lower.read x (D.glue F.lowerMap F.upperMap F.joining x) =
      if x ∈ D.upper.domain then F.joining (D.phase x) (D.lower.base x)
      else F.lowerMap (D.lower.base x) :=
  D.read_mixed hl fun hu => by rw [upperValue, if_pos hl, lowerValue, if_pos hu]

/-- A glued field is continuous and independent of `T` off the centre and the singular points. -/
theorem glue_spec [T1Space M] {x : X} (hx : x ≠ D.centre)
    (hP : ∀ q ∈ P, q.2 ∉ D.core → x ≠ D.phasePoint q) :
    ContinuousAt (fun x => (⟨x, D.glue F.lowerMap F.upperMap F.joining x⟩ :
        TangentBundle (𝓡∂ 4) X)) x ∧
      LinearIndependent ℝ ![D.T x, D.glue F.lowerMap F.upperMap F.joining x] := by
  have hmem : x ∈ D.lower.domain → x ∈ D.upper.domain → (D.phase x, D.lower.base x) ∈
      (Icc (0 : ℝ) 1 ×ˢ D.coreᶜ) \ (P : Set (ℝ × M)) := fun hl hu =>
    ⟨⟨D.phase_mem x, (D.mem_upper_iff x hl).1 hu⟩, fun h =>
      hP _ h ((D.mem_upper_iff x hl).1 hu) (eq_phasePoint hl hu (F.mem_Ioo _ h))⟩
  have hH : x ∈ D.lower.domain → x ∈ D.upper.domain →
      ContinuousAt (fun z => F.joining (D.phase z) (D.lower.base z)) x := fun hl hu => by
    have hbase := D.lower.continuousOn_base.continuousAt (D.lower.isOpen_domain.mem_nhds hl)
    have hpair := (D.continuousAt_phase hl hu).prodMk hbase
    have hopen : IsOpen ((univ ×ˢ D.coreᶜ) \ (P : Set (ℝ × M))) :=
      (isOpen_univ.prod D.isClosed_core.isOpen_compl).sdiff P.finite_toSet.isClosed
    refine (F.continuousOn_joining _ (hmem hl hu)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hpair, ?_⟩)
    filter_upwards [hpair.preimage_mem_nhds
      (hopen.mem_nhds ⟨⟨mem_univ _, (hmem hl hu).1.2⟩, (hmem hl hu).2⟩)] with z hz
    exact ⟨⟨D.phase_mem z, hz.1.2⟩, hz.2⟩
  refine ⟨D.continuousAt_mixed continuousAt_id hx (fun hl => ?_) fun hu => ?_,
    D.linearIndependent_mixed hx (fun hl hu => by rw [upperValue, if_pos hl, lowerValue, if_pos hu])
      (fun hl => ?_) fun hl => ?_⟩
  · have hbase := D.lower.continuousOn_base.continuousAt (D.lower.isOpen_domain.mem_nhds hl)
    by_cases hu : x ∈ D.upper.domain
    · refine (hH hl hu).congr ?_
      filter_upwards [D.upper.isOpen_domain.mem_nhds hu] with z hz
      rw [lowerValue, if_pos hz]
    · refine (F.continuous_lowerMap.continuousAt.comp hbase).congr ?_
      filter_upwards [D.eventually_phase_eq_zero hl hu] with z ⟨hzl, hz⟩
      by_cases hzu : z ∈ D.upper.domain
      · rw [lowerValue, if_pos hzu, hz hzu, F.joining_zero _ ((D.mem_upper_iff z hzl).1 hzu)]
        rfl
      · rw [lowerValue, if_neg hzu]
        rfl
  · have hbase := D.upper.continuousOn_base.continuousAt (D.upper.isOpen_domain.mem_nhds hu)
    by_cases hl : x ∈ D.lower.domain
    · refine (((D.continuousOn_transfer.continuousAt (D.isClosed_core.isOpen_compl.mem_nhds
        ((D.mem_upper_iff x hl).1 hu))).comp
        (D.lower.continuousOn_base.continuousAt (D.lower.isOpen_domain.mem_nhds hl))).clm_apply
        (hH hl hu)).congr ?_
      filter_upwards [D.lower.isOpen_domain.mem_nhds hl] with z hz
      rw [upperValue, if_pos hz]
      rfl
    · refine (F.continuous_upperMap.continuousAt.comp hbase).congr ?_
      filter_upwards [D.eventually_phase_eq_one hu hl] with z ⟨hzu, hz⟩
      by_cases hzl : z ∈ D.lower.domain
      · rw [upperValue, if_pos hzl, hz hzl, F.joining_one _ ((D.mem_upper_iff z hzl).1 hzu),
          ← D.base_eq z ⟨hzl, hzu⟩]
        rfl
      · rw [upperValue, if_neg hzl]
        rfl
  · unfold lowerValue
    split
    · next hu => exact F.joining_ne_zero _ (hmem hl hu)
    · exact F.lowerMap_ne_zero _
  · rw [upperValue, if_neg hl]
    exact F.upperMap_ne_zero _

open Classical in
/-- **The independent fields of maps and a homotopy.** -/
def gluedFields [T1Space M]
    (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)) :
    IndependentFields X where
  points := insert D.centre ((P.filter fun q => q.2 ∉ D.core).image D.phasePoint)
  isInterior p hp := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with rfl | ⟨y, ⟨hy, hy'⟩, rfl⟩
    exacts [D.isInterior_centre, hP y hy hy']
  fst := D.T
  snd := D.glue F.lowerMap F.upperMap F.joining
  continuousOn_fst := D.continuousOn_T.mono (compl_subset_compl.2 (by simp))
  continuousOn_snd x hx := by
    simp only [Finset.coe_insert, Finset.coe_image, mem_compl_iff, mem_insert_iff, mem_image,
      Finset.coe_filter, mem_ofPred_eq, not_or, not_exists, not_and] at hx
    exact ((glue_spec F hx.1 fun y hy hy' h => hx.2 y ⟨hy, hy'⟩ h.symm).1).continuousWithinAt
  independent x hx := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, not_or, not_exists,
      not_and] at hx
    exact (glue_spec F hx.1 fun y hy hy' h => hx.2 y ⟨hy, hy'⟩ h.symm).2

end TraceModel

end FloerTheory.NegativeDefinite.SpinC

end
