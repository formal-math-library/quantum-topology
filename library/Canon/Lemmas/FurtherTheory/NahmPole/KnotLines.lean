/-
Parallel and crossing lines in the boundary of the half space.
-/
import Canon.Lemmas.StatementNotions.NahmPole.KnotCircles

/-!
# Lines in the boundary of the half space

The lines `x¹ = 0, x² = a, y = 0` parallel to the axis are closed and connected, lie in the
boundary, and are straightened by translations of the standard chart, cut off at distance `1/2`.
Two crossing lines are straightened by no chart at their common point, and an open half of the
axis is straight in the standard chart cut off at `x⁰ = 0`, but is not closed.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.KnotLines

open Set Filter HalfSpace KnotCircles
open scoped Manifold ContDiff Topology

/-- The line `x¹ = 0, x² = a, y = 0`. -/
def line (a : ℝ) : Set Half := {q | co q 1 = 0 ∧ co q 2 = a ∧ co q 3 = 0}

/-- The point `(s, 0, a, 0)` of such a line. -/
def point (a s : ℝ) : Half := pt ![s, 0, a, 0]

theorem co_point (a s : ℝ) : co (point a s) = ![s, 0, a, 0] := co_pt (by simp)

theorem point_mem_line (a s : ℝ) : point a s ∈ line a := by simp [line, co_point]

theorem line_zero : line 0 = axis := rfl

theorem continuous_point (a : ℝ) : Continuous (point a) :=
  (contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
    (continuous_pi fun μ => by fin_cases μ <;> simp <;> fun_prop)
    fun s => mem_domain_chart.2 (by simp)

theorem point_co {a : ℝ} {q : Half} (hq : q ∈ line a) : point a (co q 0) = q := by
  refine (congrArg (param chart) (funext fun μ => ?_)).trans (pt_co q)
  fin_cases μ
  exacts [rfl, hq.1.symm, hq.2.1.symm, hq.2.2.symm]

theorem line_eq_range (a : ℝ) : line a = range (point a) :=
  ext fun q => ⟨fun hq => ⟨co q 0, point_co hq⟩, by rintro ⟨s, rfl⟩; exact point_mem_line a s⟩

theorem continuous_co_apply (μ : Fin 4) : Continuous fun q : Half => co q μ :=
  (continuous_apply μ).comp continuous_co

theorem isClosed_line (a : ℝ) : IsClosed (line a) :=
  (isClosed_eq (continuous_co_apply 1) continuous_const).inter
    ((isClosed_eq (continuous_co_apply 2) continuous_const).inter
      (isClosed_eq (continuous_co_apply 3) continuous_const))

theorem isConnected_line (a : ℝ) : IsConnected (line a) :=
  line_eq_range a ▸ isConnected_range (continuous_point a)

theorem isClosed_circle (r : ℝ) : IsClosed (circle r) :=
  (isClosed_eq (((continuous_co_apply 0).pow 2).add ((continuous_co_apply 1).pow 2))
    continuous_const).inter ((isClosed_eq (continuous_co_apply 2) continuous_const).inter
      (isClosed_eq (continuous_co_apply 3) continuous_const))

/-- A point of height zero is a boundary point. -/
theorem mem_boundary {q : Half} (hq : co q 3 = 0) : q ∈ (𝓡∂ 4).boundary Half := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, ← pt_co q,
    param_mem_interior_iff chart_mem_maximalAtlas (coords_mem_domain (mem_source_chart q)),
    show coords chart q 3 = 0 from hq]
  exact lt_irrefl 0

theorem line_subset_boundary (a : ℝ) : line a ⊆ (𝓡∂ 4).boundary Half :=
  fun _ hq => mem_boundary hq.2.2

/-! ### Translations -/

/-- The translation by `-a` along `x²`. -/
def shift (a : ℝ) (z : Coord) : Coord := ![z 0, z 1, z 2 - a, z 3]

theorem shift_three (a : ℝ) (z : Coord) : shift a z 3 = z 3 := rfl

theorem contDiff_shift (a : ℝ) : ContDiff ℝ ∞ (shift a) :=
  contDiff_pi.2 fun μ => by fin_cases μ <;> simp [shift] <;> fun_prop

theorem shift_shift (a : ℝ) (z : Coord) : shift (-a) (shift a z) = z := by
  funext μ; fin_cases μ <;> simp [shift]

/-- The translation as a homeomorphism of the half space. -/
def shiftModel (a : ℝ) : Half ≃ₜ Half where
  toFun q := pt (shift a (co q))
  invFun q := pt (shift (-a) (co q))
  left_inv q := by
    dsimp only
    rw [co_pt (by simpa [shift_three] using co_three_nonneg q), shift_shift, pt_co]
  right_inv q := by
    dsimp only
    conv_lhs => rw [co_pt (z := shift (-a) (co q)) (by simpa [shift_three] using co_three_nonneg q)]
    have := shift_shift (-a) (co q)
    rw [neg_neg] at this
    rw [this, pt_co]
  continuous_toFun := (contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
    ((contDiff_shift a).continuous.comp continuous_co)
    fun q => mem_domain_chart.2 (by simpa [shift_three] using co_three_nonneg q)
  continuous_invFun := (contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
    ((contDiff_shift (-a)).continuous.comp continuous_co)
    fun q => mem_domain_chart.2 (by simpa [shift_three] using co_three_nonneg q)

/-- The points at height `|x² - a| < 1/2` from the line. -/
def strip (a : ℝ) : Set Half := {q | |co q 2 - a| < 1 / 2}

theorem isOpen_strip (a : ℝ) : IsOpen (strip a) :=
  isOpen_lt ((continuous_co_apply 2).sub continuous_const).abs continuous_const

/-- The translated chart on the strip. -/
def lineChart (a : ℝ) : OpenPartialHomeomorph Half (EuclideanHalfSpace 4) :=
  (shiftModel a).toOpenPartialHomeomorph.restrOpen (strip a) (isOpen_strip a)

theorem source_lineChart (a : ℝ) : (lineChart a).source = strip a := by simp [lineChart]

theorem coords_lineChart (a : ℝ) (q : Half) : coords (lineChart a) q = shift a (co q) := by
  change co (shiftModel a q) = _
  exact co_pt (by simpa [shift_three] using co_three_nonneg q)

theorem lineChart_mem_maximalAtlas (a : ℝ) :
    lineChart a ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half := by
  have key : ∀ b : ℝ, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun q : Half => pt (shift b (co q)) := fun b =>
    (contMDiffOn_param chart_mem_maximalAtlas).comp_contMDiff
      ((contDiff_shift b).contMDiff.comp
        (contMDiffOn_univ.1 ((contMDiffOn_coords chart_mem_maximalAtlas).mono
          fun q _ => mem_source_chart q)))
      fun q => mem_domain_chart.2 (by simpa [shift_three] using co_three_nonneg q)
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (key a).contMDiffOn
    (key (-a)).contMDiffOn

theorem isStraightAlong_lineChart (a : ℝ) : IsStraightAlong (lineChart a) (line a) := by
  intro q _
  simp [coords_lineChart, line, shift, sub_eq_zero]

theorem point_mem_strip (a s : ℝ) : point a s ∈ strip a := by simp [strip, co_point]

theorem mem_strip_of_mem_line {a : ℝ} {q : Half} (hq : q ∈ line a) : q ∈ strip a := by
  rw [← point_co hq]; exact point_mem_strip a _

/-- The strip of a line misses every line at distance at least one half. -/
theorem disjoint_strip_line {a b : ℝ} (hab : 1 / 2 ≤ |b - a|) : Disjoint (strip a) (line b) :=
  disjoint_left.2 fun q hq hq' => by
    rw [strip, mem_ofPred_eq, hq'.2.1] at hq
    linarith

/-- The distance to a line. -/
def lineDist (a : ℝ) (q : Half) : ℝ :=
  Real.sqrt (co q 1 ^ 2 + (co q 2 - a) ^ 2 + co q 3 ^ 2)

theorem continuous_lineDist (a : ℝ) : Continuous (lineDist a) :=
  ((((continuous_co_apply 1).pow 2).add (((continuous_co_apply 2).sub continuous_const).pow 2)).add
    ((continuous_co_apply 3).pow 2)).sqrt

theorem lineDist_eq_zero_iff (a : ℝ) (q : Half) : lineDist a q = 0 ↔ q ∈ line a := by
  rw [lineDist, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), pow_eq_zero_iff two_ne_zero,
    pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero, and_assoc]
  rfl

/-- On the strip of one of the lines at `0` and `1` its distance is the smaller one. -/
theorem lineDist_le {a b : ℝ} (hab : |b - a| = 1) {q : Half} (hq : q ∈ strip a) :
    lineDist a q ≤ lineDist b q := by
  refine Real.sqrt_le_sqrt ?_
  have h1 : |co q 2 - a| ≤ |co q 2 - b| := by
    have := abs_sub_le b (co q 2) a
    rw [abs_sub_comm b (co q 2)] at this
    have hq' : |co q 2 - a| < 1 / 2 := hq
    linarith
  nlinarith [abs_nonneg (co q 2 - a), sq_abs (co q 2 - a), sq_abs (co q 2 - b)]

/-! ### An open half of the axis -/

/-- The open half `x⁰ > 0` of the axis. -/
def ray : Set Half := {q | 0 < co q 0} ∩ axis

theorem ray_eq_image : ray = point 0 '' Ioi 0 := by
  ext q
  constructor
  · rintro ⟨h, hq⟩
    exact ⟨co q 0, h, point_co (a := 0) hq⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by simpa [co_point] using hs, point_mem_line 0 s⟩

theorem not_isClosed_ray : ¬ IsClosed ray := fun h => by
  have h0 : point 0 0 ∈ closure ray := by
    rw [ray_eq_image]
    exact image_closure_subset_closure_image (continuous_point 0)
      ⟨0, by rw [closure_Ioi]; exact self_mem_Ici, rfl⟩
  simpa [ray, co_point] using h.closure_subset h0

/-! ### Crossing lines -/

/-- The line `x⁰ = x² = y = 0`, crossing the axis at the origin. -/
def crossLine : Set Half := {q | co q 0 = 0 ∧ co q 2 = 0 ∧ co q 3 = 0}

/-- The point `(0, s, 0, 0)` of the crossing line. -/
def crossPoint (s : ℝ) : Half := pt ![0, s, 0, 0]

theorem co_crossPoint (s : ℝ) : co (crossPoint s) = ![0, s, 0, 0] := co_pt (by simp)

theorem continuous_crossPoint : Continuous crossPoint :=
  (contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
    (continuous_pi fun μ => by fin_cases μ <;> simp <;> fun_prop)
    fun s => mem_domain_chart.2 (by simp)

theorem crossPoint_zero : crossPoint 0 = point 0 0 := rfl

/-- No chart makes the two crossing lines one axis. -/
theorem not_isStraightAlong_cross {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (h0 : point 0 0 ∈ φ.source) :
    ¬ IsStraightAlong φ (axis ∪ crossLine) := by
  intro hS
  have hcont : ContinuousOn (fun q => coords φ q 0) φ.source :=
    (continuous_apply 0).comp_continuousOn (contMDiffOn_coords hφ).continuousOn
  set u : ℝ → ℝ := fun s => coords φ (point 0 s) 0 with hu
  set v : ℝ → ℝ := fun s => coords φ (crossPoint s) 0 with hv
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((φ.open_source.preimage (continuous_point 0)).inter
      (φ.open_source.preimage continuous_crossPoint)) 0 ⟨h0, show crossPoint 0 ∈ φ.source by
      rwa [crossPoint_zero]⟩
  have hsrc : ∀ {s}, s ∈ Icc (-(δ / 2)) (δ / 2) →
      point 0 s ∈ φ.source ∧ crossPoint s ∈ φ.source := fun {s} hs =>
    hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt];
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hzero : ∀ {q}, q ∈ φ.source → q ∈ axis ∪ crossLine →
      ∀ {q'}, q' ∈ φ.source → q' ∈ axis ∪ crossLine → coords φ q 0 = coords φ q' 0 → q = q' := by
    intro q hq hqS q' hq' hqS' h
    rw [← param_coords hq, ← param_coords hq']
    obtain ⟨a1, a2, a3⟩ := (hS q hq).1 hqS
    obtain ⟨b1, b2, b3⟩ := (hS q' hq').1 hqS'
    refine congrArg _ (funext fun μ => ?_)
    fin_cases μ
    exacts [h, a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm]
  have hcr : ∀ s, crossPoint s ∈ axis ∪ crossLine := fun s =>
    .inr (by simp [crossLine, co_crossPoint])
  have hax : ∀ s, point 0 s ∈ axis ∪ crossLine := fun s => .inl (point_mem_line 0 s)
  have hinj : InjOn u (Icc (-(δ / 2)) (δ / 2)) := fun s hs s' hs' h => by
    have := congrArg (fun q => co q 0) (hzero (hsrc hs).1 (hax s) (hsrc hs').1 (hax s') h)
    simpa [co_point] using this
  have huc : ContinuousOn u (Icc (-(δ / 2)) (δ / 2)) :=
    hcont.comp (continuous_point 0).continuousOn fun s hs => (hsrc hs).1
  have hvc : ContinuousAt v 0 :=
    (hcont.continuousAt (φ.open_source.mem_nhds (by rwa [crossPoint_zero]))).comp
      continuous_crossPoint.continuousAt
  have hm : (0 : ℝ) ∈ Ioo (-(δ / 2)) (δ / 2) := ⟨by linarith, half_pos hδ⟩
  have hlim : Tendsto v (𝓝 0) (𝓝 (u 0)) := by
    rw [show u 0 = v 0 by simp [hu, hv, crossPoint_zero]]
    exact hvc
  have hnhds : u '' Icc (-(δ / 2)) (δ / 2) ∈ 𝓝 (u 0) := by
    have hle : -(δ / 2) ≤ δ / 2 := by linarith
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hle huc hinj with hmono | hanti
    · refine mem_of_superset (Icc_mem_nhds (hmono (left_mem_Icc.2 hle)
        (Ioo_subset_Icc_self hm) hm.1) (hmono (Ioo_subset_Icc_self hm) (right_mem_Icc.2 hle) hm.2))
        (intermediate_value_Icc hle huc)
    · refine mem_of_superset (Icc_mem_nhds (hanti (Ioo_subset_Icc_self hm) (right_mem_Icc.2 hle)
        hm.2) (hanti (left_mem_Icc.2 hle) (Ioo_subset_Icc_self hm) hm.1))
        (intermediate_value_Icc' hle huc)
  obtain ⟨s, ⟨hs, hsI⟩, hs0⟩ : ∃ s, (v s ∈ u '' Icc (-(δ / 2)) (δ / 2) ∧
      s ∈ Icc (-(δ / 2)) (δ / 2)) ∧ s ≠ 0 := by
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), v s ∈ u '' Icc (-(δ / 2)) (δ / 2) ∧
        s ∈ Icc (-(δ / 2)) (δ / 2) := nhdsWithin_le_nhds
      ((hlim.eventually hnhds).and (Icc_mem_nhds hm.1 hm.2))
    exact (hev.and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, hrs⟩ := hs
  have := congrArg (fun q => co q 1) (hzero (hsrc hr).1 (hax r) (hsrc hsI).2 (hcr s) hrs)
  simp [co_point, co_crossPoint] at this
  exact hs0 this.symm

/-! ### Directions along the axis -/

/-- The unit vector along the axis, as a direction of each component of a family. -/
def alongAxis (k : ℕ) : Fin k → (x : Half) → TangentSpace (𝓡∂ 4) x :=
  fun _ _ => reorder (Pi.single 0 1)

/-- The unit vector along the axis that points away from the origin: no direction of the axis. -/
def awayFromOrigin (k : ℕ) : Fin k → (x : Half) → TangentSpace (𝓡∂ 4) x :=
  fun _ x => if co x 0 < 0 then -reorder (Pi.single 0 1) else reorder (Pi.single 0 1)

/-- In the standard chart the direction of the axis is the first coordinate vector. -/
theorem alongAxis_eq_frame {k : ℕ} (j : Fin k) {z : Coord} (hz : 0 ≤ z 3) :
    alongAxis k j (param chart z) = frame chart z 0 :=
  (frame_chart hz 0).symm

/-- Everywhere the direction away from the origin is a non-zero multiple of the first coordinate
vector of the standard chart. -/
theorem exists_ne_zero_awayFromOrigin {k : ℕ} (j : Fin k) {z : Coord} (hz : 0 ≤ z 3) :
    ∃ c : ℝ, c ≠ 0 ∧ awayFromOrigin k j (param chart z) = c • frame chart z 0 := by
  suffices e : ∃ c : ℝ, c ≠ 0 ∧ (if co (param chart z) 0 < 0 then -reorder (Pi.single 0 1)
      else reorder (Pi.single 0 1) : EuclideanSpace ℝ (Fin 4)) = c • reorder (Pi.single 0 1) by
    obtain ⟨c, hc, e⟩ := e
    exact ⟨c, hc, e.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => c • v)
      (frame_chart hz 0).symm)⟩
  by_cases h : co (param chart z) 0 < 0
  · exact ⟨-1, by norm_num, by simp [h]⟩
  · exact ⟨1, one_ne_zero, by simp [h]⟩

/-- **No chart along the axis follows the direction away from the origin.** -/
theorem false_of_awayFromOrigin {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (hx : param chart 0 ∈ φ.source)
    (hK : IsStraightAlong φ axis)
    (h : ∀ z ∈ domain φ, param φ z ∈ axis →
      ∃ c : ℝ, 0 < c ∧ awayFromOrigin 1 0 (param φ z) = c • frame φ z 0) : False := by
  set J : Coord → ℝ := fun z => fderivWithin ℝ (coords chart ∘ param φ) (domain φ) z
    (Pi.single 0 1) 0 with hJ
  have hdom : domain φ ∩ param φ ⁻¹' chart.source = domain φ :=
    inter_eq_left.2 fun w _ => mem_source_chart (param φ w)
  have hT : ContDiffOn ℝ ∞ (coords chart ∘ param φ) (domain φ) := by
    have := contDiffOn_coords_param hφ chart_mem_maximalAtlas
    rwa [hdom] at this
  have hsign : ∀ z ∈ domain φ, param φ z ∈ axis →
      (co (param φ z) 0 < 0 → J z < 0) ∧ (0 ≤ co (param φ z) 0 → 0 < J z) := by
    intro z hz hzK
    obtain ⟨c, hc, hcd⟩ := h z hz hzK
    have hf := frame_eq_sum hφ chart_mem_maximalAtlas hz (mem_source_chart _) 0
    simp only [hdom, frame_chart (co_three_nonneg (param φ z))] at hf
    have key : ∀ a : ℝ, awayFromOrigin 1 0 (param φ z) = reorder (Pi.single 0 a) → a = c * J z := by
      intro a ha
      have e : reorder (Pi.single 0 a : Coord) = reorder (c • fderivWithin ℝ
          (coords chart ∘ param φ) (domain φ) z (Pi.single 0 1)) := by
        refine (ha.symm.trans hcd).trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 4) => c • v)
          hf).trans ?_)
        rw [map_smul]
        conv_rhs => rw [pi_eq_sum_univ' (fderivWithin ℝ (coords chart ∘ param φ) (domain φ) z
          (Pi.single 0 1))]
        simp only [map_sum, map_smul]
        rfl
      simpa [hJ] using congrFun (reorder.injective e) 0
    constructor <;> intro hs
    · have hk := key (-1) (by simp [awayFromOrigin, hs, Pi.single_neg]; rfl)
      exact lt_of_not_ge fun hle => by nlinarith
    · have hk := key 1 (by simp [awayFromOrigin, not_lt.2 hs]; rfl)
      exact lt_of_not_ge fun hle => by nlinarith
  set z₀ := coords φ (param chart 0) with hz₀
  have hz₀d : z₀ ∈ domain φ := coords_mem_domain hx
  obtain ⟨a1, a2, a3⟩ := (hK _ hx).1 (by simp [axis, co_pt (z := (0 : Coord)) le_rfl])
  set line : ℝ → Coord := fun s => z₀ + s • (Pi.single 0 1 : Coord) with hline
  have hl : HasDerivAt line (Pi.single 0 1) 0 := by
    simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Coord)).const_add z₀
  have hlz : line 0 = z₀ := by simp [hline]
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), line s ∈ domain φ := by
    filter_upwards [hl.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hlz ▸ (hUe ▸ hz₀d : z₀ ∈ U ∩ _).1))] with s hs
    rw [hUe]
    exact ⟨hs, by simp [hline, hz₀, a3]⟩
  have hax : ∀ s, line s ∈ domain φ → param φ (line s) ∈ axis := fun s hs =>
    (hK _ (param_mem_source hs)).2 (by
      rw [coords_param hs]; simp [hline, hz₀, a1, a2, a3])
  have hco0 : co (param φ (line 0)) 0 = 0 := by
    rw [hlz, hz₀, param_coords hx, co_pt (z := (0 : Coord)) le_rfl]; rfl
  have hder : HasDerivAt (fun s => co (param φ (line s)) 0) (J z₀) 0 := by
    have hd := hasFDerivWithinAt_pi'.1
      ((hT z₀ hz₀d).differentiableWithinAt (by simp)).hasFDerivWithinAt 0
    rw [← hlz] at hd
    rw [← hlz]
    exact hd.comp_hasDerivAt (0 : ℝ) hl hev
  have hpos : 0 < J z₀ :=
    (hsign z₀ hz₀d (hlz ▸ hax 0 (hlz.symm ▸ hz₀d))).2 (hlz ▸ hco0.ge)
  have hneg : ∀ᶠ s in 𝓝[<] (0 : ℝ), co (param φ (line s)) 0 < 0 := by
    have := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hpos)
    filter_upwards [this.filter_mono (nhdsWithin_mono 0 fun s (hs : s < 0) => ne_of_lt hs),
      self_mem_nhdsWithin] with s hs (hs0 : s < 0)
    rw [slope_def_field, hco0, sub_zero, sub_zero] at hs
    rcases div_pos_iff.1 hs with ⟨-, h'⟩ | ⟨h', -⟩
    exacts [absurd h' (not_lt.2 hs0.le), h']
  have hcontJ : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < J (line s) := by
    have hc : ContinuousOn J (domain φ) := (continuous_apply 0).comp_continuousOn
      ((hT.continuousOn_fderivWithin (uniqueDiffOn_domain φ) (by simp)).clm_apply
        continuousOn_const)
    have ht : Tendsto line (𝓝 0) (𝓝[domain φ] z₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hlz ▸ hl.continuousAt, hev⟩
    exact ((hc z₀ hz₀d).tendsto.comp ht).eventually (lt_mem_nhds hpos)
  obtain ⟨s, h1, h2, h3⟩ := (hneg.and ((hcontJ.and hev).filter_mono nhdsWithin_le_nhds)).exists
  exact absurd ((hsign _ h3 (hax s h3)).1 h1) (not_lt.2 h2.le)

end KapustinWitten.KnotLines

end
