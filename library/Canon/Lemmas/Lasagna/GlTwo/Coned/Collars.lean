/-
Collars of the inner spheres in the coordinates of a frame, and the collapse of the inner balls.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Frame
import Canon.Lemmas.Lasagna.GlTwo.Coned.RadialPush
import Canon.Lemmas.Lasagna.GlTwo.Coned.Straighten

/-!
# The collapse of the inner balls

The coordinates of the inner balls of a frame are defined on balls of radius a little above `1`,
disjointly and inside the open unit ball, by an amount that may be chosen smoothly in the
parameter.  In each of them the radial collapse carries the ball less its centre into the region of
the diagram and is the identity near the rim, so together they give a family of maps of `ℝ⁴` less
the centres which is smooth, with differentials as large as their images allow.

## Main definitions and results

* `Lasagna.GlTwo.IsCollarWidth F w`, `Lasagna.GlTwo.exists_collarWidth`: widths that serve.
* `IsCollarWidth.collapse_mem`, `IsCollarWidth.contDiffAt_collapse`,
  `IsCollarWidth.exists_fderiv_collapse`: the collapse `Lasagna.GlTwo.collapse`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A width of collars of the inner spheres in the coordinates of a frame. -/
structure IsCollarWidth (F : BallFrame P D) (w : P → ℝ) : Prop where
  /-- It is positive. -/
  pos : ∀ p, 0 < w p
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ w
  /-- The coordinates are defined there and land in the open unit ball. -/
  mem : ∀ i p q, ‖q‖ ≤ 1 + 2 * w p →
    (p, q) ∈ (F.chart i).source ∧ ‖F.coord i (p, q)‖ < 1
  /-- Different balls stay apart. -/
  apart : ∀ i j p q q', i ≠ j → ‖q‖ ≤ 1 + 2 * w p → ‖q'‖ ≤ 1 + 2 * w p →
    F.coord i (p, q) ≠ F.coord j (p, q')

omit [NormedSpace ℝ P] in
/-- An open set containing a slice of closed balls contains the slices of slightly larger balls
nearby. -/
theorem eventually_forall_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {p₀ : P} {s : Set (P × E)} (hs : IsOpen s)
    (h : ∀ q : E, ‖q‖ ≤ 1 → (p₀, q) ∈ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p in 𝓝 p₀, ∀ q : E, ‖q‖ ≤ 1 + 2 * δ → (p, q) ∈ s := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_singleton.prod
    (isCompact_closedBall (0 : E) 1)).exists_cthickening_subset_open hs
      (show {p₀} ×ˢ closedBall (0 : E) 1 ⊆ s by
        rintro ⟨p, q⟩ ⟨rfl : p = p₀, hq⟩
        exact h q (mem_closedBall_zero_iff.1 hq))
  refine ⟨δ / 2, half_pos hδ, eventually_of_mem (closedBall_mem_nhds p₀ hδ) fun p hp q hq => ?_⟩
  refine hsub (mem_cthickening_of_dist_le (p, q) (p₀, (max 1 ‖q‖)⁻¹ • q) δ _
    ⟨rfl, mem_closedBall_zero_iff.2 ?_⟩ ?_)
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _)), mul_one]
    exact le_max_right _ _
  · refine max_le hp ?_
    show dist q ((max 1 ‖q‖)⁻¹ • q) ≤ δ
    rw [dist_eq_norm, show q - (max 1 ‖q‖)⁻¹ • q = (1 - (max 1 ‖q‖)⁻¹) • q by module, norm_smul]
    rcases le_or_gt ‖q‖ 1 with h1 | h1
    · rw [max_eq_left h1, inv_one, sub_self, norm_zero, zero_mul]
      exact hδ.le
    · rw [max_eq_right h1.le, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, inv_mul_cancel₀ (by linarith)]
      linarith

/-- **Widths exist.** -/
theorem exists_collarWidth [FiniteDimensional ℝ P] (F : BallFrame P D) :
    ∃ w, IsCollarWidth F w := by
  obtain ⟨w, hw, hpos, hQ⟩ := exists_contDiff_pos_below
    (Q := fun p δ => (∀ i, ∀ q : E4, ‖q‖ ≤ 1 + 2 * δ →
        (p, q) ∈ (F.chart i).source ∧ ‖F.coord i (p, q)‖ < 1) ∧
      ∀ i j, i ≠ j → ∀ q : E4 × E4, ‖q‖ ≤ 1 + 2 * δ →
        F.coord i (p, q.1) ≠ F.coord j (p, q.2))
    (fun p δ δ' h _ hle => ⟨fun i q hq => h.1 i q (by linarith),
      fun i j hij q hq => h.2 i j hij q (by linarith)⟩) fun p₀ => by
      have h1 : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p in 𝓝 p₀, ∀ q : E4, ‖q‖ ≤ 1 + 2 * δ →
          (p, q) ∈ (F.chart i).source ∩ (fun x => ‖F.coord i x‖) ⁻¹' Iio 1 := fun i => by
        refine eventually_forall_norm_le ?_ fun q hq => ⟨F.mem_source' i p₀ q hq,
          mem_ball_zero_iff.1 (D.image_subset' i ((F.image_ball' i p₀).subset
            ⟨q, mem_closedBall_zero_iff.2 hq, rfl⟩))⟩
        exact ContinuousOn.isOpen_inter_preimage (fun x hx =>
          (F.contDiffAt_coord i hx).continuousAt.norm.continuousWithinAt)
          (F.chart i).open_source isOpen_Iio
      have h2 : ∀ i j, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p in 𝓝 p₀, i ≠ j → ∀ q : E4 × E4, ‖q‖ ≤ 1 + 2 * δ →
          F.coord i (p, q.1) ≠ F.coord j (p, q.2) := fun i j => by
        by_cases hij : i = j
        · exact ⟨1, one_pos, Eventually.of_forall fun p h => absurd hij h⟩
        set s₁ : Set (P × (E4 × E4)) := {x | (x.1, x.2.1) ∈ (F.chart i).source} ∩
          {x | (x.1, x.2.2) ∈ (F.chart j).source}
        have hs₁ : IsOpen s₁ :=
          ((F.chart i).open_source.preimage
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
          ((F.chart j).open_source.preimage
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
        have hc : ContinuousOn
            (fun x : P × (E4 × E4) => F.coord i (x.1, x.2.1) - F.coord j (x.1, x.2.2)) s₁ :=
          fun x hx => (((F.contDiffAt_coord i hx.1).continuousAt.comp
            (f := fun x : P × (E4 × E4) => (x.1, x.2.1))
              (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt).sub
            ((F.contDiffAt_coord j hx.2).continuousAt.comp
              (f := fun x : P × (E4 × E4) => (x.1, x.2.2))
              (continuous_fst.prodMk
                (continuous_snd.comp continuous_snd)).continuousAt)).continuousWithinAt
        obtain ⟨δ, hδ, hev⟩ := eventually_forall_norm_le (p₀ := p₀)
          (hc.isOpen_inter_preimage hs₁ (isOpen_compl_singleton (x := (0 : E4)))) fun q hq => by
            obtain ⟨h1, h2⟩ := max_le_iff.1 hq
            refine ⟨⟨F.mem_source' i p₀ _ h1, F.mem_source' j p₀ _ h2⟩, fun e => ?_⟩
            exact Set.disjoint_left.1 (D.disjoint' hij)
              ((F.image_ball' i p₀).subset ⟨_, mem_closedBall_zero_iff.2 h1, rfl⟩)
              ((F.image_ball' j p₀).subset
                ⟨_, mem_closedBall_zero_iff.2 h2, (sub_eq_zero.1 e).symm⟩)
        exact ⟨δ, hδ, hev.mono fun p hp _ q hq e => (hp q hq).2 (sub_eq_zero.2 e)⟩
      choose δ₁ hδ₁ hev₁ using h1
      choose δ₂ hδ₂ hev₂ using h2
      have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ ≤ δ₁ i ∧ ∀ j, δ ≤ δ₂ i j :=
        eventually_all.2 fun i => (eventually_nhdsWithin_of_eventually_nhds
          (Iic_mem_nhds (hδ₁ i))).and (eventually_all.2 fun j =>
            eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (hδ₂ i j)))
      obtain ⟨δ, hle, hδ : δ ∈ Ioi (0 : ℝ)⟩ := (hsmall.and self_mem_nhdsWithin).exists
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [eventually_all.2 hev₁, eventually_all.2 fun i => eventually_all.2 (hev₂ i)]
        with p hp₁ hp₂
      exact ⟨fun i q hq => hp₁ i q (by linarith [(hle i).1]),
        fun i j hij q hq => hp₂ i j hij q (by linarith [(hle i).2 j])⟩
  exact ⟨w, hpos, hw, fun i p q hq => (hQ p).1 i q hq,
    fun i j p q q' hij hq hq' => (hQ p).2 i j hij (q, q') (max_le hq hq')⟩

/-- An extended ball at a parameter. -/
def collarDom (F : BallFrame P D) (w : P → ℝ) (i : ι) : Set (P × E4) :=
  {x | x ∈ (F.chart i).target ∧ ‖F.coordInv i x‖ < 1 + 2 * w x.1}

/-- The inner collars, which the collapse moves. -/
def innerCollar (F : BallFrame P D) (w : P → ℝ) : Set (P × E4) :=
  ⋃ i, {x | x ∈ collarDom F w i ∧ ‖F.coordInv i x‖ ≤ 1 + w x.1}

open Classical in
/-- The collapse of the balls. -/
def collapse (F : BallFrame P D) (w : P → ℝ) (x : P × E4) : E4 :=
  if h : ∃ i, x ∈ collarDom F w i then
    F.coord h.choose (x.1, radialPush w (x.1, F.coordInv h.choose x))
  else x.2

namespace IsCollarWidth

variable {F : BallFrame P D} {w : P → ℝ} (hw : IsCollarWidth F w)
include hw

theorem coord_mem {i : ι} {p : P} {q : E4} (hq : ‖q‖ < 1 + 2 * w p) :
    (p, F.coord i (p, q)) ∈ collarDom F w i := by
  have hs := (hw.mem i p q hq.le).1
  exact ⟨F.mem_target i hs, by rwa [F.coordInv_coord i hs]⟩

theorem isOpen_collarDom (i : ι) : IsOpen (collarDom F w i) := by
  have h : ContinuousOn (fun x : P × E4 => ‖F.coordInv i x‖ - 2 * w x.1) (F.chart i).target :=
    fun x hx => ((F.contDiffAt_coordInv i hx).continuousAt.norm.sub (continuousAt_const.mul
      (hw.contDiff.continuous.continuousAt.comp continuousAt_fst))).continuousWithinAt
  convert h.isOpen_inter_preimage (F.chart i).open_target (isOpen_Iio (a := (1 : ℝ))) using 1
  ext x
  simp [collarDom, sub_lt_iff_lt_add]

theorem norm_lt {i : ι} {x : P × E4} (hx : x ∈ collarDom F w i) : ‖x.2‖ < 1 := by
  have h := (hw.mem i x.1 _ hx.2.le).2
  rwa [F.coord_coordInv i hx.1] at h

theorem eq_of_mem {i j : ι} {x : P × E4} (hi : x ∈ collarDom F w i)
    (hj : x ∈ collarDom F w j) : i = j :=
  by_contra fun h => hw.apart i j x.1 _ _ h hi.2.le hj.2.le
    ((F.coord_coordInv i hi.1).trans (F.coord_coordInv j hj.1).symm)

theorem coord_zero_mem (i : ι) (p : P) : (p, F.middle i p) ∈ collarDom F w i :=
  hw.coord_mem (by simp; linarith [hw.pos p])

theorem collapse_eq {i : ι} {x : P × E4} (hx : x ∈ collarDom F w i) :
    collapse F w x = F.coord i (x.1, radialPush w (x.1, F.coordInv i x)) := by
  have h : ∃ j, x ∈ collarDom F w j := ⟨i, hx⟩
  rw [collapse, dif_pos h]
  obtain rfl := hw.eq_of_mem h.choose_spec hx
  rfl

theorem norm_push_lt {p : P} {q : E4} (hq : ‖q‖ < 1 + 2 * w p) (hq0 : q ≠ 0) :
    ‖radialPush w (p, q)‖ < 1 + 2 * w p := by
  rw [norm_radialPush (hw.pos p) hq0]
  exact (pushProfile_le (hw.pos p) _).trans_lt (max_lt (by linarith [hw.pos p]) hq)

omit hw in
theorem coordInv_ne_zero {i : ι} {x : P × E4} (hx : x ∈ collarDom F w i)
    (h : x.2 ≠ F.middle i x.1) : F.coordInv i x ≠ 0 := fun h0 => h (by
  rw [BallFrame.middle, ← h0]
  exact (F.coord_coordInv i hx.1).symm)

/-- Outside the inner collars the collapse is the identity. -/
theorem collapse_of_far {x : P × E4} (hx : x ∉ innerCollar F w) : collapse F w x = x.2 := by
  by_cases h : ∃ i, x ∈ collarDom F w i
  · obtain ⟨i, hi⟩ := h
    have hq : 1 + w x.1 ≤ ‖F.coordInv i x‖ :=
      not_lt.1 fun hlt => hx (mem_iUnion.2 ⟨i, hi, hlt.le⟩)
    rw [hw.collapse_eq hi, radialPush_of_ge (hw.pos x.1) hq, F.coord_coordInv i hi.1]
  · exact dif_neg h

/-- The inner collars form a closed set. -/
theorem isClosed_innerCollar : IsClosed (innerCollar F w) := by
  refine isClosed_iUnion_of_finite fun i => isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  have hpos := hw.pos x.1
  set C : Set E4 := closedBall 0 (1 + 3 / 2 * w x.1)
  have hC : ∀ q ∈ C, ‖q‖ ≤ 1 + 2 * w x.1 := fun q hq => by
    linarith [mem_closedBall_zero_iff.1 hq]
  by_cases hxC : x.2 ∈ (fun q => F.coord i (x.1, q)) '' C
  · obtain ⟨q, hq, e⟩ := hxC
    have hxd : x ∈ collarDom F w i := by
      have h := hw.coord_mem (i := i) (p := x.1) (q := q)
        (by linarith [mem_closedBall_zero_iff.1 hq])
      rwa [show F.coord i (x.1, q) = x.2 from e] at h
    have hlt : 1 + w x.1 < ‖F.coordInv i x‖ := not_le.1 fun hle => hx ⟨hxd, hle⟩
    have hev : ∀ᶠ y in 𝓝 x, 1 + w y.1 < ‖F.coordInv i y‖ :=
      (continuous_const.add (hw.contDiff.continuous.comp continuous_fst)).continuousAt
        |>.eventually_lt (F.contDiffAt_coordInv i hxd.1).continuousAt.norm hlt
    exact hev.mono fun y hy hmem => not_le.2 hy hmem.2
  · have hcomp : IsCompact ((fun q => F.coord i (x.1, q)) '' C) :=
      (isCompact_closedBall _ _).image_of_continuousOn fun q hq =>
        (F.hasFDerivAt_coord i (hw.mem i x.1 q (hC q hq)).1).continuousAt.continuousWithinAt
    obtain ⟨W, V, hW', hV, hCW, hxV, hdisj⟩ := SeparatedNhds.of_isCompact_isClosed hcomp
      isClosed_singleton (disjoint_singleton_right.2 hxC)
    have hev₁ : ∀ᶠ p in 𝓝 x.1, ∀ q ∈ C, F.coord i (p, q) ∈ W :=
      (isCompact_closedBall (0 : E4) _).eventually_forall_of_forall_eventually fun q hq =>
        ((F.contDiffAt_coord i (hw.mem i x.1 q (hC q hq)).1).continuousAt.eventually
          (hW'.mem_nhds (hCW (mem_image_of_mem _ hq))) : ∀ᶠ z in 𝓝 (x.1, q), F.coord i z ∈ W)
    have hev₂ : ∀ᶠ y in 𝓝 x, y.2 ∈ V :=
      continuousAt_snd.preimage_mem_nhds (hV.mem_nhds (hxV rfl))
    have hev₃ : ∀ᶠ y in 𝓝 x, w y.1 < 3 / 2 * w x.1 :=
      (hw.contDiff.continuous.comp continuous_fst).continuousAt.eventually_lt_const
        (show w x.1 < 3 / 2 * w x.1 by linarith)
    filter_upwards [continuousAt_fst.eventually hev₁, hev₂, hev₃] with y h1 h2 h3 hy
    refine Set.disjoint_left.1 hdisj ?_ h2
    rw [← F.coord_coordInv i hy.1.1]
    exact h1 _ (mem_closedBall_zero_iff.2 (by linarith [hy.2]))

omit hw in
theorem notMem_innerCollar {x : P × E4} (hx : ¬∃ i, x ∈ collarDom F w i) :
    x ∉ innerCollar F w := fun h =>
  let ⟨i, hi⟩ := mem_iUnion.1 h
  hx ⟨i, hi.1⟩

/-- **The collapse maps the closed ball less the centres into the region.** -/
theorem collapse_mem {p : P} {y : E4} (hy : ‖y‖ ≤ 1) (hc : ∀ i, y ≠ F.middle i p) :
    collapse F w (p, y) ∈ diagramRegion D := by
  have hwp := hw.pos p
  have hsub : ∀ j q, ‖q‖ < 1 → ∃ q' : E4, ‖q'‖ ≤ 1 ∧ F.coord j (p, q') = (D.ball j).toFun q :=
    fun j q hq => by
      obtain ⟨q', hq', e⟩ :=
        (F.image_ball' j p).symm.subset ⟨q, mem_closedBall_zero_iff.2 hq.le, rfl⟩
      exact ⟨q', mem_closedBall_zero_iff.1 hq', e⟩
  by_cases h : ∃ i, (p, y) ∈ collarDom F w i
  · obtain ⟨i, hi⟩ := h
    have hq := coordInv_ne_zero hi (hc i)
    have hlt := hw.norm_push_lt hi.2 hq
    rw [hw.collapse_eq hi]
    refine ⟨mem_closedBall_zero_iff.2 (hw.mem i p _ hlt.le).2.le, fun hmem => ?_⟩
    obtain ⟨j, b, hb, e⟩ := mem_iUnion.1 hmem
    obtain ⟨q', hq', e'⟩ := hsub j b (mem_ball_zero_iff.1 hb)
    obtain rfl : j = i := by_contra fun hne =>
      hw.apart j i p q' _ hne (by linarith) hlt.le (e'.trans e)
    have hinj := congrArg (fun z => F.coordInv j (p, z)) (e'.trans e)
    simp only [F.coordInv_coord j (hw.mem j p q' (by linarith)).1,
      F.coordInv_coord j (hw.mem j p _ hlt.le).1] at hinj
    rw [hinj, norm_radialPush hwp hq] at hq'
    have hone := (le_antisymm hq' (one_le_pushProfile hwp _)).symm
    -- the point is on the sphere of the ball, not inside
    set u := radialPush w (p, F.coordInv j (p, y))
    have hu : ‖u‖ = 1 := by rw [norm_radialPush hwp hq]; exact hone.symm
    have hs := F.chart_sphere' j p ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
    obtain ⟨U, -, hUc, -, hinjB, -, -⟩ := (D.ball j).exists_open'
    have hbU : (F.sphereCoord j p ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ : E4) = b :=
      hinjB (hUc (sphere_subset_closedBall (F.sphereCoord j p _).2))
        (hUc (ball_subset_closedBall hb)) (hs.symm.trans e.symm)
    rw [← hbU, mem_ball_zero_iff] at hb
    exact hb.ne (mem_sphere_zero_iff_norm.1 (F.sphereCoord j p _).2)
  · rw [collapse, dif_neg h]
    refine ⟨mem_closedBall_zero_iff.2 hy, fun hmem => h ?_⟩
    obtain ⟨j, b, hb, e⟩ := mem_iUnion.1 hmem
    obtain ⟨q', hq', e'⟩ := hsub j b (mem_ball_zero_iff.1 hb)
    have hm := hw.coord_mem (i := j) (p := p) (q := q') (by linarith)
    rw [e', e] at hm
    exact ⟨j, hm⟩

/-- It is smooth off the centres. -/
theorem contDiffAt_collapse {p : P} {y : E4} (hc : ∀ i, y ≠ F.middle i p) :
    ContDiffAt ℝ ∞ (collapse F w) (p, y) := by
  by_cases h : ∃ i, (p, y) ∈ collarDom F w i
  · obtain ⟨i, hi⟩ := h
    have hq := coordInv_ne_zero hi (hc i)
    refine (((F.contDiffAt_coord i (hw.mem i p _ (hw.norm_push_lt hi.2 hq).le).1).comp
      (f := fun x : P × E4 => (x.1, radialPush w (x.1, F.coordInv i x))) (p, y)
        (contDiffAt_fst.prodMk ((contDiffAt_radialPush hw.contDiff (hw.pos p) hq).comp
          (f := fun x : P × E4 => (x.1, F.coordInv i x)) (p, y)
            (contDiffAt_fst.prodMk (F.contDiffAt_coordInv i hi.1)))))).congr_of_eventuallyEq ?_
    filter_upwards [(hw.isOpen_collarDom i).mem_nhds hi] with x hx
    exact hw.collapse_eq hx
  · exact contDiffAt_snd.congr_of_eventuallyEq
      (eventually_of_mem (hw.isClosed_innerCollar.isOpen_compl.mem_nhds (notMem_innerCollar h))
        fun x hx => hw.collapse_of_far hx)

/-- **The differential of the collapse is as large as the image allows.** -/
theorem exists_fderiv_collapse {p : P} {y : E4} (hc : ∀ i, y ≠ F.middle i p) {v : E4}
    (hv : ∀ i u, ‖u‖ = 1 → collapse F w (p, y) = F.coord i (p, u) →
      ⟪u, fderiv ℝ (fun x => F.coordInv i (p, x)) (collapse F w (p, y)) v⟫ = 0) :
    ∃ a, fderiv ℝ (fun x => collapse F w (p, x)) y a = v := by
  by_cases h : ∃ i, (p, y) ∈ collarDom F w i
  · obtain ⟨i, hi⟩ := h
    have hq := coordInv_ne_zero hi (hc i)
    set z := radialPush w (p, F.coordInv i (p, y))
    have hzs := (hw.mem i p z (hw.norm_push_lt hi.2 hq).le).1
    have hcz : collapse F w (p, y) = F.coord i (p, z) := hw.collapse_eq hi
    obtain ⟨b, hb⟩ := exists_fderiv_radialPush (hw.pos p) hq
      (u := fderiv ℝ (fun x => F.coordInv i (p, x)) (F.coord i (p, z)) v) fun hle => by
        have hz1 : ‖z‖ = 1 := by
          rw [norm_radialPush (hw.pos p) hq, pushProfile_of_le_one (hw.pos p) hle]
        have h2 := hv i z hz1 hcz
        rw [hcz] at h2
        have hzq : ⟪z, fderiv ℝ (fun x => F.coordInv i (p, x)) (F.coord i (p, z)) v⟫ =
            ‖F.coordInv i (p, y)‖⁻¹ *
              ⟪F.coordInv i (p, y), fderiv ℝ (fun x => F.coordInv i (p, x)) (F.coord i (p, z)) v⟫ := by
          rw [← real_inner_smul_left]
          exact congrArg (fun t : E4 => ⟪t, _⟫) (radialPush_of_le (hw.pos p) hle)
        rw [hzq, mul_eq_zero] at h2
        exact h2.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hq))
    refine ⟨fderiv ℝ (fun x => F.coord i (p, x)) (F.coordInv i (p, y)) b, ?_⟩
    have hpush : HasFDerivAt (fun x => radialPush w (p, x))
        (fderiv ℝ (fun x => radialPush w (p, x)) (F.coordInv i (p, y))) (F.coordInv i (p, y)) :=
      (((contDiffAt_radialPush hw.contDiff (hw.pos p) hq).differentiableAt (by simp)).comp
        (f := fun x => (p, x)) (F.coordInv i (p, y))
          ((differentiableAt_const p).prodMk differentiableAt_id)).hasFDerivAt
    have hd := ((F.hasFDerivAt_coord i hzs).comp (f := fun x => radialPush w (p, x))
      (F.coordInv i (p, y)) hpush).comp (f := fun x => F.coordInv i (p, x)) y
        (F.hasFDerivAt_coordInv i hi.1)
    rw [(hd.congr_of_eventuallyEq (f₁ := fun x => collapse F w (p, x))
      (eventually_of_mem (((hw.isOpen_collarDom i).preimage
        (continuous_const.prodMk continuous_id)).mem_nhds hi)
        fun x hx => hw.collapse_eq hx)).fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    have hs : (p, F.coordInv i (p, y)) ∈ (F.chart i).source := (hw.mem i p _ hi.2.le).1
    have h1 := F.fderiv_coordInv_coord i hs b
    rw [F.coord_coordInv i hi.1] at h1
    rw [h1, hb]
    have h3 := F.fderiv_coord_coordInv i (F.mem_target i hzs) v
    rwa [F.coordInv_coord i hzs] at h3
  · refine ⟨v, ?_⟩
    rw [((hasFDerivAt_id y).congr_of_eventuallyEq (f₁ := fun x => collapse F w (p, x))
      (eventually_of_mem ((hw.isClosed_innerCollar.isOpen_compl.preimage
        (continuous_const.prodMk continuous_id)).mem_nhds (notMem_innerCollar h))
          fun x hx => hw.collapse_of_far (x := (p, x)) hx)).fderiv]
    rfl

end IsCollarWidth

end Lasagna.GlTwo

end
