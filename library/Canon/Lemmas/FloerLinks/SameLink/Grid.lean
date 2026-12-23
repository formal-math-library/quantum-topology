/-
Generic levels of a drawn diagram.
-/
import Canon.Lemmas.FloerLinks.SameLink.Sides
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Generic levels

A slightly tilted first coordinate separates the special points of a diagram, its corners and
crossings.  Every segment then crosses each other level transversally, in a plain point.  Bands
between two levels, closed above and below, are the regions in which the diagram is straightened.

## Main definitions

* `FloerLinks.SameLink.specialPoints`: the corners and crossings.
* `FloerLinks.SameLink.tilt`, `FloerLinks.SameLink.band`: tilted coordinate and bands.
* `FloerLinks.SameLink.levelEnds`: the ends of a level inside a band.
* `FloerLinks.SameLink.levelPoint`: the point of a segment at a level.

## Main results

* `FloerLinks.SameLink.exists_tilt`: generic tilts exist.
* `FloerLinks.SameLink.eventually_mem_diagramSupport_iff`: plain points have straight
  neighbourhoods.
* `FloerLinks.SameLink.exists_finset_level`: a level meets the diagram finitely often.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

/-- The corners and crossings of a diagram. -/
noncomputable def specialPoints (D : DrawnDiagram) : Finset (ℝ × ℝ) :=
  Finset.univ.image D.tail ∪
    Finset.univ.image fun c => point D (D.overEdge c) (overParam D c)

variable {D : DrawnDiagram} {e e' : Fin D.numEdges} {ε : ℝ}

/-- Corners are special. -/
theorem tail_mem_specialPoints (e : Fin D.numEdges) : D.tail e ∈ specialPoints D :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))

/-- Every head is a corner, so special. -/
theorem head_mem_specialPoints (e : Fin D.numEdges) : D.head e ∈ specialPoints D := by
  obtain ⟨f, hf, -⟩ := D.existsUnique_next e
  exact hf ▸ tail_mem_specialPoints f

/-- Crossings are special. -/
theorem crossing_mem_specialPoints (c : Fin D.numCrossings) :
    point D (D.overEdge c) (overParam D c) ∈ specialPoints D :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩)

/-- A special point is a corner or a crossing. -/
theorem mem_specialPoints {x : ℝ × ℝ} :
    x ∈ specialPoints D ↔
      (∃ e, D.tail e = x) ∨ ∃ c, point D (D.overEdge c) (overParam D c) = x := by
  simp [specialPoints]

/-- A point of two segments is special. -/
theorem mem_specialPoints_of_mem_segments (hne : e ≠ e') {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hx' : x ∈ segment ℝ (D.tail e') (D.head e')) :
    x ∈ specialPoints D := by
  obtain ⟨s, hs, rfl⟩ := mem_segment_iff.1 hx
  obtain ⟨s', hs', hss⟩ := mem_segment_iff.1 hx'
  rcases point_eq_cases hne hs hs' hss.symm with ⟨h0, -⟩ | ⟨c, ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩⟩
  · rcases h0 with rfl | rfl
    · rw [point_zero]; exact tail_mem_specialPoints e
    · rw [point_one]; exact head_mem_specialPoints e
  · exact crossing_mem_specialPoints c
  · rw [← point_overParam]; exact crossing_mem_specialPoints c

/-- Near a plain point of a segment the diagram is the line of this segment. -/
theorem eventually_mem_diagramSupport_iff {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hns : x ∉ specialPoints D) :
    ∀ᶠ y in 𝓝 x, y ∈ diagramSupport D ↔ det2 (D.head e - D.tail e) (y - x) = 0 := by
  obtain ⟨s, hs, rfl⟩ := mem_segment_iff.1 hx
  have hs0 : 0 < s := hs.1.lt_of_ne fun h => hns (by
    rw [← h, point_zero]; exact tail_mem_specialPoints e)
  have hs1 : s < 1 := hs.2.lt_of_ne fun h => hns (by
    rw [h, point_one]; exact head_mem_specialPoints e)
  have hother : ∀ᶠ y in 𝓝 (point D e s), ∀ f ∈ (Finset.univ.erase e : Finset (Fin D.numEdges)),
      y ∉ segment ℝ (D.tail f) (D.head f) := by
    refine (Finset.eventually_all _).2 fun f hf => ?_
    have hcl : IsClosed (segment ℝ (D.tail f) (D.head f)) := by
      rw [← convexHull_pair]
      exact ((toFinite {D.tail f, D.head f}).isCompact_convexHull ℝ).isClosed
    exact hcl.isOpen_compl.mem_nhds fun h' =>
      hns (mem_specialPoints_of_mem_segments (Finset.ne_of_mem_erase hf).symm hx h')
  have hne := D.tail_ne_head e
  have hd := sq_add_sq_pos hne
  have hcont : ContinuousAt (fun y => alongLine (D.tail e) (D.head e) y /
      (((D.head e).1 - (D.tail e).1) ^ 2 + ((D.head e).2 - (D.tail e).2) ^ 2)) (point D e s) :=
    ((alongLine _ _).continuous_of_finiteDimensional.div_const _).continuousAt
  have hat : alongLine (D.tail e) (D.head e) (point D e s) /
      (((D.head e).1 - (D.tail e).1) ^ 2 + ((D.head e).2 - (D.tail e).2) ^ 2) ∈ Ioo (0 : ℝ) 1 := by
    rw [point, alongLine_lineMap, mul_div_cancel_right₀ _ hd.ne']
    exact ⟨hs0, hs1⟩
  have hacross : ∀ y, det2 (D.head e - D.tail e) (y - point D e s) =
      acrossLine (D.tail e) (D.head e) y := fun y => by
    rw [acrossLine_apply, point_eq]
    simp [det2]
    ring
  filter_upwards [hother, hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hat)] with y hy hyI
  rw [hacross]
  constructor
  · intro hyD
    obtain ⟨f, hf⟩ := mem_iUnion.1 hyD
    obtain rfl : f = e := by
      by_contra hfe
      exact hy f (Finset.mem_erase.2 ⟨hfe, Finset.mem_univ f⟩) hf
    rw [segment_eq_image_lineMap] at hf
    obtain ⟨r, -, rfl⟩ := hf
    exact acrossLine_lineMap _ _ _
  · intro h0
    obtain ⟨r, rfl⟩ := exists_eq_lineMap hne h0
    refine mem_iUnion.2 ⟨e, ?_⟩
    rw [segment_eq_image_lineMap]
    refine ⟨r, Ioo_subset_Icc_self ?_, rfl⟩
    rwa [mem_preimage, alongLine_lineMap, mul_div_cancel_right₀ _ hd.ne'] at hyI

/-! ### Tilted levels -/

/-- The first coordinate, tilted by `ε`. -/
def tilt (ε : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + ε • LinearMap.snd ℝ ℝ ℝ

@[simp]
theorem tilt_apply (x : ℝ × ℝ) : tilt ε x = x.1 + ε * x.2 := by simp [tilt]

/-- Some tilt separates finitely many points. -/
theorem exists_tilt (S : Finset (ℝ × ℝ)) : ∃ ε : ℝ, InjOn (tilt ε) S := by
  classical
  obtain ⟨ε, hε⟩ := ((S ×ˢ S).image fun p => (p.2.1 - p.1.1) / (p.1.2 - p.2.2)).exists_notMem
  refine ⟨ε, fun x hx y hy hxy => ?_⟩
  rw [tilt_apply, tilt_apply] at hxy
  by_cases h2 : x.2 = y.2
  · exact Prod.ext (by rw [h2] at hxy; linarith) h2
  · refine absurd (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩) hε
    rw [div_eq_iff (sub_ne_zero.2 h2)]
    linarith

/-- The band between the levels `a` and `b`, between the heights `-M` and `M`. -/
noncomputable def band (ε a b M : ℝ) : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ) :=
  [(tilt ε).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) a,
    AffineMap.const ℝ (ℝ × ℝ) b - (tilt ε).toAffineMap,
    (LinearMap.snd ℝ ℝ ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) M,
    AffineMap.const ℝ (ℝ × ℝ) M - (LinearMap.snd ℝ ℝ ℝ).toAffineMap]

variable {a b t M : ℝ} {x : ℝ × ℝ}

/-- The points of an open band. -/
theorem mem_openRegion_band :
    x ∈ openRegion (band ε a b M) ↔ tilt ε x ∈ Ioo a b ∧ x.2 ∈ Ioo (-M) M := by
  simp [openRegion, band, neg_lt_iff_pos_add, and_assoc]

/-- The points of a closed band. -/
theorem mem_closedRegion_band :
    x ∈ closedRegion (band ε a b M) ↔ tilt ε x ∈ Icc a b ∧ x.2 ∈ Icc (-M) M := by
  simp [closedRegion, band, neg_le_iff_add_nonneg, and_assoc]

/-- A band is bounded. -/
theorem isCompact_band (ε a b M : ℝ) : IsCompact (closedRegion (band ε a b M)) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedRegion _)
    (((Metric.isBounded_Icc (a - |ε| * |M|) (b + |ε| * |M|)).prod
      (Metric.isBounded_Icc (-M) M)).subset fun x hx => ?_)
  rw [mem_closedRegion_band, tilt_apply] at hx
  obtain ⟨⟨ha, hb⟩, hx2⟩ := hx
  have h : |ε * x.2| ≤ |ε| * |M| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_le.2 hx2).trans (le_abs_self M)) (abs_nonneg ε)
  rw [abs_le] at h
  exact ⟨⟨by linarith, by linarith⟩, hx2⟩

/-- The functions of a band are not constant. -/
theorem band_linear_ne_zero : ∀ ℓ ∈ band ε a b M, ℓ.linear ≠ 0 := by
  intro ℓ hℓ h
  have h1 := LinearMap.congr_fun h (1, 0)
  have h2 := LinearMap.congr_fun h (0, 1)
  simp only [band, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl <;> simp [tilt] at h1 h2

/-- The lower and the upper end of the level `t` between the heights `-M` and `M`. -/
def levelEnds (ε t M : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((t + ε * M, -M), (t - ε * M, M))

/-- The level between its ends. -/
theorem mem_segment_levelEnds (hM : 0 < M) :
    x ∈ segment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2 ↔
      tilt ε x = t ∧ x.2 ∈ Icc (-M) M := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    simp only [levelEnds, lineMap_apply_module', tilt_apply, Prod.fst_add, Prod.smul_fst,
      Prod.fst_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mem_Icc]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨ht, h1, h2⟩
    refine ⟨(x.2 + M) / (2 * M), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [tilt_apply] at ht
    subst ht
    refine Prod.ext ?_ ?_ <;>
      simp only [levelEnds, lineMap_apply_module', Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] <;>
      field_simp <;> ring

/-- A level is a chord of every band around it. -/
theorem isChord_levelEnds (hM : 0 < M) (hat : a < t) (htb : t < b) :
    IsChord (band ε a b M) (levelEnds ε t M) := by
  have h1 : tilt ε (levelEnds ε t M).1 = t := by simp [levelEnds]
  have h2 : tilt ε (levelEnds ε t M).2 = t := by simp [levelEnds]
  refine ⟨fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Prod.snd h
    simp only [levelEnds] at this
    linarith
  · rw [mem_closedRegion_band, h1]
    exact ⟨⟨hat.le, htb.le⟩, left_mem_Icc.2 (by linarith)⟩
  · rw [mem_openRegion_band]
    exact fun h => lt_irrefl _ h.2.1
  · rw [mem_closedRegion_band, h2]
    exact ⟨⟨hat.le, htb.le⟩, right_mem_Icc.2 (by linarith)⟩
  · rw [mem_openRegion_band]
    exact fun h => lt_irrefl _ h.2.2
  · rw [openSegment_eq_image_lineMap]
    rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    simp only [mem_openRegion_band, levelEnds, lineMap_apply_module', tilt_apply, Prod.fst_add,
      Prod.smul_fst, Prod.fst_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mem_Ioo]
    exact ⟨⟨by ring_nf; linarith, by ring_nf; linarith⟩, by nlinarith, by nlinarith⟩

/-! ### Segments across a level -/

/-- The point of the segment `e`, prolonged, at the level `t`. -/
noncomputable def levelPoint (D : DrawnDiagram) (ε : ℝ) (e : Fin D.numEdges) (t : ℝ) : ℝ × ℝ :=
  point D e ((t - tilt ε (D.tail e)) / (tilt ε (D.head e) - tilt ε (D.tail e)))

/-- With a generic tilt no segment is level. -/
theorem tilt_tail_ne_head (hinj : InjOn (tilt ε) (specialPoints D)) (e : Fin D.numEdges) :
    tilt ε (D.tail e) ≠ tilt ε (D.head e) :=
  fun h => D.tail_ne_head e (hinj (tail_mem_specialPoints e) (head_mem_specialPoints e) h)

/-- The level of a point of a segment. -/
theorem tilt_point (e : Fin D.numEdges) (s : ℝ) :
    tilt ε (point D e s) =
      tilt ε (D.tail e) + s * (tilt ε (D.head e) - tilt ε (D.tail e)) := by
  rw [point_eq, map_add, map_smul, map_sub, smul_eq_mul]

/-- The level point has its level. -/
theorem tilt_levelPoint (hinj : InjOn (tilt ε) (specialPoints D)) (e : Fin D.numEdges) (t : ℝ) :
    tilt ε (levelPoint D ε e t) = t := by
  have h := sub_ne_zero.2 (tilt_tail_ne_head hinj e).symm
  rw [levelPoint, tilt_point, div_mul_cancel₀ _ h]
  ring

/-- The level point is the only point of the line of the segment at its level. -/
theorem levelPoint_eq (hinj : InjOn (tilt ε) (specialPoints D)) {s : ℝ}
    (hs : tilt ε (point D e s) = t) : levelPoint D ε e t = point D e s := by
  have h := sub_ne_zero.2 (tilt_tail_ne_head hinj e).symm
  rw [levelPoint, ← hs, tilt_point, add_sub_cancel_left, mul_div_cancel_right₀ _ h]

/-- The level point lies on the segment when the level is between those of its ends. -/
theorem levelPoint_mem_segment (hinj : InjOn (tilt ε) (specialPoints D))
    (ht : t ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e))) :
    levelPoint D ε e t ∈ segment ℝ (D.tail e) (D.head e) := by
  refine mem_segment_iff.2 ⟨_, ?_, rfl⟩
  rcases lt_or_gt_of_ne (tilt_tail_ne_head hinj e) with h | h
  · rw [uIcc_of_le h.le] at ht
    exact ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 h).le,
      (div_le_one (sub_pos.2 h)).2 (by linarith [ht.2])⟩
  · rw [uIcc_of_ge h.le] at ht
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.2 ht.2) (sub_neg.2 h).le,
      (div_le_one_of_neg (sub_neg.2 h)).2 (by linarith [ht.1])⟩

/-- A level off the special ones meets the diagram in finitely many plain points, where the
diagram is transversal to it. -/
theorem exists_finset_level (hinj : InjOn (tilt ε) (specialPoints D))
    (ht : ∀ z ∈ specialPoints D, tilt ε z ≠ t) :
    ∃ S : Finset (ℝ × ℝ), {x | x ∈ diagramSupport D ∧ tilt ε x = t} = ↑S ∧
      ∀ x ∈ S, ∃ w, tilt ε w ≠ 0 ∧
        ∀ᶠ y in 𝓝 x, y ∈ diagramSupport D ↔ det2 w (y - x) = 0 := by
  classical
  have hfin : {x | x ∈ diagramSupport D ∧ tilt ε x = t}.Finite :=
    (finite_range fun e => levelPoint D ε e t).subset fun x ⟨hx, hxt⟩ => by
      obtain ⟨e, he⟩ := mem_iUnion.1 hx
      obtain ⟨s, -, rfl⟩ := mem_segment_iff.1 he
      exact ⟨e, levelPoint_eq hinj hxt⟩
  refine ⟨hfin.toFinset, hfin.coe_toFinset.symm, fun x hx => ?_⟩
  obtain ⟨hxD, hxt⟩ := hfin.mem_toFinset.1 hx
  obtain ⟨e, he⟩ := mem_iUnion.1 hxD
  exact ⟨D.head e - D.tail e,
    by rw [map_sub]; exact sub_ne_zero.2 (tilt_tail_ne_head hinj e).symm,
    eventually_mem_diagramSupport_iff he fun hs => ht x hs hxt⟩

end FloerLinks.SameLink
