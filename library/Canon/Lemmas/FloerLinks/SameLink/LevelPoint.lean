/-
Fixing a free point of a level.
-/
import Canon.Lemmas.FloerLinks.SameLink.Bands
import Canon.Lemmas.FloerLinks.SameLink.Division
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Fixing a free point of a level

A point of a level between the meetings with the diagram is put back by a slide along the level,
inside a thin box that the image of the diagram does not meet.

## Main results

* `FloerLinks.SameLink.exists_eqOn_fix_point`.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {ε A M t : ℝ} {T : Finset ℝ}

/-- The box about the heights `lo` to `hi` of the level `t`. -/
noncomputable def levelBox (ε t δ lo hi : ℝ) : Fin 4 → (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  ![(tilt ε).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) (t - δ),
    AffineMap.const ℝ (ℝ × ℝ) (t + δ) - (tilt ε).toAffineMap,
    (LinearMap.snd ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) (lo - δ),
    AffineMap.const ℝ (ℝ × ℝ) (hi + δ) - (LinearMap.snd ℝ ℝ ℝ).toAffineMap]

/-- A point of a level whose way back along the level meets no image of a kept set is fixed by a
change that keeps the grid and agrees on the diagram and the kept set. -/
theorem exists_eqOn_fix_point (hM : 0 < M) (hA : 0 < A) {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hh : IsGridMap D ε A M T h) (hT : ∀ s ∈ T, s ∈ Ioo (-A) A)
    (ht : t ∈ insert (-A) (insert A T)) {x : ℝ × ℝ}
    (hxt : tilt ε x = t) (hxA : t ∈ Icc (-A) A) (hx2 : x.2 ∈ Ioo (-M) M) {F : Set (ℝ × ℝ)}
    (hF : IsCompact F) (hfree : Disjoint (segment ℝ (h x) x) (h '' (diagramSupport D ∪ F))) :
    ∃ h', IsGridMap D ε A M T h' ∧ h' x = x ∧ EqOn h' h (diagramSupport D ∪ F) := by
  by_cases hside : t = -A ∨ t = A
  · refine ⟨h, hh, ?_, fun _ _ => rfl⟩
    refine hh.fixed x (mem_closedRegion_band.2 ⟨hxt.symm ▸ hxA, Ioo_subset_Icc_self hx2⟩)
      fun h' => ?_
    have h'' := (mem_openRegion_band.1 h').1
    rw [hxt] at h''
    rcases hside with rfl | rfl
    exacts [lt_irrefl _ h''.1, lt_irrefl _ h''.2]
  rw [not_or] at hside
  have htA : t ∈ Ioo (-A) A :=
    ⟨hxA.1.lt_of_ne (Ne.symm hside.1), hxA.2.lt_of_ne hside.2⟩
  have hxF : x ∈ openRegion (band ε (-A) A M) := mem_openRegion_band.2 ⟨hxt.symm ▸ htA, hx2⟩
  have hhxF := hh.mapsTo_frame hxF
  have hhxt : tilt ε (h x) = t := by
    have : h x ∈ segment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2 :=
      hh.image_level hM hA ht ▸
        mem_image_of_mem h ((mem_segment_levelEnds hM).2 ⟨hxt, Ioo_subset_Icc_self hx2⟩)
    exact ((mem_segment_levelEnds hM).1 this).1
  have hcl : IsClosed (h '' (diagramSupport D ∪ F) ∪ (openRegion (band ε (-A) A M))ᶜ) :=
    (((isSegmentUnion_diagramSupport D).isCompact.union hF).image h.continuous).isClosed.union
      (isOpen_openRegion _).isClosed_compl
  have hsegF : segment ℝ (h x) x ⊆ openRegion (band ε (-A) A M) :=
    (convex_openRegion _).segment_subset hhxF hxF
  obtain ⟨ρ, hρ, hρsub⟩ := (isSegmentUnion_segment (h x) x).isCompact.exists_cthickening_subset_open
    hcl.isOpen_compl (fun y hy h' =>
      h'.elim (hfree.notMem_of_mem_left hy) fun h'' => h'' (hsegF hy))
  let δ := ρ / (1 + |ε|)
  have hδ : 0 < δ := div_pos hρ (by linarith [abs_nonneg ε])
  let lo := min (h x).2 x.2
  let hi := max (h x).2 x.2
  obtain ⟨l, hl, hfix, hend, -, hdir⟩ := exists_pushes_slide (levelBox ε t δ lo hi)
    (v := h x) (w := x)
    (fun i => by
      fin_cases i <;> simp [levelBox, hhxt, hδ, -tilt_apply] <;>
        linarith [min_le_left (h x).2 x.2, le_max_left (h x).2 x.2])
    (fun i => by
      fin_cases i <;> simp [levelBox, hxt, hδ, -tilt_apply] <;>
        linarith [min_le_right (h x).2 x.2, le_max_right (h x).2 x.2])
  have hoff : ∀ y, (y ∈ h '' (diagramSupport D ∪ F) ∨ y ∉ openRegion (band ε (-A) A M)) →
      motion l y = y := fun y hy => by
    have hall : ∃ i, levelBox ε t δ lo hi i y ≤ 0 := by
      by_contra hne
      push Not at hne
      have h0 := hne 0
      have h1 := hne 1
      have h2 := hne 2
      have h3 := hne 3
      simp [levelBox, -tilt_apply] at h0 h1 h2 h3
      refine hρsub ?_ (hy.imp _root_.id _root_.id)
      let Y := min hi (max lo y.2)
      have hYI : Y ∈ segment ℝ (h x).2 x.2 := by
        rw [segment_eq_uIcc]
        exact ⟨le_min (min_le_max) (le_max_left _ _), min_le_left _ _⟩
      have hYy : |y.2 - Y| ≤ δ := by
        rw [abs_le]
        rcases le_total y.2 lo with hlow | hlow
        · rw [show Y = lo by simp [Y, max_eq_left hlow, lo, hi]]
          constructor <;> linarith
        rcases le_total y.2 hi with hhigh | hhigh
        · rw [show Y = y.2 by simp [Y, max_eq_right hlow, min_eq_right hhigh]]
          constructor <;> linarith
        · rw [show Y = hi by simp [Y, max_eq_right hlow, min_eq_left hhigh]]
          constructor <;> linarith
      refine Metric.mem_cthickening_of_dist_le y (t - ε * Y, Y) ρ _ ?_ ?_
      · obtain ⟨r, hr, hrY⟩ := (segment_eq_image_lineMap ℝ (h x).2 x.2 ▸ hYI :
          Y ∈ lineMap (h x).2 x.2 '' Icc (0 : ℝ) 1)
        rw [segment_eq_image_lineMap]
        refine ⟨r, hr, ?_⟩
        rw [tilt_apply] at hhxt hxt
        rw [← hrY]
        refine Prod.ext ?_ ?_ <;>
          simp only [lineMap_apply_module', Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
            Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        linear_combination (1 - r) * hhxt + r * hxt
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hρδ : ρ = δ + |ε| * δ := by
          simp only [δ]
          field_simp
        refine max_le ?_ (by nlinarith [abs_nonneg ε])
        rw [tilt_apply] at h0 h1
        have hε : |ε * (y.2 - Y)| ≤ |ε| * δ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hYy (abs_nonneg ε)
        rw [show y.1 - (t - ε * Y) = (y.1 + ε * y.2 - t) - ε * (y.2 - Y) by ring]
        refine (abs_sub _ _).trans ?_
        have : |y.1 + ε * y.2 - t| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
    obtain ⟨i, hi⟩ := hall
    rw [← List.take_length (l := l)]
    exact hfix _ y i hi
  obtain ⟨e, he⟩ := exists_homeomorph_motion hl
  have hdiag : EqOn (h.trans e) h (diagramSupport D ∪ F) := fun y hy => by
    rw [Homeomorph.trans_apply, he]
    exact hoff _ (Or.inl (mem_image_of_mem h hy))
  refine ⟨h.trans e, ⟨(Moves.of_eqOn (O := ∅) fun y hy => hdiag (Or.inl hy)).isAdapted hh.adapted,
    ?_, ?_,
    fun t' ht' => ?_, fun t' ht' y hy hyt => (hdiag (Or.inl hy)).trans (hh.mark t' ht' y hy hyt)⟩,
    by rw [Homeomorph.trans_apply, he, hend], hdiag⟩
  · filter_upwards [hh.far, (isCompact_band ε (-A) A M).compl_mem_cocompact] with y hy hyK
    rw [Homeomorph.trans_apply, he, hy]
    exact hoff y (Or.inr fun h' => hyK (openRegion_subset_closedRegion h'))
  · intro y hy hyo
    rw [Homeomorph.trans_apply, he, hh.fixed y hy hyo]
    exact hoff y (Or.inr hyo)
  -- every level is carried into its line, so onto itself
  obtain ⟨hne, hloK, -, hhiK, -, -⟩ :=
    isChord_levelEnds (ε := ε) hM (hT t' ht').1 (hT t' ht').2
  have hends : ∀ y ∈ closedRegion (band ε (-A) A M), y ∉ openRegion (band ε (-A) A M) →
      h.trans e y = y := fun y hy hyo => by
    rw [Homeomorph.trans_apply, he, hh.fixed y hy hyo]
    exact hoff y (Or.inr hyo)
  have hedge : ∀ y : ℝ × ℝ, y.2 = -M ∨ y.2 = M → y ∉ openRegion (band ε (-A) A M) :=
    fun y hy h' => by
    have h'' := (mem_openRegion_band.1 h').2
    rcases hy with hy | hy <;> rw [hy] at h''
    exacts [lt_irrefl _ h''.1, lt_irrefl _ h''.2]
  have hline : ∀ y, tilt ε y = t' →
      acrossLine (levelEnds ε t' M).1 (levelEnds ε t' M).2 y = 0 := fun y hy => by
    rw [tilt_apply] at hy
    simp only [acrossLine_apply, det2, levelEnds, Prod.fst_sub, Prod.snd_sub]
    linear_combination (-2 * M) * hy
  have himage := image_segment_eq
    (f := fun s => h.trans e (lineMap (levelEnds ε t' M).1 (levelEnds ε t' M).2 s))
    ((h.trans e).continuous.comp lineMap_continuous).continuousOn
    (fun u _ v _ huv => lineMap_injective ℝ hne ((h.trans e).injective huv)) hne (fun s hs => by
      have hmem : h (lineMap (levelEnds ε t' M).1 (levelEnds ε t' M).2 s) ∈
          segment ℝ (levelEnds ε t' M).1 (levelEnds ε t' M).2 :=
        hh.level t' ht' ▸ mem_image_of_mem h (by rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩)
      obtain ⟨r, hr⟩ := hdir (h (lineMap (levelEnds ε t' M).1 (levelEnds ε t' M).2 s))
      have h1 := ((mem_segment_levelEnds hM).1 hmem).1
      have h2 : tilt ε (h.trans e (lineMap (levelEnds ε t' M).1 (levelEnds ε t' M).2 s)) = t' := by
        rw [Homeomorph.trans_apply, he, hr, map_add, map_smul, map_sub, hxt, hhxt, sub_self,
          smul_zero, add_zero, h1]
      exact hline _ h2)
  simp only [lineMap_apply_zero, lineMap_apply_one, hends _ hloK (hedge _ (Or.inl rfl)),
    hends _ hhiK (hedge _ (Or.inr rfl))] at himage
  refine Eq.trans ?_ himage
  rw [segment_eq_image_lineMap, image_image]

end FloerLinks.SameLink
