/-
Bands kept by a homeomorphism that keeps levels.
-/
import Canon.Lemmas.FloerLinks.SameLink.Grid

/-!
# Bands kept

A homeomorphism that is the identity far out and on the boundary of a frame and keeps some levels
keeps the band between any two of them.  Within a band a segment of a diagram is the segment
between its points at the extreme levels.

## Main definitions

* `FloerLinks.SameLink.gridSet`: the boundary of the frame and the levels.
* `FloerLinks.SameLink.IsGridMap`: the state after the levels are in place.

## Main results

* `FloerLinks.SameLink.IsGridMap.mapsTo_band`, `IsGridMap.notMem_band`: bands are kept.
* `FloerLinks.SameLink.IsGridMap.of_moves`: moves inside a band keep the grid.
* `FloerLinks.SameLink.segment_levelPoint`: a segment between two levels.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

/-- The boundary of the frame and the levels inside it. -/
noncomputable def gridSet (ε A M : ℝ) (T : Finset ℝ) : Set (ℝ × ℝ) :=
  segment ℝ (levelEnds ε (-A) M).1 (levelEnds ε A M).1 ∪
    segment ℝ (levelEnds ε (-A) M).2 (levelEnds ε A M).2 ∪
    ⋃ t ∈ insert (-A) (insert A T), segment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2

/-- The image of the diagram is polygonal with straight over branches, far out and on the frame
nothing moves, the levels are kept and their meetings with the diagram fixed. -/
structure IsGridMap (D : DrawnDiagram) (ε A M : ℝ) (T : Finset ℝ)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  /-- The image of the diagram is adapted. -/
  adapted : IsAdapted D h
  /-- Far out nothing moves. -/
  far : ∀ᶠ x in cocompact (ℝ × ℝ), h x = x
  /-- On the boundary of the frame nothing moves. -/
  fixed : ∀ x ∈ closedRegion (band ε (-A) A M), x ∉ openRegion (band ε (-A) A M) → h x = x
  /-- The levels are kept. -/
  level : ∀ t ∈ T, h '' segment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2 =
    segment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2
  /-- The meetings of the levels with the diagram are fixed. -/
  mark : ∀ t ∈ T, ∀ x ∈ diagramSupport D, tilt ε x = t → h x = x

variable {D : DrawnDiagram} {ε A M a b t : ℝ} {T : Finset ℝ} {x : ℝ × ℝ}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- The levels, the sides of the frame included, are kept. -/
theorem IsGridMap.image_level (hM : 0 < M) (hA : 0 < A) (hh : IsGridMap D ε A M T h)
    (ht : t ∈ insert (-A) (insert A T)) :
    h '' segment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2 =
      segment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2 := by
  rcases Finset.mem_insert.1 ht with rfl | ht
  · refine (image_congr fun y hy => ?_).trans (image_id _)
    rw [mem_segment_levelEnds hM] at hy
    refine hh.fixed y (mem_closedRegion_band.2 ⟨⟨hy.1.ge, by linarith [hy.1]⟩, hy.2⟩) fun hy' => ?_
    exact (mem_openRegion_band.1 hy').1.1.ne' hy.1
  rcases Finset.mem_insert.1 ht with rfl | ht
  · refine (image_congr fun y hy => ?_).trans (image_id _)
    rw [mem_segment_levelEnds hM] at hy
    refine hh.fixed y (mem_closedRegion_band.2 ⟨⟨by linarith [hy.1], hy.1.le⟩, hy.2⟩) fun hy' => ?_
    exact (mem_openRegion_band.1 hy').1.2.ne hy.1
  · exact hh.level t ht

/-- The frame is kept. -/
theorem IsGridMap.mapsTo_frame (hh : IsGridMap D ε A M T h) :
    MapsTo h (openRegion (band ε (-A) A M)) (openRegion (band ε (-A) A M)) :=
  mapsTo_openRegion_of_frontier band_linear_ne_zero hh.far hh.fixed

/-- The band between two levels that are kept is kept. -/
theorem IsGridMap.mapsTo_band (hM : 0 < M) (hA : 0 < A) (hh : IsGridMap D ε A M T h)
    (ha : a ∈ insert (-A) (insert A T)) (hb : b ∈ insert (-A) (insert A T)) (ha' : -A ≤ a)
    (hb' : b ≤ A) : MapsTo h (openRegion (band ε a b M)) (openRegion (band ε a b M)) := by
  intro y hy
  have hy' := mem_openRegion_band.1 hy
  have hab : a < b := hy'.1.1.trans hy'.1.2
  have hsub : openRegion (band ε a b M) ⊆ openRegion (band ε (-A) A M) := fun z hz => by
    rw [mem_openRegion_band] at hz ⊢
    exact ⟨⟨ha'.trans_lt hz.1.1, hz.1.2.trans_le hb'⟩, hz.2⟩
  have hmid : tilt ε (levelEnds ε ((a + b) / 2) M).1 = (a + b) / 2 := by simp [levelEnds]
  have hfix : h (levelEnds ε ((a + b) / 2) M).1 = (levelEnds ε ((a + b) / 2) M).1 := by
    refine hh.fixed _ (mem_closedRegion_band.2 ⟨?_, left_mem_Icc.2 (by linarith)⟩) fun h' => ?_
    · rw [hmid]; constructor <;> linarith
    · exact lt_irrefl _ (mem_openRegion_band.1 h').2.1
  have hcl : (levelEnds ε ((a + b) / 2) M).1 ∈ closure (openRegion (band ε a b M)) := by
    refine mem_closure_openRegion hy (mem_closedRegion_band.2 ⟨?_, left_mem_Icc.2 (by linarith)⟩)
    rw [hmid]; constructor <;> linarith
  have key : ∀ (ℓ : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (c : ℝ), c ∈ insert (-A) (insert A T) →
      (∀ z, ℓ z = 0 ↔ tilt ε z = c) → tilt ε y ≠ c →
      (∀ z ∈ openRegion (band ε a b M), tilt ε z ≠ c) →
      0 < ℓ (levelEnds ε ((a + b) / 2) M).1 → 0 < ℓ (h y) := by
    intro ℓ c hc hzero _ hne hpos
    refine pos_of_image_chord (O := openRegion (band ε (-A) A M))
      (convex_openRegion _).isPreconnected
      (fun z hz => hh.mapsTo_frame (hsub hz)) (fun z hz h0 => ?_) (hh.image_level hM hA hc)
      (disjoint_left.2 fun z hz hz' => hne z hz ((mem_segment_levelEnds hM).1 hz').1) hcl
      (by rwa [hfix]) y hy
    exact (mem_segment_levelEnds hM).2
      ⟨(hzero z).1 h0, Ioo_subset_Icc_self (mem_openRegion_band.1 hz).2⟩
  have hF := mem_openRegion_band.1 (hh.mapsTo_frame (hsub hy))
  refine mem_openRegion_band.2 ⟨⟨?_, ?_⟩, hF.2⟩
  · have := key ((tilt ε).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) a) a ha
      (fun z => by simp [sub_eq_zero]) hy'.1.1.ne'
      (fun z hz => (mem_openRegion_band.1 hz).1.1.ne') (by simp [hmid]; linarith)
    simpa using this
  · have := key (AffineMap.const ℝ (ℝ × ℝ) b - (tilt ε).toAffineMap) b hb
      (fun z => by simp [sub_eq_zero, eq_comm]) hy'.1.2.ne
      (fun z hz => (mem_openRegion_band.1 hz).1.2.ne) (by simp [hmid]; linarith)
    simpa using this

/-- The inverse keeps what a grid map keeps outside the diagram. -/
theorem IsGridMap.mem_band_of_apply_mem (hM : 0 < M) (hA : 0 < A) (hh : IsGridMap D ε A M T h)
    (ha : a ∈ insert (-A) (insert A T)) (hb : b ∈ insert (-A) (insert A T)) (ha' : -A ≤ a)
    (hb' : b ≤ A) (hx : h x ∈ openRegion (band ε a b M)) : x ∈ openRegion (band ε a b M) := by
  by_contra hxo
  have hxF : x ∈ openRegion (band ε (-A) A M) := by
    by_contra hout
    have hin : h x ∈ openRegion (band ε (-A) A M) := by
      rw [mem_openRegion_band] at hx ⊢
      exact ⟨⟨ha'.trans_lt hx.1.1, hx.1.2.trans_le hb'⟩, hx.2⟩
    by_cases hxK : x ∈ closedRegion (band ε (-A) A M)
    · exact hout (hh.fixed x hxK hout ▸ hin)
    · have hsymm : MapsTo h.symm (openRegion (band ε (-A) A M)) (openRegion (band ε (-A) A M)) :=
        mapsTo_openRegion_of_frontier band_linear_ne_zero
          (hh.far.mono fun y hy => by rw [h.symm_apply_eq]; exact hy.symm)
          fun y hy hyo => by rw [h.symm_apply_eq]; exact (hh.fixed y hy hyo).symm
      exact hout (h.symm_apply_apply x ▸ hsymm hin)
  obtain ⟨hxt, hxy⟩ := mem_openRegion_band.1 hxF
  have hxy' := Ioo_subset_Icc_self hxy
  have hnot : ∀ c ∈ insert (-A) (insert A T), (c = a ∨ c = b) → tilt ε x ≠ c := by
    intro c hc hcab heq
    have hmem : h x ∈ segment ℝ (levelEnds ε c M).1 (levelEnds ε c M).2 :=
      hh.image_level hM hA hc ▸ mem_image_of_mem h ((mem_segment_levelEnds hM).2 ⟨heq, hxy'⟩)
    have h1 := ((mem_segment_levelEnds hM).1 hmem).1
    obtain ⟨hab, -⟩ := mem_openRegion_band.1 hx
    rcases hcab with rfl | rfl
    · exact hab.1.ne' h1
    · exact hab.2.ne h1
  obtain ⟨hxab, -⟩ := mem_openRegion_band.1 hx
  rcases lt_or_ge (tilt ε x) a with hlt | hge
  · have := mem_openRegion_band.1 (hh.mapsTo_band hM hA (Finset.mem_insert_self _ _) ha le_rfl
      (hxab.1.le.trans (hxab.2.le.trans hb'))
      (mem_openRegion_band.2 ⟨⟨hxt.1, hlt⟩, hxy⟩ : x ∈ openRegion (band ε (-A) a M)))
    linarith [this.1.2, hxab.1]
  rcases lt_or_ge b (tilt ε x) with hlt' | hle'
  · have := mem_openRegion_band.1 (hh.mapsTo_band hM hA hb
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (ha'.trans (hxab.1.le.trans hxab.2.le)) le_rfl
      (mem_openRegion_band.2 ⟨⟨hlt', hxt.2⟩, hxy⟩ : x ∈ openRegion (band ε b A M)))
    linarith [this.1.1, hxab.2]
  exact hxo (mem_openRegion_band.2 ⟨⟨hge.lt_of_ne (hnot a ha (Or.inl rfl)).symm,
    hle'.lt_of_ne (hnot b hb (Or.inr rfl))⟩, hxy⟩)

/-- A grid map keeps the grid. -/
theorem IsGridMap.image_gridSet (hM : 0 < M) (hA : 0 < A) (hh : IsGridMap D ε A M T h) :
    h '' gridSet ε A M T = gridSet ε A M T := by
  have hrim : ∀ y, (tilt ε y ∈ Icc (-A) A) → y.2 = -M ∨ y.2 = M → h y = y := by
    intro y hy hy2
    refine hh.fixed y (mem_closedRegion_band.2 ⟨hy, ?_⟩) fun h' => ?_
    · rcases hy2 with h2 | h2 <;> rw [h2] <;> constructor <;> linarith
    · have h3 := (mem_openRegion_band.1 h').2
      rcases hy2 with h2 | h2 <;> rw [h2] at h3
      · exact lt_irrefl _ h3.1
      · exact lt_irrefl _ h3.2
  have hlow : ∀ (i : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ), (i = Prod.fst ∨ i = Prod.snd) →
      h '' segment ℝ (i (levelEnds ε (-A) M)) (i (levelEnds ε A M)) =
        segment ℝ (i (levelEnds ε (-A) M)) (i (levelEnds ε A M)) := by
    intro i hi
    refine (image_congr fun y hy => ?_).trans (image_id _)
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hy
    refine hrim _ ?_ ?_
    · rcases hi with rfl | rfl <;>
        simp only [levelEnds, lineMap_apply_module', tilt_apply, Prod.fst_add, Prod.smul_fst,
          Prod.fst_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mem_Icc] <;>
        constructor <;> nlinarith
    · rcases hi with rfl | rfl
      · exact Or.inl (by simp [levelEnds, lineMap_apply_module'])
      · exact Or.inr (by simp [levelEnds, lineMap_apply_module'])
  simp only [gridSet, image_union, image_iUnion₂, hlow _ (Or.inl rfl), hlow _ (Or.inr rfl)]
  exact congrArg _ (iUnion₂_congr fun t ht => hh.image_level hM hA ht)

/-- The grid is a polygonal graph. -/
theorem isSegmentUnion_gridSet (ε A M : ℝ) (T : Finset ℝ) :
    IsSegmentUnion (gridSet ε A M T) := by
  classical
  refine ⟨insert ((levelEnds ε (-A) M).1, (levelEnds ε A M).1)
    (insert ((levelEnds ε (-A) M).2, (levelEnds ε A M).2)
      ((insert (-A) (insert A T)).image fun t => levelEnds ε t M)), ?_⟩
  rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, Finset.set_biUnion_finset_image,
    gridSet, union_assoc]

/-- A move within a bounded set keeps a homeomorphism the identity far out. -/
theorem MovesWithin.eventually_eq {O K : Set (ℝ × ℝ)} {h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hm : MovesWithin D O h h') (hK : IsCompact K) (hOK : O ⊆ K)
    (hfar : ∀ᶠ y in cocompact (ℝ × ℝ), h y = y) : ∀ᶠ y in cocompact (ℝ × ℝ), h' y = y := by
  filter_upwards [hfar, hK.compl_mem_cocompact] with y hy hyK
  rw [hm.2 y fun h'' => hyK (hOK (hy ▸ h'')), hy]

/-- Points of the grid are off a band between two levels that no level separates. -/
theorem notMem_band_of_mem_gridSet (hM : 0 < M) (hgap : ∀ t ∈ T, t ∉ Ioo a b) (ha' : -A ≤ a)
    (hb' : b ≤ A) (hx : x ∈ gridSet ε A M T) : x ∉ openRegion (band ε a b M) := by
  intro h'
  obtain ⟨hxt, hxy⟩ := mem_openRegion_band.1 h'
  rcases hx with (hx | hx) | hx
  · rw [segment_eq_image_lineMap] at hx
    obtain ⟨r, -, rfl⟩ := hx
    simp [levelEnds, lineMap_apply_module'] at hxy
  · rw [segment_eq_image_lineMap] at hx
    obtain ⟨r, -, rfl⟩ := hx
    simp [levelEnds, lineMap_apply_module'] at hxy
  · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
    rw [((mem_segment_levelEnds hM).1 hx).1] at hxt
    rcases Finset.mem_insert.1 ht with rfl | ht
    · linarith [hxt.1]
    rcases Finset.mem_insert.1 ht with rfl | ht
    · linarith [hxt.2]
    · exact hgap t ht hxt

/-- Moves that change nothing on the grid or the diagram that is sent off a band keep the grid. -/
theorem IsGridMap.of_moves (hM : 0 < M) (hA : 0 < A) (hh : IsGridMap D ε A M T h)
    (hgap : ∀ t ∈ T, t ∉ Ioo a b) (ha' : -A ≤ a) (hb' : b ≤ A) {O : Set (ℝ × ℝ)}
    (hO : O ⊆ openRegion (band ε a b M)) {O' : Set (ℝ × ℝ)} {h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hm : Moves D O' h h')
    (hfar : ∀ᶠ y in cocompact (ℝ × ℝ), h' y = y)
    (heq : ∀ y ∈ gridSet ε A M T ∪ diagramSupport D, h y ∉ O → h' y = h y) :
    IsGridMap D ε A M T h' := by
  have hgrid : ∀ y ∈ gridSet ε A M T, h' y = h y := fun y hy => by
    refine heq y (Or.inl hy) fun h'' => ?_
    exact notMem_band_of_mem_gridSet hM hgap ha' hb'
      (hh.image_gridSet hM hA ▸ mem_image_of_mem h hy) (hO h'')
  have hlevel : ∀ t ∈ insert (-A) (insert A T),
      segment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2 ⊆ gridSet ε A M T :=
    fun t ht y hy => Or.inr (mem_iUnion₂.2 ⟨t, ht, hy⟩)
  refine ⟨hm.isAdapted hh.adapted, hfar, fun y hy hyo => ?_, fun t ht => ?_,
    fun t ht y hy hyt => ?_⟩
  · obtain ⟨hyt, hy2⟩ := mem_closedRegion_band.1 hy
    refine (hgrid y ?_).trans (hh.fixed y hy hyo)
    rcases hy2.1.eq_or_lt with h1 | h1
    · refine Or.inl (Or.inl ?_)
      rw [segment_eq_image_lineMap]
      refine ⟨(tilt ε y + A) / (2 * A), ⟨div_nonneg (by linarith [hyt.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hyt.2])⟩, ?_⟩
      rw [tilt_apply, ← h1]
      refine Prod.ext ?_ ?_ <;> simp [levelEnds, lineMap_apply_module', ← h1]
      field_simp
      ring
    rcases hy2.2.eq_or_lt with h2 | h2
    · refine Or.inl (Or.inr ?_)
      rw [segment_eq_image_lineMap]
      refine ⟨(tilt ε y + A) / (2 * A), ⟨div_nonneg (by linarith [hyt.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hyt.2])⟩, ?_⟩
      rw [tilt_apply, h2]
      refine Prod.ext ?_ ?_ <;> simp [levelEnds, lineMap_apply_module', h2]
      field_simp
      ring
    rcases hyt.1.eq_or_lt with h3 | h3
    · exact hlevel _ (Finset.mem_insert_self _ _)
        ((mem_segment_levelEnds hM).2 ⟨h3.symm, hy2⟩)
    rcases hyt.2.eq_or_lt with h4 | h4
    · exact hlevel _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        ((mem_segment_levelEnds hM).2 ⟨h4, hy2⟩)
    exact absurd (mem_openRegion_band.2 ⟨⟨h3, h4⟩, h1, h2⟩) hyo
  · exact (image_congr fun y hy => hgrid y (hlevel t (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem ht)) hy)).trans (hh.level t ht)
  · refine (heq y (Or.inr hy) fun h'' => ?_).trans (hh.mark t ht y hy hyt)
    rw [hh.mark t ht y hy hyt] at h''
    exact hgap t ht (hyt ▸ (mem_openRegion_band.1 (hO h'')).1)

/-- The points of a segment between two of its levels. -/
theorem segment_levelPoint (hinj : InjOn (tilt ε) (specialPoints D)) {e : Fin D.numEdges}
    (hab : a ≤ b) (ha : a ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)))
    (hb : b ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e))) :
    segment ℝ (levelPoint D ε e a) (levelPoint D ε e b) =
      segment ℝ (D.tail e) (D.head e) ∩ {x | tilt ε x ∈ Icc a b} := by
  refine Subset.antisymm (fun x hx => ⟨?_, ?_⟩) ?_
  · exact (convex_segment _ _).segment_subset (levelPoint_mem_segment hinj ha)
      (levelPoint_mem_segment hinj hb) hx
  · have := mem_image_of_mem (tilt ε).toAffineMap hx
    rw [image_segment] at this
    simp only [LinearMap.coe_toAffineMap, tilt_levelPoint hinj, segment_eq_Icc hab] at this
    exact this
  · rintro x ⟨hx, hxt⟩
    obtain ⟨s, -, rfl⟩ := mem_segment_iff.1 hx
    have hxs := hxt
    rw [mem_ofPred_eq] at hxs
    have hd := sub_ne_zero.2 (tilt_tail_ne_head hinj e).symm
    rw [← levelPoint_eq hinj (s := s) rfl]
    rcases hab.eq_or_lt with rfl | hlt
    · rw [le_antisymm hxs.2 hxs.1]
      exact left_mem_segment ℝ _ _
    · rw [segment_eq_image_lineMap]
      refine ⟨(tilt ε (point D e s) - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hxs.1)
        (sub_pos.2 hlt).le, (div_le_one (sub_pos.2 hlt)).2 (by linarith [hxs.2])⟩, ?_⟩
      simp only [levelPoint, point, ← apply_lineMap]
      congr 1
      rw [lineMap_apply_ring']
      have hne : b - a ≠ 0 := (sub_pos.2 hlt).ne'
      field_simp
      ring

end FloerLinks.SameLink
