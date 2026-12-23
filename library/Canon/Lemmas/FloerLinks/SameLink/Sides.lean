/-
Regions between chords that are kept.
-/
import Canon.Lemmas.FloerLinks.SameLink.Chord
import Canon.Lemmas.FloerLinks.SameLink.Points

/-!
# Regions between chords

Inside a region the chords already straightened bound smaller convex regions, each named by one of
its boundary points.  A homeomorphism that keeps the region, these chords and that point keeps the
smaller region, so the next chord is straightened without disturbing the others.

## Main definitions

* `FloerLinks.SameLink.sideOf`: the side of a line on which a given point lies.
* `FloerLinks.SameLink.sidesRegion`: a region cut down to the sides of a point.
* `FloerLinks.SameLink.IsAdapted`: the image of a diagram is polygonal, over branches straight.

## Main results

* `FloerLinks.SameLink.mapsTo_sidesRegion`: the smaller region is kept.
* `FloerLinks.SameLink.mapsTo_openRegion_of_frontier`: a frame is kept.
* `FloerLinks.SameLink.eventually_notMem_or_mem`: crossings and the smaller region.
* `FloerLinks.SameLink.exists_moves_chords`: disjoint chords are straightened.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

/-- The image of the diagram is polygonal and the images of the over branches are straight at the
crossings. -/
def IsAdapted (D : DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  IsSegmentUnion (h '' diagramSupport D) ∧
    ∀ c s s', CrossesAt D c s s' → ∃ u, IsOverDirection D h c s u

variable {D : DrawnDiagram}

/-- Moves keep a homeomorphism adapted. -/
theorem Moves.isAdapted {O : Set (ℝ × ℝ)} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hm : Moves D O h h')
    (ha : IsAdapted D h) : IsAdapted D h' := by
  refine ⟨?_, fun c s s' hx => ?_⟩
  · obtain ⟨l, hl, -, -, he⟩ := hm
    rw [image_congr he, image_comp]
    exact ha.1.image_motion hl
  · obtain ⟨u, hu⟩ := ha.2 c s s' hx
    exact hm.exists_isOverDirection hx hu

/-- A move within a set keeps the points that are sent into it there. -/
theorem MovesWithin.mapsTo {O X : Set (ℝ × ℝ)} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hm : MovesWithin D O h h') (hX : MapsTo h X O) : MapsTo h' X O := fun x hx => by
  by_contra hout
  obtain ⟨y, hy⟩ := h.surjective (h' x)
  have hyx : y = x := h'.injective (by rw [hm.2 y (by rwa [hy]), hy])
  exact hout (hy ▸ hyx ▸ hX hx)

/-- The affine function of the line through `P.1` and `P.2` that is positive at `x`. -/
def sideOf (C : (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  acrossLine C.1 C.2 x • acrossLine C.1 C.2

/-- The value of the side function. -/
theorem sideOf_apply (C : (ℝ × ℝ) × (ℝ × ℝ)) (x y : ℝ × ℝ) :
    sideOf C x y = acrossLine C.1 C.2 x * acrossLine C.1 C.2 y := rfl

/-- The region cut down to the sides of `x` of finitely many chords. -/
noncomputable def sidesRegion (P₀ : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) (C : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (x : ℝ × ℝ) : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ) :=
  C.toList.map (sideOf · x) ++ P₀

variable {P₀ : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)} {C : Finset ((ℝ × ℝ) × (ℝ × ℝ))} {x y : ℝ × ℝ}

/-- Membership in the smaller open region. -/
theorem mem_openRegion_sides :
    y ∈ openRegion (sidesRegion P₀ C x) ↔
      y ∈ openRegion P₀ ∧ ∀ S ∈ C, 0 < sideOf S x y := by
  simp only [openRegion, sidesRegion, List.mem_append, List.mem_map, Finset.mem_toList,
    mem_ofPred_eq]
  exact ⟨fun h => ⟨fun ℓ hℓ => h ℓ (Or.inr hℓ), fun S hS => h _ (Or.inl ⟨S, hS, rfl⟩)⟩,
    fun h ℓ hℓ => hℓ.elim (fun ⟨S, hS, he⟩ => he ▸ h.2 S hS) (h.1 ℓ)⟩

/-- Membership in the smaller closed region. -/
theorem mem_closedRegion_sides :
    y ∈ closedRegion (sidesRegion P₀ C x) ↔
      y ∈ closedRegion P₀ ∧ ∀ S ∈ C, 0 ≤ sideOf S x y := by
  simp only [closedRegion, sidesRegion, List.mem_append, List.mem_map, Finset.mem_toList,
    mem_ofPred_eq]
  exact ⟨fun h => ⟨fun ℓ hℓ => h ℓ (Or.inr hℓ), fun S hS => h _ (Or.inl ⟨S, hS, rfl⟩)⟩,
    fun h ℓ hℓ => hℓ.elim (fun ⟨S, hS, he⟩ => he ▸ h.2 S hS) (h.1 ℓ)⟩

/-- A chord of a region: two different points off the open region with the segment between them
in it. -/
def IsChord (P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) (S : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  S.1 ≠ S.2 ∧ S.1 ∈ closedRegion P ∧ S.1 ∉ openRegion P ∧ S.2 ∈ closedRegion P ∧
    S.2 ∉ openRegion P ∧ openSegment ℝ S.1 S.2 ⊆ openRegion P

/-- A chord is the part of its line in the closed region. -/
theorem IsChord.mem_segment {P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)} {S : (ℝ × ℝ) × (ℝ × ℝ)}
    (hS : IsChord P S) (hy : y ∈ closedRegion P) (h0 : acrossLine S.1 S.2 y = 0) :
    y ∈ segment ℝ S.1 S.2 := by
  obtain ⟨hne, -, hao, -, hbo, hopen⟩ := hS
  obtain ⟨r, rfl⟩ := exists_eq_lineMap hne h0
  rw [segment_eq_image_lineMap]
  exact ⟨r, mem_segment_of_mem_closedRegion hao hbo hopen hy, rfl⟩

/-- The side function vanishes on its chord. -/
theorem sideOf_eq_zero {S : (ℝ × ℝ) × (ℝ × ℝ)} (hy : y ∈ segment ℝ S.1 S.2) :
    sideOf S x y = 0 := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨r, -, rfl⟩ := hy
  rw [sideOf_apply, acrossLine_lineMap, mul_zero]

/-- A connected subset of a region that misses a chord is on one side of it. -/
theorem IsChord.sideOf_pos {P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)} {S : (ℝ × ℝ) × (ℝ × ℝ)}
    (hS : IsChord P S) {X : Set (ℝ × ℝ)} (hX : IsPreconnected X) (hXP : X ⊆ closedRegion P)
    (hXS : Disjoint X (segment ℝ S.1 S.2)) (hx : x ∈ X) (hy : y ∈ X) : 0 < sideOf S x y := by
  have hne : ∀ z ∈ X, acrossLine S.1 S.2 z ≠ 0 := fun z hz h0 =>
    hXS.notMem_of_mem_left hz (hS.mem_segment (hXP hz) h0)
  refine pos_of_isPreconnected continuous_id hX (fun z hz => ?_) (subset_closure hx) ?_ y hy
  · rw [_root_.id, sideOf_apply]
    exact mul_ne_zero (hne x hx) (hne z hz)
  · rw [_root_.id, sideOf_apply]
    exact mul_self_pos.2 (hne x hx)

/-- A homeomorphism that keeps a region, finitely many of its chords and a boundary point off
them keeps the region on the sides of this point. -/
theorem mapsTo_sidesRegion {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (h₀ : MapsTo h (openRegion P₀) (openRegion P₀))
    (hC : ∀ S ∈ C, IsChord P₀ S ∧ h '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2)
    (hx : x ∈ closedRegion P₀) (hxx : h x = x) (hxC : ∀ S ∈ C, x ∉ segment ℝ S.1 S.2) :
    MapsTo h (openRegion (sidesRegion P₀ C x)) (openRegion (sidesRegion P₀ C x)) := by
  intro y hy
  refine mem_openRegion_sides.2 ⟨h₀ (mem_openRegion_sides.1 hy).1, fun S hS => ?_⟩
  obtain ⟨hchord, himage⟩ := hC S hS
  have hx0 : acrossLine S.1 S.2 x ≠ 0 := fun h0 => hxC S hS (hchord.mem_segment hx h0)
  have hcl : x ∈ closure (openRegion (sidesRegion P₀ C x)) :=
    mem_closure_openRegion hy (mem_closedRegion_sides.2
      ⟨hx, fun T _ => by rw [sideOf_apply]; exact mul_self_nonneg _⟩)
  refine pos_of_image_chord (O := openRegion P₀) (ℓ := sideOf S x)
    (convex_openRegion _).isPreconnected (fun z hz => h₀ (mem_openRegion_sides.1 hz).1)
    (fun z hz h0 => hchord.mem_segment (openRegion_subset_closedRegion hz) ?_) himage ?_ hcl ?_ y hy
  · rw [sideOf_apply] at h0
    exact (mul_eq_zero.1 h0).resolve_left hx0
  · exact disjoint_left.2 fun z hz hzS =>
      ((mem_openRegion_sides.1 hz).2 S hS).ne' (sideOf_eq_zero hzS)
  · rw [hxx, sideOf_apply]
    exact mul_self_pos.2 hx0

/-- A crossing off the chords is sent into the region on the sides of a point, or its over branch
is sent out of it. -/
theorem eventually_notMem_or_mem {c : Fin D.numCrossings} {s : ℝ} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hC : ∀ S ∈ C, IsChord P₀ S ∧ h '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2)
    (hx : x ∈ closedRegion P₀) (hxC : ∀ S ∈ C, x ∉ segment ℝ S.1 S.2)
    (hin : h (point D (D.overEdge c) s) ∈ openRegion P₀)
    (hout : ∀ S ∈ C, point D (D.overEdge c) s ∉ segment ℝ S.1 S.2) :
    (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion (sidesRegion P₀ C x)) ∨
      h (point D (D.overEdge c) s) ∈ openRegion (sidesRegion P₀ C x) := by
  by_cases hall : ∀ T ∈ C, 0 < sideOf T x (h (point D (D.overEdge c) s))
  · exact Or.inr (mem_openRegion_sides.2 ⟨hin, hall⟩)
  push Not at hall
  obtain ⟨T, hT, hle⟩ := hall
  have hne : sideOf T x (h (point D (D.overEdge c) s)) ≠ 0 := fun h0 => by
    rw [sideOf_apply] at h0
    have hmem := (hC T hT).1.mem_segment (openRegion_subset_closedRegion hin)
      ((mul_eq_zero.1 h0).resolve_left fun h00 => hxC T hT ((hC T hT).1.mem_segment hx h00))
    rw [← (hC T hT).2] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    exact hout T hT (h.injective hze ▸ hz)
  have hc : ContinuousAt (fun r => sideOf T x (h (point D (D.overEdge c) r))) s :=
    ((sideOf T x).continuous_of_finiteDimensional.comp
      (h.continuous.comp lineMap_continuous)).continuousAt
  refine Or.inl ?_
  filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds (hle.lt_of_ne hne))] with r hr h'
  exact lt_asymm hr ((mem_openRegion_sides.1 h').2 T hT)

/-- A homeomorphism that is the identity far out and on the boundary of a bounded region keeps the
region. -/
theorem mapsTo_openRegion_of_frontier {P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)}
    (hP : ∀ ℓ ∈ P, ℓ.linear ≠ 0) {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hfar : ∀ᶠ x in cocompact (ℝ × ℝ), h x = x)
    (hfix : ∀ x ∈ closedRegion P, x ∉ openRegion P → h x = x) :
    MapsTo h (openRegion P) (openRegion P) := by
  have key : ∀ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), (∀ᶠ x in cocompact (ℝ × ℝ), e x = x) →
      (∀ x ∈ closedRegion P, x ∉ openRegion P → e x = x) →
      ∀ x ∉ closedRegion P, e x ∉ closedRegion P := by
    intro e hefar hefix x hx
    obtain ⟨ℓ, hℓ, hneg⟩ : ∃ ℓ ∈ P, ℓ x < 0 := by
      simpa [closedRegion, not_forall] using hx
    have hH : IsPreconnected {z | ℓ z < 0} :=
      ((convex_Iio (0 : ℝ)).affine_preimage ℓ).isPreconnected
    obtain ⟨v, hv⟩ : ∃ v, ℓ.linear v < 0 := by
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hP ℓ hℓ)
      rcases lt_or_gt_of_ne hv with h' | h'
      · exact ⟨v, h'⟩
      · exact ⟨-v, by rw [map_neg]; simpa using h'⟩
    have hvne : v ≠ 0 := fun h0 => by simp [h0] at hv
    have hlim : Tendsto (fun t : ℝ => x + t • v) atTop (cocompact (ℝ × ℝ)) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop x ?_
      refine Tendsto.congr' ?_ (tendsto_id.atTop_mul_const (norm_pos_iff.2 hvne))
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, _root_.id]
    obtain ⟨t, hte, ht⟩ := ((hlim.eventually hefar).and (eventually_ge_atTop (0 : ℝ))).exists
    have hy : ℓ (x + t • v) < 0 := by
      rw [add_comm, ← vadd_eq_add, AffineMap.map_vadd,
        map_smul, vadd_eq_add, smul_eq_mul]
      nlinarith
    have hout : ∀ z, ℓ z < 0 → z ∉ closedRegion P := fun z hz hc => (hc ℓ hℓ).not_gt hz
    have hcov : e '' {z | ℓ z < 0} ⊆ openRegion P ∪ (closedRegion P)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hc
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
      exact hout z hz (e.injective (hefix _ hc.2 hc.1) ▸ hc.2)
    have hdisj : e '' {z | ℓ z < 0} ∩ (openRegion P ∩ (closedRegion P)ᶜ) = ∅ :=
      eq_empty_of_forall_notMem fun z hz => hz.2.2 (openRegion_subset_closedRegion hz.2.1)
    rcases (hH.image e e.continuous.continuousOn).subset_or_subset (isOpen_openRegion P)
      (isClosed_closedRegion P).isOpen_compl (disjoint_iff_inter_eq_empty.2
        (eq_empty_of_forall_notMem fun z hz => hz.2 (openRegion_subset_closedRegion hz.1))) hcov
      with h' | h'
    · exact absurd (openRegion_subset_closedRegion (h' ⟨_, hy, hte⟩)) (hout _ hy)
    · exact h' ⟨x, hneg, rfl⟩
  have hfar' : ∀ᶠ x in cocompact (ℝ × ℝ), h.symm x = x :=
    hfar.mono fun x hx => by rw [h.symm_apply_eq]; exact hx.symm
  have hfix' : ∀ x ∈ closedRegion P, x ∉ openRegion P → h.symm x = x := fun x hx hxo => by
    rw [h.symm_apply_eq]; exact (hfix x hx hxo).symm
  intro x hx
  by_contra hout
  have hxK : h x ∈ closedRegion P := by
    by_contra hK
    have h' := key h.symm hfar' hfix' _ hK
    rw [h.symm_apply_apply] at h'
    exact h' (openRegion_subset_closedRegion hx)
  exact hout (by rw [h.injective (hfix _ hxK hout)]; exact hx)

/-- Disjoint chords of a region inside the diagram, their ends kept, are straightened one after
the other. -/
theorem exists_moves_chords (hK : IsCompact (closedRegion P₀))
    (C : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
    ∀ (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), IsAdapted D h → MapsTo h (openRegion P₀) (openRegion P₀) →
      (∀ S ∈ C, IsChord P₀ S ∧ h S.1 = S.1 ∧ h S.2 = S.2 ∧
        segment ℝ S.1 S.2 ⊆ diagramSupport D) →
      (∀ S ∈ C, ∀ T ∈ C, S ≠ T → Disjoint (segment ℝ S.1 S.2) (segment ℝ T.1 T.2)) →
      (∀ c s s', CrossesAt D c s s' →
        (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion P₀) ∨
          h (point D (D.overEdge c) s) ∈ openRegion P₀ ∧
            ∀ S ∈ C, point D (D.overEdge c) s ∉ segment ℝ S.1 S.2) →
      ∃ h', MovesWithin D (openRegion P₀) h h' ∧
        ∀ S ∈ C, h' '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2 := by
  classical
  induction C using Finset.induction_on with
  | empty => exact fun h _ _ _ _ _ => ⟨h, MovesWithin.refl D _ h, by simp⟩
  | insert S C hSC ih =>
    intro h had h₀ hchord hdisj hcr
    obtain ⟨h₁, hm₁, hC₁⟩ := ih h had h₀ (fun T hT => hchord T (Finset.mem_insert_of_mem hT))
      (fun T hT T' hT' => hdisj T (Finset.mem_insert_of_mem hT) T' (Finset.mem_insert_of_mem hT'))
      fun c s s' hx => (hcr c s s' hx).imp id (fun h' =>
        ⟨h'.1, fun T hT => h'.2 T (Finset.mem_insert_of_mem hT)⟩)
    obtain ⟨hS, hS1, hS2, hsub⟩ := hchord S (Finset.mem_insert_self S C)
    obtain ⟨hne, hp, hpo, hq, hqo, hopen⟩ := id hS
    have h₁₀ : MapsTo h₁ (openRegion P₀) (openRegion P₀) := hm₁.mapsTo h₀
    have hp₁ : h₁ S.1 = S.1 := (hm₁.2 _ (by rwa [hS1])).trans hS1
    have hq₁ : h₁ S.2 = S.2 := (hm₁.2 _ (by rwa [hS2])).trans hS2
    have hmemK : segment ℝ S.1 S.2 ⊆ closedRegion P₀ :=
      (convex_closedRegion P₀).segment_subset hp hq
    have hside : ∀ T ∈ C, ∀ z ∈ segment ℝ S.1 S.2, 0 < sideOf T S.1 z := fun T hT z hz =>
      (hchord T (Finset.mem_insert_of_mem hT)).1.sideOf_pos (convex_segment _ _).isPreconnected
        hmemK (hdisj S (Finset.mem_insert_self S C) T (Finset.mem_insert_of_mem hT)
          fun h' => hSC (h' ▸ hT)) (left_mem_segment ℝ _ _) hz
    let P := sidesRegion P₀ C S.1
    have hsubP : openRegion P ⊆ openRegion P₀ := fun z hz => (mem_openRegion_sides.1 hz).1
    have hsubK : closedRegion P ⊆ closedRegion P₀ := fun z hz => (mem_closedRegion_sides.1 hz).1
    have hPK : IsCompact (closedRegion P) := hK.of_isClosed_subset (isClosed_closedRegion P) hsubK
    have hopen' : openSegment ℝ S.1 S.2 ⊆ openRegion P := fun z hz => mem_openRegion_sides.2
      ⟨hopen hz, fun T hT => hside T hT z (openSegment_subset_segment ℝ _ _ hz)⟩
    have hend : ∀ z ∈ segment ℝ S.1 S.2, z ∈ closedRegion P := fun z hz =>
      mem_closedRegion_sides.2 ⟨hmemK hz, fun T hT => (hside T hT z hz).le⟩
    have hmaps : MapsTo h₁ (openRegion P) (openRegion P) := mapsTo_sidesRegion h₁₀
      (fun T hT => ⟨(hchord T (Finset.mem_insert_of_mem hT)).1, hC₁ T hT⟩) hp hp₁
      fun T hT h' => (hside T hT _ (left_mem_segment ℝ _ _)).ne' (sideOf_eq_zero h')
    have hcr₁ : ∀ c s s', CrossesAt D c s s' →
        (∀ᶠ r in 𝓝 s, h₁ (point D (D.overEdge c) r) ∉ openRegion P) ∨
          h₁ (point D (D.overEdge c) s) ∈ openRegion P ∧
            (point D (D.overEdge c) s ∈ lineMap S.1 S.2 '' Icc (0 : ℝ) 1 →
              ∀ᶠ r in 𝓝 s, point D (D.overEdge c) r ∈ lineMap S.1 S.2 '' Icc (0 : ℝ) 1) := by
      intro c s s' hx
      rcases hcr c s s' hx with hoff | ⟨hin, hnot⟩
      · refine Or.inl (hoff.mono fun r hr => ?_)
        rw [hm₁.2 _ hr]
        exact fun h' => hr (hsubP h')
      have hin₁ : h₁ (point D (D.overEdge c) s) ∈ openRegion P₀ :=
        hm₁.mapsTo (X := {point D (D.overEdge c) s}) (fun z hz => hz ▸ hin) rfl
      refine (eventually_notMem_or_mem (fun T hT => ⟨(hchord T (Finset.mem_insert_of_mem hT)).1,
        hC₁ T hT⟩) hp (fun T hT h' => (hside T hT _ (left_mem_segment ℝ _ _)).ne'
          (sideOf_eq_zero h')) hin₁ fun T hT => hnot T (Finset.mem_insert_of_mem hT)).imp _root_.id
        fun h' => ⟨h', fun h'' => absurd (by rwa [segment_eq_image_lineMap])
          (hnot S (Finset.mem_insert_self S C))⟩
    obtain ⟨h₂, hm₂, hS₂⟩ := exists_moves_chord (D := D) hPK (h := h₁)
      lineMap_continuous.continuousOn (lineMap_injective ℝ hne).injOn
      (hend _ (left_mem_segment ℝ _ _)) (fun h' => hpo (hsubP h'))
      (hend _ (right_mem_segment ℝ _ _)) (fun h' => hqo (hsubP h')) hopen'
      (by rw [lineMap_apply_zero, hp₁]) (by rw [lineMap_apply_one, hq₁])
      (fun r hr => hmaps (hopen' (by
        rw [openSegment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩)))
      (hm₁.1.isAdapted had).1
      (fun r hr => mem_image_of_mem h₁ (hsub (by
        rw [segment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩)))
      (hm₁.1.isAdapted had).2 hcr₁
    rw [← segment_eq_image_lineMap] at hS₂
    refine ⟨h₂, hm₁.trans (hm₂.mono hsubP), fun T hT => ?_⟩
    rcases Finset.mem_insert.1 hT with rfl | hT
    · exact hS₂
    · refine (image_congr fun z hz => hm₂.2 z fun h' => ?_).trans (hC₁ T hT)
      have hz' : h₁ z ∈ segment ℝ T.1 T.2 := hC₁ T hT ▸ mem_image_of_mem h₁ hz
      exact ((mem_openRegion_sides.1 h').2 T hT).ne' (sideOf_eq_zero hz')

end FloerLinks.SameLink
