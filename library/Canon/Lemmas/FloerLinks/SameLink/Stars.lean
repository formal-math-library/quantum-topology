/-
Straightening the pieces that meet at one point of a region.
-/
import Canon.Lemmas.FloerLinks.SameLink.Sides

/-!
# Stars

Two pieces of a diagram from the boundary of a region to a point inside are straightened at once:
the broken arc goes onto the chord between its ends and the apex moves back to its place.  If a
chord that is kept separates the ends, this is done on the side of the apex, and the rest of the
piece that crosses the chord is a chord of the other side.  At a crossing the over branch becomes
a chord and each half of the under branch a chord of one side of it.

## Main results

* `FloerLinks.SameLink.exists_moves_bend`, `FloerLinks.SameLink.exists_moves_corner`.
* `FloerLinks.SameLink.exists_moves_crossing`.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {p q z : ℝ × ℝ}

/-- A set that is mapped onto itself and misses the region of a move stays so. -/
theorem MovesWithin.image_eq {O X : Set (ℝ × ℝ)} {h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hm : MovesWithin D O h h') (hX : h '' X = X) (hXO : Disjoint X O) : h' '' X = X :=
  (image_congr fun y hy => hm.2 y fun hyO =>
    hXO.notMem_of_mem_left (hX ▸ mem_image_of_mem h hy) hyO).trans hX

/-- A point sent to itself off the region of a move stays fixed. -/
theorem MovesWithin.apply_eq {O : Set (ℝ × ℝ)} {h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hm : MovesWithin D O h h') (hp : h p = p) (hpO : p ∉ O) : h' p = p := by
  rw [hm.2 p (by rwa [hp]), hp]

/-- A segment whose image lies in a line is mapped onto the segment between the images. -/
theorem image_segment_eq_of_acrossLine {a b : ℝ × ℝ} (hab : a ≠ b) (hpz : p ≠ z)
    (hline : ∀ y ∈ segment ℝ p z, acrossLine a b (h y) = 0) :
    h '' segment ℝ p z = segment ℝ (h p) (h z) := by
  rw [segment_eq_image_lineMap, image_image]
  refine (image_segment_eq (f := fun r => h (lineMap p z r))
    (h.continuous.comp lineMap_continuous).continuousOn
    (h.injective.comp (lineMap_injective ℝ hpz)).injOn hab fun r hr => hline _ ?_).trans ?_
  · rw [segment_eq_image_lineMap]
    exact ⟨r, hr, rfl⟩
  · simp

/-- The broken arc from `p` through `z` to `q`. -/
theorem exists_brokenArc (hpz : p ≠ z) (hqz : q ≠ z)
    (hmeet : segment ℝ p z ∩ segment ℝ q z = {z}) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      γ '' Icc 0 1 = segment ℝ p z ∪ segment ℝ q z ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, γ r ∈ openSegment ℝ p z ∪ openSegment ℝ q z ∪ {z} := by
  let γ : ℝ → ℝ × ℝ := fun r =>
    if r ≤ 1 / 2 then lineMap p z (2 * r) else lineMap q z (2 * (1 - r))
  have h1 : ∀ r ≤ (1 / 2 : ℝ), γ r = lineMap p z (2 * r) := fun r hr => if_pos hr
  have h2 : ∀ r, (1 / 2 : ℝ) ≤ r → γ r = lineMap q z (2 * (1 - r)) := fun r hr => by
    rcases hr.eq_or_lt with rfl | hr
    · rw [h1 _ le_rfl]; norm_num
    · exact if_neg hr.not_ge
  have hmem : ∀ (a : ℝ × ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → lineMap a z t ∈ segment ℝ a z :=
    fun a t ht => by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht
  refine ⟨γ, ?_, ?_, by rw [h1 0 (by norm_num)]; simp, by rw [h2 1 (by norm_num)]; simp, ?_, ?_⟩
  · refine (Continuous.if_le (lineMap_continuous.comp (continuous_const.mul continuous_id))
      (lineMap_continuous.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      continuous_id continuous_const fun r hr => ?_).continuousOn
    subst hr
    norm_num
  · have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, r ≤ 1 / 2 → 1 / 2 ≤ t → γ r = γ t →
        r = t := fun r hr t ht hr' ht' he => by
      have hz : γ r ∈ segment ℝ p z ∩ segment ℝ q z :=
        ⟨h1 r hr' ▸ hmem p _ ⟨by linarith [hr.1], by linarith⟩,
          he ▸ h2 t ht' ▸ hmem q _ ⟨by linarith [ht.2], by linarith⟩⟩
      rw [hmeet, mem_singleton_iff] at hz
      have hr2 : 2 * r = 1 := lineMap_injective ℝ hpz (by
        rw [← h1 r hr', hz, lineMap_apply_one])
      have ht2 : 2 * (1 - t) = 1 := lineMap_injective ℝ hqz (by
        rw [← h2 t ht', ← he, hz, lineMap_apply_one])
      linarith
    intro r hr t ht he
    rcases le_total r (1 / 2) with hr' | hr' <;> rcases le_total t (1 / 2) with ht' | ht'
    · rw [h1 r hr', h1 t ht'] at he
      linarith [lineMap_injective ℝ hpz he]
    · exact key r hr t ht hr' ht' he
    · exact (key t ht r hr ht' hr' he.symm).symm
    · rw [h2 r hr', h2 t ht'] at he
      linarith [lineMap_injective ℝ hqz he]
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨r, hr, rfl⟩
      rcases le_total r (1 / 2) with hr' | hr'
      · exact Or.inl (h1 r hr' ▸ hmem p _ ⟨by linarith [hr.1], by linarith⟩)
      · exact Or.inr (h2 r hr' ▸ hmem q _ ⟨by linarith [hr.2], by linarith⟩)
    · rw [segment_eq_image_lineMap]
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
        rw [h1 _ (by linarith [ht.2])]; ring_nf⟩
    · rw [segment_eq_image_lineMap]
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - t / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
        rw [h2 _ (by linarith [ht.2])]; ring_nf⟩
  · intro r hr
    simp only [openSegment_eq_image_lineMap]
    rcases lt_trichotomy r (1 / 2) with hr' | rfl | hr'
    · exact Or.inl (Or.inl ⟨2 * r, ⟨by linarith [hr.1], by linarith⟩, (h1 r hr'.le).symm⟩)
    · exact Or.inr (by rw [mem_singleton_iff, h1 _ le_rfl]; norm_num)
    · exact Or.inl (Or.inr ⟨2 * (1 - r), ⟨by linarith [hr.2], by linarith⟩, (h2 r hr'.le).symm⟩)

/-- Two pieces from the boundary that meet at a point inside a region are straightened, and the
point is put into its place. -/
theorem exists_moves_bend (hK : IsCompact (closedRegion P)) (had : IsAdapted D h)
    (hmaps : MapsTo h (openRegion P) (openRegion P)) (hp : p ∈ closedRegion P)
    (hpo : p ∉ openRegion P) (hq : q ∈ closedRegion P) (hqo : q ∉ openRegion P)
    (hz : z ∈ openRegion P) (hopen : openSegment ℝ p q ⊆ openRegion P)
    (hhp : h p = p) (hhq : h q = q)
    (hsub : segment ℝ p z ∪ segment ℝ q z ⊆ diagramSupport D)
    (hmeet : segment ℝ p z ∩ segment ℝ q z = {z})
    (hcr : ∀ c s s', CrossesAt D c s s' →
      ∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion P) :
    ∃ h', MovesWithin D (openRegion P) h h' ∧ h' z = z ∧
      h' '' segment ℝ p z = segment ℝ p z ∧ h' '' segment ℝ q z = segment ℝ q z := by
  have hpz : p ≠ z := fun e => hpo (e ▸ hz)
  have hqz : q ≠ z := fun e => hqo (e ▸ hz)
  have hpq : p ≠ q := fun e => hpo (hopen (by subst e; simp [openSegment_same]))
  obtain ⟨γ, hγ, hinj, hγ0, hγ1, himage, hinner⟩ := exists_brokenArc hpz hqz hmeet
  have hto : ∀ a ∈ closedRegion P, openSegment ℝ a z ⊆ openRegion P := fun a ha =>
    openSegment_subset_openRegion ha (openRegion_subset_closedRegion hz)
      fun ℓ hℓ => Or.inr (hz ℓ hℓ)
  have hin : ∀ r ∈ Ioo (0 : ℝ) 1, h (γ r) ∈ openRegion P := fun r hr => hmaps (by
    rcases hinner r hr with (h' | h') | h'
    · exact hto p hp h'
    · exact hto q hq h'
    · exact (mem_singleton_iff.1 h').symm ▸ hz)
  obtain ⟨h₁, hm₁, hS₁⟩ := exists_moves_chord (D := D) hK hγ hinj hp hpo hq hqo hopen
    (by rw [hγ0, hhp]) (by rw [hγ1, hhq]) hin had.1
    (fun r hr => mem_image_of_mem h (hsub (himage ▸ mem_image_of_mem γ hr))) had.2
    fun c s s' hx => Or.inl (hcr c s s' hx)
  rw [himage] at hS₁
  have hp₁ := hm₁.apply_eq hhp hpo
  have hq₁ := hm₁.apply_eq hhq hqo
  have hline : ∀ y ∈ segment ℝ p z ∪ segment ℝ q z, acrossLine p q (h₁ y) = 0 := fun y hy => by
    have hy' : h₁ y ∈ segment ℝ p q := hS₁ ▸ mem_image_of_mem h₁ hy
    rw [segment_eq_image_lineMap] at hy'
    obtain ⟨r, -, hr⟩ := hy'
    rw [← hr, acrossLine_lineMap]
  have hz₁ : h₁ z ∈ openRegion P := hopen (mem_openSegment_of_ne_left_right
    (fun e => hpz (h₁.injective (hp₁.trans e)))
    (fun e => hqz (h₁.injective (hq₁.trans e)))
    (hS₁ ▸ mem_image_of_mem h₁ (Or.inl (right_mem_segment ℝ p z))))
  obtain ⟨h₂, hm₂, hz₂, hp₂, hq₂⟩ := exists_moves_apex (D := D) hp hpo hq hqo hz hz₁
    ((image_segment_eq_of_acrossLine hpq hpz fun y hy => hline y (Or.inl hy)).trans (by rw [hp₁]))
    ((image_segment_eq_of_acrossLine hpq hqz fun y hy => hline y (Or.inr hy)).trans (by rw [hq₁]))
    fun c s s' hx => (hcr c s s' hx).mono fun r hr => by rwa [hm₁.2 _ hr]
  exact ⟨h₂, hm₁.trans hm₂, hz₂, hp₂, hq₂⟩

/-- The open side of a point does not contain the points on the other closed side. -/
theorem notMem_openRegion_sides {S : (ℝ × ℝ) × (ℝ × ℝ)} {y : ℝ × ℝ} (hy : sideOf S q y ≤ 0) :
    y ∉ openRegion (sidesRegion P {S} q) := fun h' =>
  ((mem_openRegion_sides.1 h').2 S (Finset.mem_singleton_self S)).not_ge hy

/-- The open side is a part of the region. -/
theorem openRegion_sides_subset (S : (ℝ × ℝ) × (ℝ × ℝ)) :
    openRegion (sidesRegion P {S} q) ⊆ openRegion P := fun _ h' => (mem_openRegion_sides.1 h').1

/-- The closed side is a part of the region. -/
theorem isCompact_closedRegion_sides (hK : IsCompact (closedRegion P))
    (S : (ℝ × ℝ) × (ℝ × ℝ)) : IsCompact (closedRegion (sidesRegion P {S} q)) :=
  hK.of_isClosed_subset (isClosed_closedRegion _) fun _ h' => (mem_closedRegion_sides.1 h').1

/-- A point off the line of a kept chord, on the boundary, bounds a side that is kept; the open
segment to an inner point of the chord lies in it. -/
theorem sides_of_chord {a b x : ℝ × ℝ} (hchord : IsChord P (a, b))
    (hx : x ∈ openSegment ℝ a b) (hq : q ∈ closedRegion P) (hqo : q ∉ openRegion P)
    (hside : acrossLine a b q ≠ 0) :
    x ∈ closedRegion (sidesRegion P {(a, b)} q) ∧ x ∉ openRegion (sidesRegion P {(a, b)} q) ∧
      q ∈ closedRegion (sidesRegion P {(a, b)} q) ∧ q ∉ openRegion (sidesRegion P {(a, b)} q) ∧
      openSegment ℝ x q ⊆ openRegion (sidesRegion P {(a, b)} q) := by
  obtain ⟨-, -, -, -, -, hopen⟩ := id hchord
  have hx0 : sideOf (a, b) q x = 0 := sideOf_eq_zero (openSegment_subset_segment ℝ a b hx)
  have hxc : x ∈ closedRegion (sidesRegion P {(a, b)} q) := mem_closedRegion_sides.2
    ⟨openRegion_subset_closedRegion (hopen hx), by simpa using hx0.ge⟩
  have hqs : 0 < sideOf (a, b) q q := by rw [sideOf_apply]; exact mul_self_pos.2 hside
  have hqc : q ∈ closedRegion (sidesRegion P {(a, b)} q) :=
    mem_closedRegion_sides.2 ⟨hq, by simpa using hqs.le⟩
  refine ⟨hxc, notMem_openRegion_sides hx0.le, hqc, fun h' => hqo (openRegion_sides_subset _ h'),
    openSegment_subset_openRegion hxc hqc fun ℓ hℓ => ?_⟩
  simp only [sidesRegion, Finset.toList_singleton, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons] at hℓ
  rcases hℓ with rfl | hℓ
  · exact Or.inr hqs
  · exact Or.inl (hopen hx ℓ hℓ)

/-- A side of a kept chord is kept. -/
theorem mapsTo_side_of_chord {a b : ℝ × ℝ} (hmaps : MapsTo h (openRegion P) (openRegion P))
    (hchord : IsChord P (a, b)) (hS : h '' segment ℝ a b = segment ℝ a b)
    (hq : q ∈ closedRegion P) (hhq : h q = q) (hside : acrossLine a b q ≠ 0) :
    MapsTo h (openRegion (sidesRegion P {(a, b)} q)) (openRegion (sidesRegion P {(a, b)} q)) := by
  refine mapsTo_sidesRegion hmaps (fun S hS' => ?_) hq hhq fun S hS' hqS => ?_
  · rw [Finset.mem_singleton.1 hS']
    exact ⟨hchord, hS⟩
  · rw [Finset.mem_singleton.1 hS', segment_eq_image_lineMap] at hqS
    obtain ⟨r, -, hr⟩ := hqS
    exact hside (hr ▸ acrossLine_lineMap a b r)

/-- A piece from the boundary to a fixed point of a kept chord is straightened on its side of the
chord. -/
theorem exists_moves_half (hK : IsCompact (closedRegion P)) (had : IsAdapted D h)
    (hmaps : MapsTo h (openRegion P) (openRegion P)) {a b x : ℝ × ℝ}
    (hchord : IsChord P (a, b)) (hS : h '' segment ℝ a b = segment ℝ a b)
    (hx : x ∈ openSegment ℝ a b) (hq : q ∈ closedRegion P) (hqo : q ∉ openRegion P)
    (hside : acrossLine a b q ≠ 0) (hhq : h q = q) (hhx : h x = x)
    (hsub : segment ℝ q x ⊆ diagramSupport D)
    (hcr : ∀ c s s', CrossesAt D c s s' →
      ∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion (sidesRegion P {(a, b)} q)) :
    ∃ h', MovesWithin D (openRegion (sidesRegion P {(a, b)} q)) h h' ∧
      h' '' segment ℝ q x = segment ℝ q x := by
  obtain ⟨hxc, hxo, hqc, hqo', hopen⟩ := sides_of_chord hchord hx hq hqo hside
  rw [openSegment_symm] at hopen
  have hqx : q ≠ x := by
    rintro rfl
    exact hxo (hopen (by simp [openSegment_same]))
  obtain ⟨h', hm, hS'⟩ := exists_moves_chord (D := D) (isCompact_closedRegion_sides hK _) (h := h)
    lineMap_continuous.continuousOn (lineMap_injective ℝ hqx).injOn hqc hqo' hxc hxo hopen
    (by rw [lineMap_apply_zero, hhq]) (by rw [lineMap_apply_one, hhx])
    (fun r hr => mapsTo_side_of_chord hmaps hchord hS hq hhq hside (hopen (by
      rw [openSegment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩)))
    had.1
    (fun r hr => mem_image_of_mem h (hsub (by
      rw [segment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩)))
    had.2 fun c s s' hc => Or.inl (hcr c s s' hc)
  rw [← segment_eq_image_lineMap] at hS'
  exact ⟨h', hm, hS'⟩

/-- A half that lies on the closed side of one point misses the open side of a point opposite. -/
theorem disjoint_openRegion_sides {S : (ℝ × ℝ) × (ℝ × ℝ)} {u v w : ℝ × ℝ}
    (hopp : acrossLine S.1 S.2 u * acrossLine S.1 S.2 w < 0) (hv : 0 ≤ sideOf S u v)
    (hu : 0 ≤ sideOf S u q) :
    Disjoint (segment ℝ q v) (openRegion (sidesRegion P {S} w)) := by
  refine disjoint_left.2 fun y hy => notMem_openRegion_sides ?_
  have hy' : 0 ≤ sideOf S u y :=
    ((convex_Ici (0 : ℝ)).affine_preimage (sideOf S u)).segment_subset hu hv hy
  simp only [sideOf_apply] at hy' ⊢
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hopp.ne) with hu0 | hu0
  · nlinarith [nonpos_of_mul_nonneg_right hy' hu0, pos_of_mul_neg_right hopp hu0.le]
  · nlinarith [nonneg_of_mul_nonneg_right hy' hu0, neg_of_mul_neg_right hopp hu0.le]

/-- A kept chord misses both open sides. -/
theorem disjoint_chord_sides {a b : ℝ × ℝ} :
    Disjoint (segment ℝ a b) (openRegion (sidesRegion P {(a, b)} q)) :=
  disjoint_left.2 fun _ hy => notMem_openRegion_sides (sideOf_eq_zero (S := (a, b)) hy).le

/-- A bend at which a kept chord separates the first end from the apex and the second end is
straightened. -/
theorem exists_moves_corner (hK : IsCompact (closedRegion P)) (had : IsAdapted D h)
    (hmaps : MapsTo h (openRegion P) (openRegion P)) (hp : p ∈ closedRegion P)
    (hpo : p ∉ openRegion P) (hq : q ∈ closedRegion P) (hqo : q ∉ openRegion P)
    (hz : z ∈ openRegion P) {m r x₀ : ℝ × ℝ} (hchord : IsChord P (m, r))
    (hS : h '' segment ℝ m r = segment ℝ m r) (hx₀ : x₀ ∈ openSegment ℝ m r)
    (hx₀' : x₀ ∈ openSegment ℝ p z) (hhx₀ : h x₀ = x₀)
    (hside : 0 < acrossLine m r q * acrossLine m r z)
    (hside' : acrossLine m r p * acrossLine m r z < 0) (hhp : h p = p) (hhq : h q = q)
    (hsub : segment ℝ p z ∪ segment ℝ q z ⊆ diagramSupport D)
    (hmeet : segment ℝ p z ∩ segment ℝ q z = {z})
    (hcr : ∀ c s s', CrossesAt D c s s' →
      ∀ᶠ t in 𝓝 s, h (point D (D.overEdge c) t) ∉ openRegion P) :
    ∃ h', MovesWithin D (openRegion P) h h' ∧ h' z = z ∧
      h' '' segment ℝ p z = segment ℝ p z ∧ h' '' segment ℝ q z = segment ℝ q z := by
  have hq0 : acrossLine m r q ≠ 0 := left_ne_zero_of_mul hside.ne'
  have hp0 : acrossLine m r p ≠ 0 := left_ne_zero_of_mul hside'.ne
  have hopp : acrossLine m r q * acrossLine m r p < 0 := by
    rcases lt_or_gt_of_ne hq0 with hq1 | hq1
    · nlinarith [neg_of_mul_pos_right hside hq1.le]
    · nlinarith [pos_of_mul_pos_right hside hq1.le]
  obtain ⟨hxc, hxo, hqc, hqo', hxq⟩ := sides_of_chord hchord hx₀ hq hqo hq0
  have hzq : z ∈ openRegion (sidesRegion P {(m, r)} q) := mem_openRegion_sides.2
    ⟨hz, fun S hS' => by rw [Finset.mem_singleton.1 hS', sideOf_apply]; exact hside⟩
  have hx₀s := openSegment_subset_segment ℝ p z hx₀'
  have hsub₀ : segment ℝ x₀ z ⊆ segment ℝ p z :=
    (convex_segment p z).segment_subset hx₀s (right_mem_segment ℝ p z)
  obtain ⟨h₁, hm₁, hz₁, hx₁, hq₁⟩ := exists_moves_bend (D := D) (z := z)
    (isCompact_closedRegion_sides hK _) had
    (mapsTo_side_of_chord hmaps hchord hS hq hhq hq0) hxc hxo hqc hqo' hzq hxq hhx₀ hhq
    ((union_subset_union_left _ hsub₀).trans hsub)
    (Subset.antisymm ((inter_subset_inter_left _ hsub₀).trans hmeet.subset)
      (singleton_subset_iff.2 ⟨right_mem_segment ℝ x₀ z, right_mem_segment ℝ q z⟩))
    fun c s s' hc => (hcr c s s' hc).mono fun t ht h' => ht (openRegion_sides_subset _ h')
  have hm₁' := hm₁.mono (openRegion_sides_subset (P := P) (q := q) (m, r))
  obtain ⟨h₂, hm₂, hp₂⟩ := exists_moves_half hK (hm₁.1.isAdapted had) (hm₁'.mapsTo hmaps) hchord
    (hm₁.image_eq hS disjoint_chord_sides) hx₀ hp hpo hp0 (hm₁'.apply_eq hhp hpo)
    (hm₁.apply_eq hhx₀ hxo)
    (((convex_segment p z).segment_subset (left_mem_segment ℝ p z) hx₀s).trans
      (subset_union_left.trans hsub))
    fun c s s' hc => (hcr c s s' hc).mono fun t ht => by
      rw [hm₁'.2 _ ht]
      exact fun h' => ht (openRegion_sides_subset _ h')
  have hsz : 0 ≤ sideOf (m, r) q z := by rw [sideOf_apply]; exact hside.le
  have hx₂ := hm₂.image_eq hx₁ (disjoint_openRegion_sides (S := (m, r)) hopp hsz
    (sideOf_eq_zero (openSegment_subset_segment ℝ m r hx₀)).ge)
  have hq₂ := hm₂.image_eq hq₁ (disjoint_openRegion_sides (S := (m, r)) hopp hsz
    (by rw [sideOf_apply]; exact mul_self_nonneg _))
  refine ⟨h₂, hm₁'.trans (hm₂.mono (openRegion_sides_subset _)), ?_, ?_, hq₂⟩
  · refine hm₂.apply_eq hz₁ (notMem_openRegion_sides ?_)
    rw [sideOf_apply]
    exact hside'.le
  · rw [openSegment_eq_image_lineMap] at hx₀'
    obtain ⟨θ, hθ, hθx⟩ := hx₀'
    rw [← segment_union_lineMap p z (Ioo_subset_Icc_self hθ), hθx, image_union, hp₂, hx₂]

/-- A crossing inside a region is straightened: the over branch becomes a chord with the crossing
in its place, and each half of the under branch a chord of one side. -/
theorem exists_moves_crossing (hK : IsCompact (closedRegion P)) (had : IsAdapted D h)
    (hmaps : MapsTo h (openRegion P) (openRegion P)) {p₁ p₂ q₁ q₂ : ℝ × ℝ}
    (hchord : IsChord P (p₁, p₂)) (hz : z ∈ openSegment ℝ p₁ p₂)
    (hq₁ : q₁ ∈ closedRegion P) (hq₁o : q₁ ∉ openRegion P)
    (hq₂ : q₂ ∈ closedRegion P) (hq₂o : q₂ ∉ openRegion P)
    (hside : acrossLine p₁ p₂ q₁ * acrossLine p₁ p₂ q₂ < 0)
    (hhp₁ : h p₁ = p₁) (hhp₂ : h p₂ = p₂) (hhq₁ : h q₁ = q₁) (hhq₂ : h q₂ = q₂)
    (hsub : segment ℝ p₁ p₂ ∪ segment ℝ q₁ z ∪ segment ℝ q₂ z ⊆ diagramSupport D)
    (hcr : ∀ c s s', CrossesAt D c s s' →
      (∀ᶠ t in 𝓝 s, h (point D (D.overEdge c) t) ∉ openRegion P) ∨
        point D (D.overEdge c) s = z ∧
          ∀ᶠ t in 𝓝 s, point D (D.overEdge c) t ∈ segment ℝ p₁ p₂) :
    ∃ h', MovesWithin D (openRegion P) h h' ∧ h' z = z ∧
      h' '' segment ℝ p₁ p₂ = segment ℝ p₁ p₂ ∧
      h' '' segment ℝ q₁ z = segment ℝ q₁ z ∧ h' '' segment ℝ q₂ z = segment ℝ q₂ z := by
  obtain ⟨hne, hp, hpo, hq, hqo, hopen⟩ := id hchord
  obtain ⟨h₁, hm₁, hS₁⟩ := exists_moves_chord (D := D) hK (h := h)
    lineMap_continuous.continuousOn (lineMap_injective ℝ hne).injOn hp hpo hq hqo hopen
    (by rw [lineMap_apply_zero, hhp₁]) (by rw [lineMap_apply_one, hhp₂])
    (fun r hr => hmaps (hopen (by
      rw [openSegment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩)))
    had.1
    (fun r hr => mem_image_of_mem h (hsub (Or.inl (Or.inl (by
      rw [segment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩)))))
    had.2 fun c s s' hc => by
      rcases hcr c s s' hc with hoff | ⟨he, hon⟩
      · exact Or.inl hoff
      · exact Or.inr ⟨by rw [he]; exact hmaps (hopen hz),
          fun _ => hon.mono fun r hr => by rwa [← segment_eq_image_lineMap]⟩
  rw [← segment_eq_image_lineMap] at hS₁
  obtain ⟨h₂, hm₂, hS₂, hz₂⟩ := exists_moves_mark (D := D) hne hpo hqo hopen
    (hm₁.apply_eq hhp₁ hpo) (hm₁.apply_eq hhp₂ hqo) hS₁ hz fun c s s' hc =>
      (hcr c s s' hc).elim (fun h' => Or.inl (h'.mono fun r hr => by rwa [hm₁.2 _ hr]))
        fun h' => Or.inr (Or.inr h'.1)
  have hm := hm₁.trans hm₂
  -- near every crossing the over branch misses both open sides
  have hgerm : ∀ w : ℝ × ℝ, ∀ c s s', CrossesAt D c s s' → ∀ᶠ t in 𝓝 s,
      h₂ (point D (D.overEdge c) t) ∉ openRegion (sidesRegion P {(p₁, p₂)} w) := by
    intro w c s s' hc
    rcases hcr c s s' hc with hoff | ⟨-, hon⟩
    · filter_upwards [hoff] with t ht
      rw [hm.2 _ ht]
      exact fun h' => ht (openRegion_sides_subset _ h')
    · filter_upwards [hon] with t ht
      exact disjoint_left.1 disjoint_chord_sides (hS₂ ▸ mem_image_of_mem h₂ ht)
  obtain ⟨h₃, hm₃, hh₁⟩ := exists_moves_half hK (hm.1.isAdapted had) (hm.mapsTo hmaps) hchord hS₂
    hz hq₁ hq₁o (left_ne_zero_of_mul hside.ne) (hm.apply_eq hhq₁ hq₁o) hz₂
    (subset_union_right.trans (subset_union_left.trans hsub)) (hgerm q₁)
  have hm₃' := hm.trans (hm₃.mono (openRegion_sides_subset _))
  have hS₃ := hm₃.image_eq hS₂ disjoint_chord_sides
  have hz₃ : h₃ z = z := hm₃.apply_eq hz₂
    (disjoint_left.1 disjoint_chord_sides (openSegment_subset_segment ℝ p₁ p₂ hz))
  obtain ⟨h₄, hm₄, hh₂⟩ := exists_moves_half hK (hm₃'.1.isAdapted had) (hm₃'.mapsTo hmaps) hchord
    hS₃ hz hq₂ hq₂o (right_ne_zero_of_mul hside.ne) (hm₃'.apply_eq hhq₂ hq₂o) hz₃
    (subset_union_right.trans hsub) fun c s s' hc => by
      filter_upwards [hgerm q₁ c s s' hc, hgerm q₂ c s s' hc] with t ht₁ ht₂
      rwa [hm₃.2 _ ht₁]
  refine ⟨h₄, hm₃'.trans (hm₄.mono (openRegion_sides_subset _)), hm₄.apply_eq hz₃
    (disjoint_left.1 disjoint_chord_sides (openSegment_subset_segment ℝ p₁ p₂ hz)),
    hm₄.image_eq hS₃ disjoint_chord_sides, hm₄.image_eq hh₁ ?_, hh₂⟩
  exact disjoint_openRegion_sides (S := (p₁, p₂)) hside
    (sideOf_eq_zero (openSegment_subset_segment ℝ p₁ p₂ hz)).ge
    (by rw [sideOf_apply]; exact mul_self_nonneg _)

end FloerLinks.SameLink
