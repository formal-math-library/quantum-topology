/-
Cutting a region along a segment.
-/
import Canon.Lemmas.FloerLinks.SameLink.Chord
import Canon.Lemmas.FloerLinks.SameLink.Points

/-!
# Cutting a region along a segment

A segment across a region that meets the diagram only transversally, in plain points, is made
polygonal piece by piece, straightened, and has its meetings with the diagram put into place.
This is how the vertical lines and the auxiliary cuts are fixed.

## Main results

* `FloerLinks.SameLink.exists_cut`.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

/-- A segment is a polygonal graph. -/
theorem isSegmentUnion_segment (a b : ℝ × ℝ) : IsSegmentUnion (segment ℝ a b) :=
  ⟨{(a, b)}, by simp⟩

/-- The points of a diagram form a polygonal graph. -/
theorem isSegmentUnion_diagramSupport (D : DrawnDiagram) :
    IsSegmentUnion (diagramSupport D) := by
  classical
  exact ⟨Finset.univ.image fun e => (D.tail e, D.head e), by simp [diagramSupport]⟩

variable {D : DrawnDiagram}

/-- The pieces of a segment between its transversal meetings with the diagram are made polygonal,
one after the other. -/
theorem exists_polygonal_segment (M : Finset (ℝ × ℝ)) :
    ∀ (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (W : Set (ℝ × ℝ)) (a b u u' : ℝ × ℝ), a ≠ b →
      (∀ᶠ x in cocompact (ℝ × ℝ), h x = x) → IsSegmentUnion W → IsSegmentUnion (h '' W) →
      IsSegmentUnion (h '' diagramSupport D) → Disjoint (openSegment ℝ a b) W →
      a ∈ W ∪ diagramSupport D → b ∈ W ∪ diagramSupport D →
      Docks (W ∪ diagramSupport D) a b u → Docks (W ∪ diagramSupport D) b a u' →
      openSegment ℝ a b ∩ diagramSupport D = ↑M →
      (∀ m ∈ M, ∃ w, det2 w (b - a) ≠ 0 ∧
        ∀ᶠ x in 𝓝 m, x ∈ diagramSupport D ↔ det2 w (x - m) = 0) →
      ∃ h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn h' h (W ∪ diagramSupport D) ∧
        (∀ᶠ x in cocompact (ℝ × ℝ), h' x = x) ∧ IsSegmentUnion (h' '' segment ℝ a b) := by
  classical
  induction M using Finset.strongInduction with
  | H M ih =>
    intro h W a b u u' hab hfar hW hhW hhD hWoff haY hbY hau hbu hM hlocal
    have hY := hW.union (isSegmentUnion_diagramSupport D)
    have hhY : IsSegmentUnion (h '' (W ∪ diagramSupport D)) := by
      rw [image_union]; exact hhW.union hhD
    have hstep : ∀ p q w w' : ℝ × ℝ, p ≠ q → p ∈ W ∪ diagramSupport D →
        q ∈ W ∪ diagramSupport D → Disjoint (openSegment ℝ p q) (W ∪ diagramSupport D) →
        Docks (W ∪ diagramSupport D) p q w → Docks (W ∪ diagramSupport D) q p w' →
        ∃ h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn h' h (W ∪ diagramSupport D) ∧
          (∀ᶠ x in cocompact (ℝ × ℝ), h' x = x) ∧ IsSegmentUnion (h' '' segment ℝ p q) := by
      intro p q w w' hpq hp hq hoff hw hw'
      let U := Metric.ball p (dist q p + 1)
      have hU : segment ℝ p q ⊆ U := (convex_ball _ _).segment_subset
        (Metric.mem_ball_self (by linarith [dist_nonneg (x := q) (y := p)]))
        (Metric.mem_ball.2 (by linarith))
      obtain ⟨g, v, n, hgY, hgU, -, -, -, himage, -⟩ :=
        exists_polygonal_image h hY hhY hpq hp hq hoff hw hw' Metric.isOpen_ball hU
      refine ⟨g, hgY, ?_, himage ▸ isSegmentUnion_polyline v n⟩
      filter_upwards [hfar, (isCompact_closedBall p (dist q p + 1)).compl_mem_cocompact]
        with x hx hxU
      rw [hgU fun h' => hxU (Metric.ball_subset_closedBall h'), hx]
    rcases M.eq_empty_or_nonempty with rfl | hne
    · refine hstep a b u u' hab haY hbY (disjoint_union_right.2 ⟨hWoff, ?_⟩) hau hbu
      rw [disjoint_iff_inter_eq_empty, hM, Finset.coe_empty]
    obtain ⟨m, hm, hmin⟩ := M.exists_min_image (alongLine a b) hne
    have hmM : m ∈ openSegment ℝ a b ∧ m ∈ diagramSupport D := by
      rw [← Finset.mem_coe, ← hM] at hm; exact hm
    obtain ⟨hmo, hmD⟩ := hmM
    rw [openSegment_eq_image_lineMap] at hmo
    obtain ⟨rm, hrm, hrm'⟩ := hmo
    subst hrm'
    set m := lineMap a b rm with hmdef
    obtain ⟨w, hw, hwloc⟩ := hlocal _ hm
    have hd := sq_add_sq_pos hab
    have hleft : openSegment ℝ a m = lineMap a b '' Ioo 0 rm := by
      have h' := (image_openSegment ℝ (lineMap a b : ℝ →ᵃ[ℝ] ℝ × ℝ) 0 rm).symm
      rwa [lineMap_apply_zero, openSegment_eq_Ioo hrm.1] at h'
    have hright : openSegment ℝ m b = lineMap a b '' Ioo rm 1 := by
      have h' := (image_openSegment ℝ (lineMap a b : ℝ →ᵃ[ℝ] ℝ × ℝ) rm 1).symm
      rwa [lineMap_apply_one, openSegment_eq_Ioo hrm.2] at h'
    have hinj := lineMap_injective ℝ hab
    have hmb : m ≠ b := fun h' => hrm.2.ne (hinj (by rw [lineMap_apply_one]; exact h'))
    have hma : a ≠ m := fun h' => hrm.1.ne (hinj (by rw [lineMap_apply_zero]; exact h'))
    have hma' : det2 w (a - m) = -rm * det2 w (b - a) := by
      rw [hmdef, lineMap_apply_module']; simp [det2]; ring
    have hmb' : det2 w (b - m) = (1 - rm) * det2 w (b - a) := by
      rw [hmdef, lineMap_apply_module']; simp [det2]; ring
    have hsub : openSegment ℝ a m ⊆ openSegment ℝ a b := by
      rw [hleft, openSegment_eq_image_lineMap]
      exact image_mono fun r hr => ⟨hr.1, hr.2.trans hrm.2⟩
    have hmW : m ∉ W := hWoff.notMem_of_mem_left (by
      rw [openSegment_eq_image_lineMap]; exact ⟨rm, hrm, rfl⟩)
    have hnearW : ∀ᶠ x in 𝓝 m, x ∉ W := hW.isCompact.isClosed.isOpen_compl.mem_nhds hmW
    have hseg : ∀ r, lineMap a b r ∈ openSegment ℝ a m → r < rm := fun r hr => by
      rw [hleft] at hr
      obtain ⟨r', hr', he⟩ := hr
      exact hinj he ▸ hr'.2
    have hoff : Disjoint (openSegment ℝ a m) (W ∪ diagramSupport D) := by
      refine disjoint_union_right.2 ⟨hWoff.mono_left hsub, disjoint_left.2 fun x hx hxD => ?_⟩
      have hxM : x ∈ M := by rw [← Finset.mem_coe, ← hM]; exact ⟨hsub hx, hxD⟩
      have hle := hmin x hxM
      rw [hleft] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      rw [hmdef, alongLine_lineMap, alongLine_lineMap] at hle
      exact hr.2.not_ge (le_of_mul_le_mul_right hle hd)
    have hdock : Docks (W ∪ diagramSupport D) m a w := by
      refine ⟨by rw [hma']; exact mul_ne_zero (neg_ne_zero.2 hrm.1.ne') hw, ?_⟩
      filter_upwards [hnearW, hwloc] with x hxW hx
      exact ⟨fun h' => by simp [hx.1 (h'.resolve_left hxW)], fun h0 => Or.inr (hx.2 h0)⟩
    have hdocka : Docks (W ∪ diagramSupport D) a m u := by
      have hscale : det2 u (m - a) = rm * det2 u (b - a) := by
        rw [hmdef, lineMap_apply_module']; simp [det2]; ring
      refine ⟨by rw [hscale]; exact mul_ne_zero hrm.1.ne' hau.1, hau.2.mono fun x hx => ?_⟩
      refine ⟨fun h' => ?_, hx.2⟩
      rw [hscale]
      nlinarith [mul_nonneg hrm.1.le (neg_nonneg.2 (hx.1 h'))]
    obtain ⟨h₁, hh₁, hfar₁, hseg₁⟩ :=
      hstep a m u w hma haY (Or.inr hmD) hoff hdocka hdock
    let W' := W ∪ segment ℝ a m
    have hclosed : IsClosed (segment ℝ a m) := (isSegmentUnion_segment a m).isCompact.isClosed
    have hY' : W' ∪ diagramSupport D = W ∪ diagramSupport D ∪ segment ℝ a m :=
      union_right_comm _ _ _
    have hdockm : Docks (W' ∪ diagramSupport D) m b w := by
      refine ⟨by rw [hmb']; exact mul_ne_zero (sub_pos.2 hrm.2).ne' hw, ?_⟩
      filter_upwards [hnearW, hwloc] with x hxW hx
      refine ⟨fun h' => ?_, fun h0 => Or.inr (hx.2 h0)⟩
      rcases h' with (h' | h') | h'
      · exact absurd h' hxW
      · rw [segment_eq_image_lineMap] at h'
        obtain ⟨t, ht, rfl⟩ := h'
        rw [show det2 w (lineMap a m t - m) = (1 - t) * det2 w (a - m) by
          rw [lineMap_apply_module']; simp [det2]; ring, hma', hmb']
        nlinarith [mul_self_nonneg (det2 w (b - a)),
          mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hrm.1.le) (sub_pos.2 hrm.2).le]
      · simp [hx.1 h']
    have hb' : b ∉ segment ℝ a m := by
      nth_rewrite 1 [← lineMap_apply_zero (k := ℝ) a b]
      rw [hmdef, ← image_segment, segment_eq_Icc hrm.1.le]
      rintro ⟨r, hr, he⟩
      linarith [hr.2, hrm.2, hinj (he.trans (lineMap_apply_one a b).symm)]
    have hdockb : Docks (W' ∪ diagramSupport D) b m u' := by
      have hba : a - b = (1 - rm)⁻¹ • (m - b) := by
        rw [eq_inv_smul_iff₀ (sub_pos.2 hrm.2).ne', hmdef, lineMap_apply_module']
        module
      have hscale : det2 u' (a - b) = (1 - rm)⁻¹ * det2 u' (m - b) := by
        rw [hba]; simp [det2]; ring
      have hpos : 0 < (1 - rm)⁻¹ := inv_pos.2 (sub_pos.2 hrm.2)
      refine ⟨fun h0 => hbu.1 (by rw [hscale, h0, mul_zero]), ?_⟩
      filter_upwards [hbu.2, hclosed.isOpen_compl.mem_nhds hb'] with x hx hxs
      refine ⟨fun h' => ?_, fun h0 => by rw [hY']; exact Or.inl (hx.2 h0)⟩
      rw [hY'] at h'
      have := hx.1 (h'.resolve_right hxs)
      rw [hscale] at this
      nlinarith
    have hM' : openSegment ℝ m b ∩ diagramSupport D = ↑(M.erase m) := by
      rw [Finset.coe_erase, ← hM]
      ext x
      constructor
      · rintro ⟨hx, hxD⟩
        rw [hright] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        refine ⟨⟨?_, hxD⟩, fun h' => hr.1.ne' (hinj h')⟩
        rw [openSegment_eq_image_lineMap]
        exact ⟨r, ⟨hrm.1.trans hr.1, hr.2⟩, rfl⟩
      · rintro ⟨⟨hx, hxD⟩, hxm⟩
        refine ⟨?_, hxD⟩
        have hle := hmin x (by rw [← Finset.mem_coe, ← hM]; exact ⟨hx, hxD⟩)
        rw [openSegment_eq_image_lineMap] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        rw [hmdef, alongLine_lineMap, alongLine_lineMap] at hle
        rw [hright]
        refine ⟨r, ⟨(le_of_mul_le_mul_right hle hd).lt_of_ne fun h' => hxm ?_, hr.2⟩, rfl⟩
        rw [mem_singleton_iff, hmdef, h']
    have hoff' : Disjoint (openSegment ℝ m b) W' := by
      rw [hright]
      refine disjoint_union_right.2 ⟨hWoff.mono_left ?_, disjoint_left.2 ?_⟩
      · rw [openSegment_eq_image_lineMap]
        exact image_mono fun r hr => ⟨hrm.1.trans hr.1, hr.2⟩
      · rintro x ⟨r, hr, rfl⟩ hx
        nth_rewrite 1 [← lineMap_apply_zero (k := ℝ) a b] at hx
        rw [hmdef, ← image_segment, segment_eq_Icc hrm.1.le] at hx
        obtain ⟨r', hr', he⟩ := hx
        linarith [hr.1, hr'.2, hinj he]
    obtain ⟨h₂, hh₂, hfar₂, hseg₂⟩ := ih (M.erase m) (Finset.erase_ssubset hm) h₁ W' m b w u' hmb
      hfar₁ (hW.union (isSegmentUnion_segment a m))
      (by rw [image_union, image_congr fun x hx => hh₁ (Or.inl hx)]; exact hhW.union hseg₁)
      (by rw [image_congr fun x hx => hh₁ (Or.inr hx)]; exact hhD) hoff' (Or.inr hmD)
      (by rw [hY']; exact Or.inl hbY) hdockm hdockb hM' fun x hx => by
        obtain ⟨w', hw', hloc'⟩ := hlocal x (Finset.mem_of_mem_erase hx)
        refine ⟨w', ?_, hloc'⟩
        rw [show det2 w' (b - m) = (1 - rm) * det2 w' (b - a) by
          rw [hmdef, lineMap_apply_module']; simp [det2]; ring]
        exact mul_ne_zero (sub_pos.2 hrm.2).ne' hw'
    have heq : EqOn h₂ h₁ (W ∪ diagramSupport D ∪ segment ℝ a m) := hY' ▸ hh₂
    refine ⟨h₂, fun x hx => (heq (Or.inl hx)).trans (hh₁ hx), hfar₂, ?_⟩
    rw [← segment_union_lineMap a b (Ioo_subset_Icc_self hrm), image_union,
      image_congr fun x hx => heq (Or.inr hx)]
    exact hseg₁.union hseg₂

/-- A segment across a region that meets the diagram transversally in plain points is moved onto
itself, with these meetings kept in their places. -/
theorem exists_cut {P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)} (hK : IsCompact (closedRegion P))
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {W : Set (ℝ × ℝ)} {a b u u' : ℝ × ℝ} (hab : a ≠ b)
    (ha : a ∈ closedRegion P) (hao : a ∉ openRegion P) (hb : b ∈ closedRegion P)
    (hbo : b ∉ openRegion P) (hopen : openSegment ℝ a b ⊆ openRegion P) (hha : h a = a)
    (hhb : h b = b) (hfar : ∀ᶠ x in cocompact (ℝ × ℝ), h x = x) (hW : IsSegmentUnion W)
    (hhW : IsSegmentUnion (h '' W)) (hhD : IsSegmentUnion (h '' diagramSupport D))
    (hWoff : Disjoint (openSegment ℝ a b) W) (haY : a ∈ W ∪ diagramSupport D)
    (hbY : b ∈ W ∪ diagramSupport D) (hau : Docks (W ∪ diagramSupport D) a b u)
    (hbu : Docks (W ∪ diagramSupport D) b a u') (M : Finset (ℝ × ℝ))
    (hM : openSegment ℝ a b ∩ diagramSupport D = ↑M)
    (hlocal : ∀ m ∈ M, ∃ w, det2 w (b - a) ≠ 0 ∧
      ∀ᶠ x in 𝓝 m, x ∈ diagramSupport D ↔ det2 w (x - m) = 0)
    (hO : ∀ h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn h' h (W ∪ diagramSupport D) →
      (∀ᶠ x in cocompact (ℝ × ℝ), h' x = x) → MapsTo h' (openRegion P) (openRegion P))
    (hdir : ∀ c s s', CrossesAt D c s s' → ∃ u, IsOverDirection D h c s u)
    (hoffcut : ∀ c s s', CrossesAt D c s s' → point D (D.overEdge c) s ∉ segment ℝ a b)
    (hcr : ∀ c s s', CrossesAt D c s s' →
      (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion P) ∨
      h (point D (D.overEdge c) s) ∈ openRegion P) :
    ∃ h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), Moves D (openRegion P) h h' ∧
      (∀ x ∈ W ∪ diagramSupport D, h x ∉ openRegion P → h' x = h x) ∧
      (∀ᶠ x in cocompact (ℝ × ℝ), h' x = x) ∧ h' '' segment ℝ a b = segment ℝ a b ∧
      ∀ m ∈ M, h' m = m := by
  obtain ⟨h₁, hh₁, hfar₁, hseg₁⟩ := exists_polygonal_segment M h W a b u u' hab hfar hW hhW hhD
    hWoff haY hbY hau hbu hM hlocal
  have hmove₁ : Moves D (openRegion P) h h₁ := Moves.of_eqOn fun x hx => hh₁ (Or.inr hx)
  have hD₁ : ∀ c s s', CrossesAt D c s s' →
      ∀ᶠ r in 𝓝 s, h₁ (point D (D.overEdge c) r) = h (point D (D.overEdge c) r) :=
    fun c s s' hx => hx.eventually_mem.mono fun r hr => hh₁ (Or.inr hr)
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, lineMap a b r ∈ segment ℝ a b := fun r hr => by
    rw [segment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩
  have ha₁ : h₁ a = a := (hh₁ haY).trans hha
  have hb₁ : h₁ b = b := (hh₁ hbY).trans hhb
  obtain ⟨h₂, hm₂, hS₂⟩ := exists_moves_chord (D := D) hK (h := h₁)
    lineMap_continuous.continuousOn (lineMap_injective ℝ hab).injOn ha hao hb hbo hopen
    (by rw [lineMap_apply_zero, ha₁]) (by rw [lineMap_apply_one, hb₁])
    (fun r hr => hO h₁ hh₁ hfar₁ (hopen (by
      rw [openSegment_eq_image_lineMap]; exact ⟨r, hr, rfl⟩)))
    hseg₁ (fun r hr => mem_image_of_mem h₁ (hmem r hr))
    (fun c s s' hx => by
      obtain ⟨v, hv⟩ := hdir c s s' hx
      exact hmove₁.exists_isOverDirection hx hv)
    (fun c s s' hx => by
      rcases hcr c s s' hx with hoff | hin
      · exact Or.inl (hoff.mp ((hD₁ c s s' hx).mono fun r hr hr' => by rwa [hr]))
      · refine Or.inr ⟨by rw [(hD₁ c s s' hx).self_of_nhds]; exact hin, fun h' => ?_⟩
        rw [← segment_eq_image_lineMap] at h'
        exact absurd h' (hoffcut c s s' hx))
  rw [← segment_eq_image_lineMap] at hS₂
  have ha₂ : h₂ a = a := (hm₂.2 a (by rwa [ha₁])).trans ha₁
  have hb₂ : h₂ b = b := (hm₂.2 b (by rwa [hb₁])).trans hb₁
  obtain ⟨h₃, hm₃, hS₃, hmarks⟩ := exists_moves_marks (D := D) M P a b h₂ hab hao hbo hopen ha₂
    hb₂ hS₂ (hM ▸ inter_subset_left) fun c s s' hx => Or.inr fun h' => by
    rw [← hS₂] at h'
    obtain ⟨y, hy, hye⟩ := h'
    exact hoffcut c s s' hx (h₂.injective hye ▸ hy)
  have hwithin := hm₂.trans hm₃
  refine ⟨h₃, hmove₁.trans hwithin.1, fun x hx hxo => ?_, ?_, hS₃, hmarks⟩
  · rw [hwithin.2 x (by rwa [hh₁ hx]), hh₁ hx]
  · filter_upwards [hfar₁, hK.compl_mem_cocompact] with x hx hxK
    rw [hwithin.2 x fun h' => hxK (openRegion_subset_closedRegion (hx ▸ h')), hx]

end FloerLinks.SameLink
