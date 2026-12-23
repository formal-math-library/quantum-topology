/-
Putting single points into place.
-/
import Canon.Lemmas.FloerLinks.SameLink.Crosscut
import Canon.Lemmas.FloerLinks.SameLink.Regions

/-!
# Putting points into place

Points of a chord of a region that is mapped onto itself slide to their places one after the
other; the apex of two straight pieces ending on the boundary moves to its place by a cone.

## Main results

* `FloerLinks.SameLink.exists_moves_mark`, `FloerLinks.SameLink.exists_moves_marks`.
* `FloerLinks.SameLink.exists_moves_apex`.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)} {a b : ℝ × ℝ}

/-- The line of a chord meets the closed region in the chord alone. -/
theorem mem_segment_of_mem_closedRegion (hao : a ∉ openRegion P) (hbo : b ∉ openRegion P)
    (hopen : openSegment ℝ a b ⊆ openRegion P) {r : ℝ}
    (hr : lineMap a b r ∈ closedRegion P) : r ∈ Icc (0 : ℝ) 1 := by
  have ho : lineMap a b (1 / 2 : ℝ) ∈ openRegion P := hopen (by
    rw [openSegment_eq_image_lineMap]; exact ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have key : ∀ t : ℝ, t ∈ openSegment ℝ (1 / 2 : ℝ) r → lineMap a b t ∈ openRegion P := by
    intro t ht
    refine openSegment_subset_openRegion (openRegion_subset_closedRegion ho) hr
      (fun ℓ hℓ => Or.inl (ho ℓ hℓ)) ?_
    rw [← image_openSegment]
    exact ⟨t, ht, rfl⟩
  constructor <;> by_contra hlt <;> rw [not_le] at hlt
  · refine hao ?_
    simpa using key 0 (by
      rw [openSegment_symm, openSegment_eq_Ioo (by linarith)]; exact ⟨hlt, by norm_num⟩)
  · refine hbo ?_
    simpa using key 1 (by rw [openSegment_eq_Ioo (by linarith)]; exact ⟨by norm_num, hlt⟩)

/-- A point of a chord that is mapped onto itself slides to its place. -/
theorem exists_moves_mark {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {m : ℝ × ℝ} (hab : a ≠ b)
    (hao : a ∉ openRegion P) (hbo : b ∉ openRegion P)
    (hopen : openSegment ℝ a b ⊆ openRegion P) (hha : h a = a) (hhb : h b = b)
    (hS : h '' segment ℝ a b = segment ℝ a b) (hm : m ∈ openSegment ℝ a b)
    (hcr : ∀ c s s', CrossesAt D c s s' →
      (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion P) ∨
      h (point D (D.overEdge c) s) ∉ segment ℝ a b ∨ point D (D.overEdge c) s = m) :
    ∃ h', MovesWithin D (openRegion P) h h' ∧ h' '' segment ℝ a b = segment ℝ a b ∧ h' m = m := by
  classical
  have hne : ∀ x ∈ openSegment ℝ a b, x ≠ a ∧ x ≠ b := fun x hx =>
    ⟨fun h' => hao (h' ▸ hopen hx), fun h' => hbo (h' ▸ hopen hx)⟩
  have hv : h m ∈ openSegment ℝ a b := by
    refine mem_openSegment_of_ne_left_right (fun h' => ?_) (fun h' => ?_)
      (hS ▸ mem_image_of_mem h (openSegment_subset_segment ℝ a b hm))
    · exact (hne m hm).1 (h.injective (hha.symm ▸ h'.symm))
    · exact (hne m hm).2 (h.injective (hhb.symm ▸ h'.symm))
  let sc := fun c => overParam D c
  let η := acrossLine a b
  let T : Finset ℝ := ((Finset.univ : Finset (Fin D.numCrossings)).image
    fun c => |η (h (point D (D.overEdge c) (sc c)))|).filter (0 < ·)
  obtain ⟨ε, hε, hεT⟩ : ∃ ε > 0, ∀ t ∈ T, ε < t := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨1, one_pos, by simp [hT]⟩
    · refine ⟨T.min' hT / 2, half_pos (Finset.mem_filter.1 (T.min'_mem hT)).2, fun t ht => ?_⟩
      linarith [T.min'_le t ht, (Finset.mem_filter.1 (T.min'_mem hT)).2]
  let εc := AffineMap.const ℝ (ℝ × ℝ) ε
  let P' := (εc - η) :: (εc + η) :: P
  have hmem : ∀ x, x ∈ openRegion P' ↔ η x < ε ∧ -ε < η x ∧ x ∈ openRegion P := fun x => by
    simp [P', openRegion, εc, neg_lt_iff_pos_add']
  have hseg : ∀ x ∈ openSegment ℝ a b, x ∈ openRegion P' := fun x hx => by
    have hx' := hx
    rw [openSegment_eq_image_lineMap] at hx'
    obtain ⟨t, -, rfl⟩ := hx'
    rw [hmem, show η (lineMap a b t) = 0 from acrossLine_lineMap a b t]
    exact ⟨hε, by linarith, hopen hx⟩
  obtain ⟨l, hl, hfix, hend, hnear, hdir⟩ := exists_pushes_slide (fun i => P'.get i)
    (fun i => hseg _ hv _ (List.get_mem _ i)) (fun i => hseg _ hm _ (List.get_mem _ i))
  have hfix' : ∀ j, ∀ x ∉ openRegion P', motion (l.take j) x = x := fun j x hx => by
    simp only [openRegion, mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨ℓ, hℓ, hx⟩ := hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hℓ
    exact hfix j x i hx
  obtain ⟨h', hmove, hh'⟩ := exists_movesWithin (D := D) (O := openRegion P') h hl hfix'
    fun c s s' hx => by
    rcases hcr c s s' hx with hoff | hoff | hzm
    · exact Or.inl (hoff.mono fun r hr h' => hr ((hmem _).1 h').2.2)
    · refine Or.inl ?_
      have hK : h (point D (D.overEdge c) s) ∉ closedRegion P' := by
        intro hK
        have h1 := hK (εc - η) (by simp [P'])
        have h2 := hK (εc + η) (by simp [P'])
        have hKP : h (point D (D.overEdge c) s) ∈ closedRegion P :=
          fun ℓ hℓ => hK ℓ (by simp [P', hℓ])
        simp only [AffineMap.coe_sub, AffineMap.coe_add, Pi.sub_apply, Pi.add_apply, εc,
          AffineMap.const_apply] at h1 h2
        by_cases h0 : η (h (point D (D.overEdge c) s)) = 0
        · obtain ⟨r, hr⟩ := exists_eq_lineMap hab h0
          refine hoff ?_
          rw [segment_eq_image_lineMap]
          exact ⟨r, mem_segment_of_mem_closedRegion hao hbo hopen (hr ▸ hKP), hr.symm⟩
        · have := hεT _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩,
            by simp only [sc, ← (eq_params_of_crossesAt hx).1]; exact abs_pos.2 h0⟩)
          simp only [sc, ← (eq_params_of_crossesAt hx).1] at this
          rcases lt_abs.1 this with h3 | h3 <;> linarith
      have hc : ContinuousAt (fun r => h (point D (D.overEdge c) r)) s :=
        (h.continuous.comp lineMap_continuous).continuousAt
      filter_upwards [hc.preimage_mem_nhds
        ((isClosed_closedRegion P').isOpen_compl.mem_nhds hK)] with r hr hr'
      exact hr (openRegion_subset_closedRegion hr')
    · refine Or.inr fun u _ j => ?_
      obtain ⟨d, hd⟩ := hnear j
      rw [hzm]
      refine isStraightAt_of_translation (a := d) ?_
      have hlim : Tendsto (fun r : ℝ => h m + r • u) (𝓝 0) (𝓝 (h m)) := by
        simpa using (tendsto_const_nhds.add (tendsto_id.smul_const u) :
          Tendsto (fun r : ℝ => h m + r • u) (𝓝 0) (𝓝 (h m + (0 : ℝ) • u)))
      exact hlim.eventually hd
  refine ⟨h', hmove.mono fun x hx => ((hmem x).1 hx).2.2, ?_, by rw [hh', hend]⟩
  have hends : ∀ x ∉ openRegion P, h x = x → h' x = x := fun x hx hxx => by
    rw [hmove.2 x fun h'' => hx (hxx ▸ ((hmem _).1 h'').2.2), hxx]
  have himage := image_segment_eq (f := fun s => h' (lineMap a b s))
    (h'.continuous.comp lineMap_continuous).continuousOn
    (fun x _ y _ hxy => lineMap_injective ℝ hab (h'.injective hxy)) hab ?_
  · simp only [lineMap_apply_zero, lineMap_apply_one, hends a hao hha, hends b hbo hhb] at himage
    refine Eq.trans ?_ himage
    rw [segment_eq_image_lineMap, image_image]
  intro s hs
  have hxS : h (lineMap a b s) ∈ segment ℝ a b :=
    hS ▸ mem_image_of_mem h (by rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩)
  rw [segment_eq_image_lineMap] at hxS
  obtain ⟨r, -, hr⟩ := hxS
  obtain ⟨t, ht⟩ := hdir (h (lineMap a b s))
  have hm' := openSegment_subset_segment ℝ a b hm
  have hv' := openSegment_subset_segment ℝ a b hv
  rw [segment_eq_image_lineMap] at hm' hv'
  obtain ⟨r₁, -, hr₁⟩ := hm'
  obtain ⟨r₀, -, hr₀⟩ := hv'
  have hto : h' (lineMap a b s) = lineMap a b (r + t * (r₁ - r₀)) := by
    rw [hh', ht, ← hr, ← hr₀, ← hr₁]
    simp only [lineMap_apply_module']
    module
  rw [hto, acrossLine_lineMap]

/-- Finitely many points of a chord that is mapped onto itself slide to their places. -/
theorem exists_moves_marks (M : Finset (ℝ × ℝ)) :
    ∀ (P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) (a b : ℝ × ℝ) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), a ≠ b →
      a ∉ openRegion P → b ∉ openRegion P → openSegment ℝ a b ⊆ openRegion P → h a = a →
      h b = b → h '' segment ℝ a b = segment ℝ a b → (↑M ⊆ openSegment ℝ a b) →
      (∀ c s s', CrossesAt D c s s' → (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion P) ∨
        h (point D (D.overEdge c) s) ∉ segment ℝ a b) →
      ∃ h', MovesWithin D (openRegion P) h h' ∧ h' '' segment ℝ a b = segment ℝ a b ∧
        ∀ m ∈ M, h' m = m := by
  classical
  induction M using Finset.strongInduction with
  | H M ih =>
    intro P a b h hab hao hbo hopen hha hhb hS hM hcr
    rcases M.eq_empty_or_nonempty with rfl | hne
    · exact ⟨h, MovesWithin.refl D _ h, hS, by simp⟩
    obtain ⟨m, hm, hmin⟩ := M.exists_min_image (alongLine a b) hne
    have hmo := hM hm
    obtain ⟨h₁, hmv₁, hS₁, hm₁⟩ := exists_moves_mark hab hao hbo hopen hha hhb hS hmo
      fun c s s' hx => (hcr c s s' hx).imp id Or.inl
    have hkeep : ∀ x ∉ openRegion P, h x = x → h₁ x = x := fun x hx hxx => by
      rw [hmv₁.2 x (hxx.symm ▸ hx), hxx]
    have hmb : m ≠ b := fun h' => hbo (h' ▸ hopen hmo)
    have hma : a ≠ m := fun h' => hao (h'.symm ▸ hopen hmo)
    obtain ⟨rm, hrm, hrm'⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, lineMap a b r = m := by
      rw [openSegment_eq_image_lineMap] at hmo
      exact hmo
    have hd := sq_add_sq_pos hab
    have halong : ∀ r, alongLine m b (lineMap a b r) =
        (r - rm) * (1 - rm) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := fun r => by
      rw [← hrm', alongLine_apply, lineMap_apply_module', lineMap_apply_module']
      simp
      ring
    let P' := alongLine m b :: P
    have hsub : openRegion P' ⊆ openRegion P := fun x hx ℓ hℓ =>
      hx ℓ (List.mem_cons_of_mem _ hℓ)
    have hmP : m ∉ openRegion P' := fun h' => by
      have := h' _ List.mem_cons_self
      rw [alongLine_apply, sub_self, sub_self, mul_zero, mul_zero, add_zero] at this
      exact lt_irrefl 0 this
    have hopen' : openSegment ℝ m b ⊆ openRegion P' := fun x hx => by
      have hx₀ : x ∈ openSegment ℝ a b := by
        rw [← hrm'] at hx
        nth_rewrite 2 [← lineMap_apply_one (k := ℝ) a b] at hx
        rw [← image_openSegment, openSegment_eq_Ioo hrm.2] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        rw [openSegment_eq_image_lineMap]
        exact ⟨r, ⟨hrm.1.trans hr.1, hr.2⟩, rfl⟩
      rw [openSegment_eq_image_lineMap] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      refine List.forall_mem_cons.2 ⟨?_, hopen hx₀⟩
      rw [alongLine_lineMap]
      exact mul_pos ht.1 (sq_add_sq_pos hmb)
    have hline : ∀ x y : ℝ × ℝ, x ∈ segment ℝ a b → y ∈ segment ℝ a b → x ≠ y →
        h₁ x = x → h₁ y = y → h₁ '' segment ℝ x y = segment ℝ x y := by
      intro x y hx hy hxy hx₁ hy₁
      have himage := image_segment_eq (f := fun s => h₁ (lineMap x y s))
        (h₁.continuous.comp lineMap_continuous).continuousOn
        (fun u _ v _ huv => lineMap_injective ℝ hxy (h₁.injective huv)) hab fun s hs => by
        have hmem : h₁ (lineMap x y s) ∈ segment ℝ a b :=
          hS₁ ▸ mem_image_of_mem h₁ ((convex_segment a b).lineMap_mem hx hy hs)
        rw [segment_eq_image_lineMap] at hmem
        obtain ⟨r, -, hr⟩ := hmem
        rw [← hr, acrossLine_lineMap]
      simp only [lineMap_apply_zero, lineMap_apply_one, hx₁, hy₁] at himage
      refine Eq.trans ?_ himage
      rw [segment_eq_image_lineMap, image_image]
    have ha₁ := hkeep a hao hha
    have hb₁ := hkeep b hbo hhb
    have hmS := openSegment_subset_segment ℝ a b hmo
    have hS' := hline m b hmS (right_mem_segment ℝ a b) hmb hm₁ hb₁
    have hM' : ↑(M.erase m) ⊆ openSegment ℝ m b := by
      intro x hx
      obtain ⟨hxm, hxM⟩ := Finset.mem_erase.1 hx
      have hle := hmin x hxM
      have hxo := hM hxM
      rw [openSegment_eq_image_lineMap] at hxo
      obtain ⟨r, hr, rfl⟩ := hxo
      rw [← hrm', alongLine_lineMap, alongLine_lineMap] at hle
      have hrle : rm < r :=
        (le_of_mul_le_mul_right hle hd).lt_of_ne fun h' => hxm (by rw [← hrm', h'])
      rw [← hrm']
      nth_rewrite 2 [← lineMap_apply_one (k := ℝ) a b]
      rw [← image_openSegment, openSegment_eq_Ioo hrm.2]
      exact ⟨r, ⟨hrle, hr.2⟩, rfl⟩
    have hcr' : ∀ c s s', CrossesAt D c s s' →
        (∀ᶠ r in 𝓝 s, h₁ (point D (D.overEdge c) r) ∉ openRegion P') ∨
          h₁ (point D (D.overEdge c) s) ∉ segment ℝ m b := by
      intro c s s' hx
      rcases hcr c s s' hx with hoff | hoff
      · refine Or.inl ?_
        filter_upwards [hoff] with r hr
        rw [hmv₁.2 _ hr]
        exact fun h' => hr (hsub h')
      · refine Or.inr fun h' => hoff ?_
        have h'' := (convex_segment a b).segment_subset hmS (right_mem_segment ℝ a b) h'
        rw [← hS₁] at h''
        obtain ⟨y, hy, hye⟩ := h''
        rw [← h₁.injective hye, ← hS]
        exact mem_image_of_mem h hy
    obtain ⟨h₂, hmv₂, hS₂, hM₂⟩ := ih (M.erase m) (Finset.erase_ssubset hm) P' m b h₁ hmb hmP
      (fun h' => hbo (hsub h')) hopen' hm₁ hb₁ hS' hM' hcr'
    have hfix₂ : ∀ x ∈ segment ℝ a m, h₂ x = h₁ x := fun x hx => by
      refine hmv₂.2 x fun h' => ?_
      have hx' : h₁ x ∈ segment ℝ a m :=
        hline a m (left_mem_segment ℝ a b) hmS hma ha₁ hm₁ ▸ mem_image_of_mem h₁ hx
      rw [← hrm'] at hx'
      nth_rewrite 1 [← lineMap_apply_zero (k := ℝ) a b] at hx'
      rw [← image_segment, segment_eq_Icc hrm.1.le] at hx'
      obtain ⟨r, hr, hr'⟩ := hx'
      have := h' _ List.mem_cons_self
      rw [← hr', halong] at this
      nlinarith [mul_pos (sub_pos.2 hrm.2) hd, hr.2]
    refine ⟨h₂, hmv₁.trans (hmv₂.mono hsub), ?_, fun x hx => ?_⟩
    · rw [← segment_union_lineMap a b (Ioo_subset_Icc_self hrm), hrm', image_union,
          image_congr hfix₂, hS₂,
        hline a m (left_mem_segment ℝ a b) hmS hma ha₁ hm₁]
    · rcases eq_or_ne x m with rfl | hne'
      · rw [hfix₂ x (right_mem_segment ℝ a x), hm₁]
      · exact hM₂ x (Finset.mem_erase.2 ⟨hne', hx⟩)

/-- The apex of two straight pieces that end on the boundary of a region moves to its place. -/
theorem exists_moves_apex {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {p q z : ℝ × ℝ}
    (hp : p ∈ closedRegion P) (hpo : p ∉ openRegion P) (hq : q ∈ closedRegion P)
    (hqo : q ∉ openRegion P) (hz : z ∈ openRegion P) (hhz : h z ∈ openRegion P)
    (hhp : h '' segment ℝ p z = segment ℝ p (h z)) (hhq : h '' segment ℝ q z = segment ℝ q (h z))
    (hcr : ∀ c s s', CrossesAt D c s s' →
      ∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion P) :
    ∃ h', MovesWithin D (openRegion P) h h' ∧ h' z = z ∧
      h' '' segment ℝ p z = segment ℝ p z ∧ h' '' segment ℝ q z = segment ℝ q z := by
  obtain ⟨l, hl, hfix, hend, hcone⟩ := exists_pushes_move (fun i => P.get i)
    (fun i => hhz _ (List.get_mem _ i)) (fun i => hz _ (List.get_mem _ i)) (L := 1) one_pos
  have hfix' : ∀ j, ∀ x ∉ openRegion P, motion (l.take j) x = x := fun j x hx => by
    simp only [openRegion, mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨ℓ, hℓ, hx⟩ := hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hℓ
    exact hfix j x i hx
  obtain ⟨h', hmove, hh'⟩ := exists_movesWithin (D := D) (O := openRegion P) h
    (fun d hd => (hl d hd).1) hfix' fun c s s' hx => Or.inl (hcr c s s' hx)
  obtain ⟨u, -, hu⟩ := hcone l.length
  rw [List.take_length] at hu
  have hfrom : ∀ y ∈ closedRegion P, y ∉ openRegion P →
      motion l '' segment ℝ y (h z) = segment ℝ y z := by
    intro y hy hyo
    have hu' := hu y (fun i => hy _ (List.get_mem _ i)) ?_
    · have hu0 := hu' 0 (left_mem_Icc.2 zero_le_one)
      rw [lineMap_apply_zero, lineMap_apply_zero, hend] at hu0
      subst hu0
      rw [segment_symm ℝ y, segment_symm ℝ y, segment_eq_image_lineMap,
        segment_eq_image_lineMap, image_image]
      exact image_congr hu'
    · simp only [openRegion, mem_ofPred_eq, not_forall, not_lt] at hyo
      obtain ⟨ℓ, hℓ, hle⟩ := hyo
      obtain ⟨i, rfl⟩ := List.get_of_mem hℓ
      exact ⟨i, le_antisymm hle (hy _ (List.get_mem _ i))⟩
  have hrw : ∀ X : Set (ℝ × ℝ), h' '' X = motion l '' (h '' X) := fun X => by
    rw [image_image]
    exact image_congr fun x _ => hh' x
  exact ⟨h', hmove, by rw [hh', hend], by rw [hrw, hhp, hfrom p hp hpo],
    by rw [hrw, hhq, hfrom q hq hqo]⟩

end FloerLinks.SameLink
