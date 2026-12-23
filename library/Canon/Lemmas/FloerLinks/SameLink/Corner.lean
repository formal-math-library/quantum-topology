/-
A bend with both rays to one side of its band.
-/
import Canon.Lemmas.FloerLinks.SameLink.Bands
import Canon.Lemmas.FloerLinks.SameLink.Division
import Canon.Lemmas.FloerLinks.SameLink.LevelPoint
import Canon.Lemmas.FloerLinks.SameLink.Stars

/-!
# Bends with both rays to one side

In a band whose other pieces are straightened chords, a bend whose two rays end on one level
leaves a gap on the other level.  A cut from between the ends of the rays to the gap meets one ray
only; it is straightened first and splits the bend from the piece cut off.

## Main results

* `FloerLinks.SameLink.exists_gap`: the gap.
* `FloerLinks.SameLink.exists_moves_sameSide`: such a bend is put in place.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {ε A M a b : ℝ} {T : Finset ℝ}

/-- The grid with finitely many chords is a polygonal graph. -/
theorem isSegmentUnion_gridSet_union (ε A M : ℝ) (T : Finset ℝ)
    (C : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
    IsSegmentUnion (gridSet ε A M T ∪ ⋃ S ∈ C, segment ℝ S.1 S.2) :=
  (isSegmentUnion_gridSet ε A M T).union ⟨C, rfl⟩

/-- A gap between disjoint chords that run from level to level leaves a gap at the other level,
where finitely many given heights can be avoided. -/
theorem exists_gap {C : Finset ((ℝ × ℝ) × (ℝ × ℝ))} (hab : a < b) {c d : ℝ}
    (hcd : c = a ∧ d = b ∨ c = b ∧ d = a) (hM : 0 < M)
    (hC : ∀ S ∈ C, IsChord (band ε a b M) S ∧ tilt ε S.1 = a ∧ tilt ε S.2 = b ∧
      S.1.2 ∈ Ioo (-M) M ∧ S.2.2 ∈ Ioo (-M) M)
    (hdisj : ∀ S ∈ C, ∀ S' ∈ C, S ≠ S' → Disjoint (segment ℝ S.1 S.2) (segment ℝ S'.1 S'.2))
    {p : ℝ × ℝ} (hp : tilt ε p = c) (hpC : ∀ S ∈ C, p ∉ segment ℝ S.1 S.2)
    (hp2 : p.2 ∈ Icc (-M) M) {F : Set ℝ} (hF : F.Finite) :
    ∃ y ∈ Ioo (-M) M, y ∉ F ∧ ∀ S ∈ C, 0 < sideOf S p (d - ε * y, y) := by
  classical
  let atC : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun S => if c = a then S.1.2 else S.2.2
  let atD : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun S => if c = a then S.2.2 else S.1.2
  have hval : ∀ S ∈ C, ∀ x : ℝ × ℝ,
      (tilt ε x = c → acrossLine S.1 S.2 x = (b - a) * (x.2 - atC S)) ∧
      (tilt ε x = d → acrossLine S.1 S.2 x = (b - a) * (x.2 - atD S)) := by
    intro S hS x
    obtain ⟨-, h1, h2, -, -⟩ := hC S hS
    rw [tilt_apply] at h1 h2
    have hform : ∀ t, tilt ε x = t → (t = a → acrossLine S.1 S.2 x = (b - a) * (x.2 - S.1.2)) ∧
        (t = b → acrossLine S.1 S.2 x = (b - a) * (x.2 - S.2.2)) := by
      intro t ht
      rw [tilt_apply] at ht
      constructor <;> rintro rfl <;> rw [acrossLine_apply, det2, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_sub, Prod.snd_sub]
      · linear_combination (x.2 - S.1.2) * (h2 - h1) - (S.2.2 - S.1.2) * (ht - h1)
      · linear_combination (x.2 - S.1.2) * (h2 - h1) - (S.2.2 - S.1.2) * (ht - h1)
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => by simp [atC, (hform _ h).1 rfl], fun h => by simp [atD, (hform _ h).2 rfl]⟩
    · exact ⟨fun h => by simp [atC, hab.ne', (hform _ h).2 rfl],
        fun h => by simp [atD, hab.ne', (hform _ h).1 rfl]⟩
  have hatD : ∀ S ∈ C, atD S ∈ Ioo (-M) M := fun S hS => by
    obtain ⟨-, -, -, h1, h2⟩ := hC S hS
    by_cases h : c = a <;> simp [atD, h] <;> assumption
  have hneC : ∀ S ∈ C, p.2 ≠ atC S := fun S hS h => hpC S hS ((hC S hS).1.mem_segment
    (mem_closedRegion_band.2 ⟨by rw [hp]; rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩
                                 <;> simp [hab.le], hp2⟩)
    (by rw [(hval S hS p).1 hp, h, sub_self, mul_zero]))
  let lo := (insert (-M) ((C.filter fun S => atC S < p.2).image atD)).max'
    (Finset.insert_nonempty _ _)
  let hi := (insert M ((C.filter fun S => p.2 < atC S).image atD)).min'
    (Finset.insert_nonempty _ _)
  have hpoint : ∀ S ∈ C, ∃ u ∈ segment ℝ S.1 S.2, ∃ w ∈ segment ℝ S.1 S.2,
      tilt ε u = c ∧ u.2 = atC S ∧ tilt ε w = d ∧ w.2 = atD S := fun S hS => by
    obtain ⟨-, h1, h2, -, -⟩ := hC S hS
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, left_mem_segment ℝ _ _, _, right_mem_segment ℝ _ _, h1, by simp [atC], h2,
        by simp [atD]⟩
    · exact ⟨_, right_mem_segment ℝ _ _, _, left_mem_segment ℝ _ _, h2, by simp [atC, hab.ne'],
        h1, by simp [atD, hab.ne']⟩
  have horder : ∀ S ∈ C, ∀ S' ∈ C, atC S < p.2 → p.2 < atC S' → atD S < atD S' := by
    intro S hS S' hS' h h'
    have hne : S ≠ S' := fun he => (h.trans h').ne (he ▸ rfl)
    obtain ⟨u, hu, w, hw, hu1, hu2, hw1, hw2⟩ := hpoint S' hS'
    have hpos := (hC S hS).1.sideOf_pos (convex_segment _ _).isPreconnected
      ((convex_closedRegion _).segment_subset (hC S' hS').1.2.1 (hC S' hS').1.2.2.2.1)
      (hdisj S' hS' S hS hne.symm) hu hw
    rw [sideOf_apply, (hval S hS u).1 hu1, (hval S hS w).2 hw1, hu2, hw2] at hpos
    have hba : 0 < b - a := sub_pos.2 hab
    have h1 : 0 < (b - a) * (atC S' - atC S) := mul_pos hba (sub_pos.2 (h.trans h'))
    nlinarith [pos_of_mul_pos_right hpos h1.le]
  have hlohi : lo < hi := by
    obtain hl | hl := Finset.mem_insert.1 (Finset.max'_mem
        (insert (-M) ((C.filter fun S => atC S < p.2).image atD)) (Finset.insert_nonempty _ _)) <;>
      obtain hh | hh := Finset.mem_insert.1 (Finset.min'_mem
        (insert M ((C.filter fun S => p.2 < atC S).image atD)) (Finset.insert_nonempty _ _)) <;>
      simp only [lo, hi] <;>
      (try obtain ⟨S, hS, hl⟩ := Finset.mem_image.1 hl) <;>
      (try obtain ⟨S', hS', hh⟩ := Finset.mem_image.1 hh)
    · rw [hl, hh]; linarith
    · rw [hl, ← hh]; exact (hatD S' (Finset.mem_filter.1 hS').1).1
    · rw [← hl, hh]; exact (hatD S (Finset.mem_filter.1 hS).1).2
    · rw [← hl, ← hh]
      exact horder S (Finset.mem_filter.1 hS).1 S' (Finset.mem_filter.1 hS').1
        (Finset.mem_filter.1 hS).2 (Finset.mem_filter.1 hS').2
  obtain ⟨y, ⟨hylo, hyhi⟩, hyF⟩ := ((Ioo_infinite hlohi).sdiff hF).nonempty
  have hloM : -M ≤ lo := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hhiM : hi ≤ M := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨y, ⟨hloM.trans_lt hylo, hyhi.trans_le hhiM⟩, hyF, fun S hS => ?_⟩
  rw [sideOf_apply, (hval S hS p).1 hp, (hval S hS _).2 (by simp)]
  have hba : 0 < b - a := sub_pos.2 hab
  rcases lt_or_gt_of_ne (hneC S hS) with h | h
  · have hle : hi ≤ atD S := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hS, h⟩)))
    exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  · have hle : atD S ≤ lo := Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hS, h⟩)))
    exact mul_pos (by nlinarith) (by nlinarith)

/-- A bend whose rays end on one level of its band is put in place with a cut from between their
ends that separates the first end from the bend. -/
theorem exists_moves_sameSide_of_cut (hM : 0 < M) (hA : 0 < A) {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hh : IsGridMap D ε A M T h) (ha : a ∈ insert (-A) (insert A T))
    (hb : b ∈ insert (-A) (insert A T)) (ha' : -A ≤ a) (hb' : b ≤ A)
    (hgap : ∀ t ∈ T, t ∉ Ioo a b) {C : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    (hC : ∀ S ∈ C, IsChord (band ε a b M) S ∧ tilt ε S.1 = a ∧ tilt ε S.2 = b ∧
      h '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2 ∧ segment ℝ S.1 S.2 ⊆ diagramSupport D)
    {c d : ℝ} (hcd : c = a ∧ d = b ∨ c = b ∧ d = a) {p q z : ℝ × ℝ}
    (hsupp : diagramSupport D ⊆ openRegion (band ε (-A) A M)) (hT : ∀ t ∈ T, t ∈ Ioo (-A) A)
    (hp : tilt ε p = c) (hq : tilt ε q = c) (hz : tilt ε z ∈ Ioo a b) (hpq : p ≠ q)
    (hhp : h p = p) (hhq : h q = q)
    (hsub : segment ℝ p z ∪ segment ℝ q z ⊆ diagramSupport D)
    (hmeet : segment ℝ p z ∩ segment ℝ q z = {z})
    (hoffC : ∀ S ∈ C, Disjoint (segment ℝ p z ∪ segment ℝ q z) (segment ℝ S.1 S.2))
    (hcover : diagramSupport D ∩ closedRegion (band ε a b M) ⊆
      (⋃ S ∈ C, segment ℝ S.1 S.2) ∪ segment ℝ p z ∪ segment ℝ q z)
    (hlocal : ∀ x ∈ segment ℝ p z ∪ segment ℝ q z, tilt ε x ≠ tilt ε z →
      ∃ w, (∀ᶠ y in 𝓝 x, y ∈ diagramSupport D ↔ det2 w (y - x) = 0) ∧
        ((x ∈ segment ℝ p z ∧ w = z - p) ∨ (x ∈ segment ℝ q z ∧ w = z - q)))
    (hcross : ∀ c' s s', CrossesAt D c' s s' →
      (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c') r) ∉ openRegion (band ε a b M)) ∧
        point D (D.overEdge c') s ∉ closedRegion (band ε a b M))
    (y : ℝ) (hy : y ∈ Ioo (-M) M) (hyside : ∀ S ∈ C, 0 < sideOf S p (d - ε * y, y))
    (hopp : acrossLine (lineMap p q (1 / 2 : ℝ)) (d - ε * y, y) p *
      acrossLine (lineMap p q (1 / 2 : ℝ)) (d - ε * y, y) z < 0) :
    ∃ h', IsGridMap D ε A M T h' ∧ Moves D (openRegion (band ε a b M)) h h' ∧
      (∀ x ∈ diagramSupport D, h x ∉ openRegion (band ε a b M) → h' x = h x) ∧
      (∀ S ∈ C, h' '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2) ∧ h' z = z ∧
      h' '' segment ℝ p z = segment ℝ p z ∧ h' '' segment ℝ q z = segment ℝ q z := by
  classical
  have hab : a < b := hz.1.trans hz.2
  have hsuppM : ∀ x ∈ diagramSupport D, x.2 ∈ Ioo (-M) M :=
    fun x hx => (mem_openRegion_band.1 (hsupp hx)).2
  have hcIcc : c ∈ Icc a b ∧ d ∈ Icc a b := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab.le]
  have hcne : c ∉ Ioo a b ∧ d ∉ Ioo a b := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hcdne : c ≠ d := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab.ne, hab.ne']
  have hcz : c ≠ tilt ε z := fun he => hcne.1 (he ▸ hz)
  have hB := hh.mapsTo_band hM hA ha hb ha' hb'
  have hBK := isCompact_band ε a b M
  let m : ℝ × ℝ := lineMap p q (1 / 2 : ℝ)
  have hpS : p ∈ diagramSupport D := hsub (Or.inl (left_mem_segment ℝ _ _))
  have hqS : q ∈ diagramSupport D := hsub (Or.inr (left_mem_segment ℝ _ _))
  have hzS : z ∈ diagramSupport D := hsub (Or.inl (right_mem_segment ℝ _ _))
  have hpK : p ∈ closedRegion (band ε a b M) :=
    mem_closedRegion_band.2 ⟨hp.symm ▸ hcIcc.1, Ioo_subset_Icc_self (hsuppM p hpS)⟩
  have hqK : q ∈ closedRegion (band ε a b M) :=
    mem_closedRegion_band.2 ⟨hq.symm ▸ hcIcc.1, Ioo_subset_Icc_self (hsuppM q hqS)⟩
  have hzO : z ∈ openRegion (band ε a b M) := mem_openRegion_band.2 ⟨hz, hsuppM z hzS⟩
  let P := sidesRegion (band ε a b M) C p
  have hpC : ∀ S ∈ C, p ∉ segment ℝ S.1 S.2 := fun S hS =>
    (hoffC S hS).notMem_of_mem_left (Or.inl (left_mem_segment ℝ _ _))
  have hstarK : segment ℝ p z ∪ segment ℝ q z ⊆ closedRegion (band ε a b M) := union_subset
    ((convex_closedRegion _).segment_subset hpK (openRegion_subset_closedRegion hzO))
    ((convex_closedRegion _).segment_subset hqK (openRegion_subset_closedRegion hzO))
  have hside : ∀ S ∈ C, ∀ x ∈ segment ℝ p z ∪ segment ℝ q z, 0 < sideOf S p x := fun S hS x hx =>
    (hC S hS).1.sideOf_pos
      ((convex_segment p z).isPreconnected.union z (right_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _) (convex_segment q z).isPreconnected)
      hstarK (hoffC S hS) (Or.inl (left_mem_segment ℝ _ _)) hx
  have hmc : tilt ε m = c := by
    simp only [m, lineMap_apply_module', map_add, map_smul, map_sub, hp, hq, sub_self, smul_zero,
      zero_add]
  have hm2 : m.2 ∈ Ioo (-M) M := by
    simp only [m, lineMap_apply_module', Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    have h1 := hsuppM p hpS
    have h2 := hsuppM q hqS
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmside : ∀ S ∈ C, 0 < sideOf S p m := fun S hS => by
    have h1 := hside S hS p (Or.inl (left_mem_segment ℝ _ _))
    have h2 := hside S hS q (Or.inr (left_mem_segment ℝ _ _))
    rw [show m = lineMap p q (1 / 2 : ℝ) from rfl, apply_lineMap, lineMap_apply_ring']
    linarith
  have hline : ∀ u w : ℝ × ℝ, tilt ε u = c → tilt ε w = c → ∀ x ∈ segment ℝ u w, tilt ε x = c :=
    fun u w hu hw x hx => by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨r, -, rfl⟩ := hx
    rw [lineMap_apply_module', map_add, map_smul, map_sub, hu, hw, sub_self, smul_zero, zero_add]
  have honly : ∀ u, tilt ε u = c → ∀ x ∈ segment ℝ u z, tilt ε x = c → x = u :=
    fun u hu x hx hxc => by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨r, -, rfl⟩ := hx
    rw [lineMap_apply_module', map_add, map_smul, map_sub, hu, smul_eq_mul,
      add_eq_right, mul_eq_zero] at hxc
    rw [hxc.resolve_right (sub_ne_zero.2 hcz.symm), lineMap_apply_zero]
  -- between the two ends the level is free
  have hfreepq : ∀ x ∈ openSegment ℝ p q,
      x ∉ diagramSupport D ∧ ∀ S ∈ C, x ∉ segment ℝ S.1 S.2 := by
    intro x hx
    have hxs := openSegment_subset_segment ℝ _ _ hx
    have hxpos : ∀ S ∈ C, 0 < sideOf S p x := fun S hS => by
      rw [segment_eq_image_lineMap] at hxs
      obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hxs
      have h1 := hside S hS p (Or.inl (left_mem_segment ℝ _ _))
      have h2 := hside S hS q (Or.inr (left_mem_segment ℝ _ _))
      rw [apply_lineMap, lineMap_apply_ring']
      rcases hr0.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith
    refine ⟨fun hxD => ?_, fun S hS h' => (hxpos S hS).ne' (sideOf_eq_zero h')⟩
    have hxc := hline p q hp hq x hxs
    rcases hcover ⟨hxD, (convex_closedRegion _).segment_subset hpK hqK hxs⟩ with (hx' | hx') | hx'
    · obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.1 hx'
      exact (hxpos S hS).ne' (sideOf_eq_zero hxS)
    · exact hpq (left_mem_openSegment_iff.1 (honly p hp x hx' hxc ▸ hx))
    · exact hpq (right_mem_openSegment_iff.1 (honly q hq x hx' hxc ▸ hx))
  have hmo' : m ∈ openSegment ℝ p q := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hmD : m ∉ diagramSupport D := (hfreepq m hmo').1
  let r : ℝ × ℝ := (d - ε * y, y)
  have hrd : tilt ε r = d := by simp [r]
  have hrD : r ∉ diagramSupport D := fun hrD => by
    have hrK' : r ∈ closedRegion (band ε a b M) :=
      mem_closedRegion_band.2 ⟨hrd.symm ▸ hcIcc.2, Ioo_subset_Icc_self hy⟩
    rcases hcover ⟨hrD, hrK'⟩ with (hx' | hx') | hx'
    · obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.1 hx'
      exact (hyside S hS).ne' (sideOf_eq_zero hxS)
    all_goals
      rw [segment_eq_image_lineMap] at hx'
      obtain ⟨s, ⟨hs0, hs1⟩, he⟩ := hx'
      have h1 := congrArg (tilt ε) he
      rw [hrd, lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul] at h1
      first | rw [hp] at h1 | rw [hq] at h1
      rcases hcd with ⟨hc', hd'⟩ | ⟨hc', hd'⟩ <;> nlinarith [hz.1, hz.2]
  let η := acrossLine m r
  have hηm : η m = 0 := by simp [η, acrossLine_apply, det2]
  have hηform : ∀ x, η x = (d - c) * (x.2 - m.2) - (y - m.2) * (tilt ε x - c) := fun x => by
    have hm1 : m.1 = c - ε * m.2 := by rw [tilt_apply] at hmc; linarith
    simp only [η, acrossLine_apply, det2, Prod.fst_sub, Prod.snd_sub, tilt_apply, r, hm1]
    ring
  have hηpq : η p + η q = 0 := by
    have : m.2 = (p.2 + q.2) / 2 := by
      simp only [m, lineMap_apply_module', Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      ring
    rw [hηform, hηform, hp, hq, this]
    ring
  have hηp : η p ≠ 0 := by
    rw [hηform, hp, sub_self, mul_zero, sub_zero, mul_ne_zero_iff]
    refine ⟨sub_ne_zero.2 hcdne.symm, sub_ne_zero.2 fun he => hpq (Prod.ext ?_ ?_)⟩ <;>
    · simp only [m, lineMap_apply_module', Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
        smul_eq_mul] at he
      rw [tilt_apply] at hp hq
      have h2 : p.2 = q.2 := by linarith
      first | exact h2 | (rw [h2] at hp; linarith)
  have hηz : η z ≠ 0 := fun h0 => lt_irrefl (0 : ℝ) (by
    have h' : η p * η z < 0 := hopp
    rwa [h0, mul_zero] at h')
  let t₀ := η p / (η p - η z)
  have hden : η p - η z ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hopp
    exact hopp.not_ge (mul_self_nonneg _)
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by
    rcases mul_neg_iff.1 hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg h1 (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  let x₀ : ℝ × ℝ := lineMap p z t₀
  have hx₀η : η x₀ = 0 := by
    simp only [x₀, apply_lineMap, lineMap_apply_ring', t₀]
    field_simp
    ring
  have hx₀open : x₀ ∈ openSegment ℝ p z := by
    rw [openSegment_eq_image_lineMap]; exact ⟨t₀, ht₀, rfl⟩
  have hx₀seg := openSegment_subset_segment ℝ _ _ hx₀open
  have hmr : m ≠ r := fun he => hcdne (by rw [← hmc, he, hrd])
  have hmK : m ∈ closedRegion P := mem_closedRegion_sides.2
    ⟨mem_closedRegion_band.2 ⟨hmc.symm ▸ hcIcc.1, Ioo_subset_Icc_self hm2⟩,
      fun S hS => (hmside S hS).le⟩
  have hrK : r ∈ closedRegion P := mem_closedRegion_sides.2
    ⟨mem_closedRegion_band.2 ⟨hrd.symm ▸ hcIcc.2, Ioo_subset_Icc_self hy⟩,
      fun S hS => (hyside S hS).le⟩
  have hmo : m ∉ openRegion P := fun h' =>
    hcne.1 (hmc ▸ (mem_openRegion_band.1 (mem_openRegion_sides.1 h').1).1)
  have hro : r ∉ openRegion P := fun h' =>
    hcne.2 (hrd ▸ (mem_openRegion_band.1 (mem_openRegion_sides.1 h').1).1)
  have hopen : openSegment ℝ m r ⊆ openRegion P := by
    refine openSegment_subset_openRegion hmK hrK fun ℓ hℓ => ?_
    simp only [P, sidesRegion, List.mem_append, List.mem_map, Finset.mem_toList] at hℓ
    rcases hℓ with ⟨S, hS, rfl⟩ | hℓ
    · exact Or.inl (hmside S hS)
    · simp only [band, List.mem_cons, List.not_mem_nil, or_false] at hℓ
      rcases hℓ with rfl | rfl | rfl | rfl <;>
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hmc, hrd, hab, neg_lt_iff_pos_add.1 hm2.1, hm2.2, -tilt_apply]
  let W := gridSet ε A M T ∪ ⋃ S ∈ C, segment ℝ S.1 S.2
  have hhW : h '' W = W := by
    simp only [W, image_union, image_iUnion₂, hh.image_gridSet hM hA]
    exact congrArg _ (iUnion₂_congr fun S hS => (hC S hS).2.2.2.1)
  have hPB : openRegion P ⊆ openRegion (band ε a b M) := fun x hx => (mem_openRegion_sides.1 hx).1
  have hWP : ∀ x ∈ W, x ∉ openRegion P := by
    rintro x (hx | hx) h'
    · exact notMem_band_of_mem_gridSet hM hgap ha' hb' hx (hPB h')
    · obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.1 hx
      exact ((mem_openRegion_sides.1 h').2 S hS).ne' (sideOf_eq_zero hxS)
  have hdock : ∀ (u v : ℝ × ℝ) (e : ℝ), tilt ε u = e → e = c ∨ e = d → u.2 ∈ Ioo (-M) M →
      u ∉ diagramSupport D → (∀ S ∈ C, u ∉ segment ℝ S.1 S.2) → tilt ε v ≠ e →
      tilt ε v ∈ Icc a b → u ∈ W ∧ Docks (W ∪ diagramSupport D) u v (-ε, 1) := by
    intro u v e hu he hu2 huD huC hv hvab
    have heL : e ∈ insert (-A) (insert A T) ∧ (e = a ∨ e = b) := by
      rcases he with rfl | rfl <;> rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb]
    have hmem : ∀ x : ℝ × ℝ, tilt ε x = e → x.2 ∈ Icc (-M) M → x ∈ W := fun x hx hx2 =>
      Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, heL.1, (mem_segment_levelEnds hM).2 ⟨hx, hx2⟩⟩))
    have hform : ∀ x, det2 (-ε, 1) (x - u) = -(tilt ε x - e) := fun x => by
      rw [← hu]; simp [det2]; ring
    refine ⟨hmem u hu (Ioo_subset_Icc_self hu2), ?_, ?_⟩
    · rw [hform]; simp only [neg_ne_zero, sub_ne_zero]; exact hv
    have h1 : ∀ᶠ x in 𝓝 u, x ∉ diagramSupport D :=
      (isSegmentUnion_diagramSupport D).isCompact.isClosed.isOpen_compl.mem_nhds huD
    have h2 : ∀ᶠ x in 𝓝 u, x ∉ ⋃ S ∈ C, segment ℝ S.1 S.2 := by
      refine ((C.finite_toSet.isClosed_biUnion fun S _ => ?_).isOpen_compl).mem_nhds ?_
      · exact (isSegmentUnion_segment S.1 S.2).isCompact.isClosed
      · exact fun h' => by
          obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.1 h'
          exact huC S hS hxS
    have hpre : ∀ᶠ x in 𝓝 u, x.2 ∈ Ioo (-M) M :=
      (continuous_snd.continuousAt (x := u)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hu2)
    have htilt : ∀ᶠ x in 𝓝 u, tilt ε x ∈ Ioo (e - (b - a)) (e + (b - a)) :=
      ((tilt ε).continuous_of_finiteDimensional.continuousAt (x := u)).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by rw [hu]; constructor <;> linarith))
    filter_upwards [h1, h2, hpre, htilt] with x hxD hxC hx2 hxt
    refine ⟨fun hx => ?_, fun h0 => ?_⟩
    · have hg := notMem_band_of_mem_gridSet hM hgap ha' hb'
        ((hx.resolve_right hxD).resolve_right hxC)
      rw [hform, hform]
      by_contra hlt
      refine hg (mem_openRegion_band.2 ⟨?_, hx2⟩)
      obtain ⟨hv1, hv2⟩ := hvab
      rcases heL.2 with hea | heb
      · refine ⟨?_, by linarith [hxt.2]⟩
        have : 0 < tilt ε v - a := sub_pos.2 (hv1.lt_of_ne (by rw [← hea]; exact hv.symm))
        nlinarith
      · refine ⟨by linarith [hxt.1], ?_⟩
        have : tilt ε v - b < 0 := sub_neg.2 (hv2.lt_of_ne (by rw [← heb]; exact hv))
        nlinarith
    · rw [hform, neg_eq_zero, sub_eq_zero] at h0
      exact Or.inl (hmem x h0 (Ioo_subset_Icc_self hx2))
  obtain ⟨hmW, hdockm⟩ := hdock m r c hmc (Or.inl rfl) hm2 hmD
    (fun S hS h' => (hmside S hS).ne' (sideOf_eq_zero h')) (hrd.symm ▸ hcdne.symm)
    (hrd.symm ▸ hcIcc.2)
  obtain ⟨hrW, hdockr⟩ := hdock r m d hrd (Or.inr rfl) hy hrD
    (fun S hS h' => (hyside S hS).ne' (sideOf_eq_zero h')) (hmc.symm ▸ hcdne)
    (hmc.symm ▸ hcIcc.1)
  have hηline : ∀ x ∈ segment ℝ m r, η x = 0 := fun x hx => by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, -, rfl⟩ := hx
    exact acrossLine_lineMap _ _ _
  have hηray : ∀ u, η u * η z ≤ 0 → η u ≠ 0 → ∀ x ∈ segment ℝ u z, η x = 0 →
      x = lineMap u z (η u / (η u - η z)) := fun u hneg hu x hx h0 => by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, -, rfl⟩ := hx
    rw [apply_lineMap, lineMap_apply_ring'] at h0
    have hd : η u - η z ≠ 0 := fun h' => by
      rw [← sub_eq_zero.1 h'] at hneg
      exact hu (mul_self_eq_zero.1 (le_antisymm hneg (mul_self_nonneg _)))
    congr 1
    rw [eq_div_iff hd]
    linarith
  have hqside : 0 < η q * η z := by rw [show η q = -η p by linarith]; linarith
  have hqray : ∀ x ∈ segment ℝ q z, η x ≠ 0 := fun x hx h0 => by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    rw [apply_lineMap, lineMap_apply_ring'] at h0
    have h1 : (1 - t) * (η q * η z) + t * (η z * η z) = 0 := by linear_combination η z * h0
    rcases ht1.eq_or_lt with rfl | hlt
    · exact hηz (mul_self_eq_zero.1 (by linarith))
    · nlinarith [mul_pos (sub_pos.2 hlt) hqside, mul_nonneg ht0 (mul_self_nonneg (η z))]
  have hpray : ∀ x ∈ segment ℝ p z, η x = 0 → x = x₀ := fun x hx h0 =>
    hηray p hopp.le hηp x hx h0
  have hx₀O : x₀ ∈ openRegion P := by
    refine mem_openRegion_sides.2 ⟨?_, fun S hS => hside S hS _ (Or.inl hx₀seg)⟩
    exact openSegment_subset_openRegion hpK (openRegion_subset_closedRegion hzO)
      (fun ℓ hℓ => Or.inr (hzO ℓ hℓ)) hx₀open
  have hx₀mr : x₀ ∈ openSegment ℝ m r := by
    obtain ⟨t, ht⟩ := exists_eq_lineMap hmr hx₀η
    have hI := mem_segment_of_mem_closedRegion hmo hro hopen
      (ht ▸ openRegion_subset_closedRegion hx₀O : lineMap m r t ∈ closedRegion P)
    rw [openSegment_eq_image_lineMap]
    refine ⟨t, ⟨hI.1.lt_of_ne fun h' => hmo ?_, hI.2.lt_of_ne fun h' => hro ?_⟩, ht.symm⟩
    · rw [← h', lineMap_apply_zero] at ht
      exact ht ▸ hx₀O
    · rw [h', lineMap_apply_one] at ht
      exact ht ▸ hx₀O
  have hmeetcut : openSegment ℝ m r ∩ diagramSupport D = ({x₀} : Finset (ℝ × ℝ)) := by
    rw [Finset.coe_singleton]
    refine Subset.antisymm (fun x ⟨hx, hxD⟩ => ?_) (singleton_subset_iff.2
      ⟨hx₀mr, hsub (Or.inl hx₀seg)⟩)
    have hxO := hopen hx
    have h0 := hηline x (openSegment_subset_segment ℝ _ _ hx)
    rcases hcover ⟨hxD, openRegion_subset_closedRegion (hPB hxO)⟩ with (hx' | hx') | hx'
    · obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.1 hx'
      exact absurd (sideOf_eq_zero hxS) ((mem_openRegion_sides.1 hxO).2 S hS).ne'
    · exact hpray x hx' h0
    · exact absurd h0 (hqray x hx')
  have hx₀t : tilt ε x₀ ≠ tilt ε z := by
    rw [show x₀ = lineMap p z t₀ from rfl, lineMap_apply_module', map_add, map_smul, map_sub, hp,
      smul_eq_mul]
    intro h0
    have : (t₀ - 1) * (tilt ε z - c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith [ht₀.2]
    · exact hcz (sub_eq_zero.1 h').symm
  obtain ⟨w, hwloc, hw⟩ := hlocal x₀ (Or.inl hx₀seg) hx₀t
  have hwne : det2 w (r - m) ≠ 0 := by
    have hw' : w = z - p := by
      rcases hw with ⟨-, hw⟩ | ⟨hx', -⟩
      · exact hw
      · exact absurd hx₀η (hqray x₀ hx')
    have : det2 w (r - m) = η p - η z := by
      simp only [hw', η, acrossLine_apply, det2, Prod.fst_sub, Prod.snd_sub]
      ring
    rwa [this]
  have hmapsP : ∀ h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsGridMap D ε A M T h' →
      (∀ S ∈ C, h' '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2) → h' p = p →
      MapsTo h' (openRegion P) (openRegion P) := fun h' hg hS hp' =>
    mapsTo_sidesRegion (hg.mapsTo_band hM hA ha hb ha' hb') (fun S h'' => ⟨(hC S h'').1, hS S h''⟩)
      hpK hp' hpC
  have hPK : IsCompact (closedRegion P) := hBK.of_isClosed_subset (isClosed_closedRegion P)
    fun x hx => (mem_closedRegion_sides.1 hx).1
  obtain ⟨h₀, hh₀, hm₀, hr₀, heq₀, hC₀⟩ : ∃ h₀, IsGridMap D ε A M T h₀ ∧ h₀ m = m ∧ h₀ r = r ∧
      EqOn h₀ h (diagramSupport D) ∧
        ∀ S ∈ C, h₀ '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2 := by
    have hcL : c ∈ insert (-A) (insert A T) ∧ d ∈ insert (-A) (insert A T) := by
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
    have hcA : ∀ e ∈ Icc a b, e ∈ Icc (-A) A := fun e he => ⟨ha'.trans he.1, he.2.trans hb'⟩
    -- the image of `m` stays between the ends
    have hlev : ∀ (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), IsGridMap D ε A M T g → ∀ x : ℝ × ℝ, ∀ e,
        e ∈ insert (-A) (insert A T) → tilt ε x = e → x.2 ∈ Icc (-M) M → tilt ε (g x) = e :=
      fun g hg x e he hx hx2 => by
      have := hg.image_level hM hA he ▸
        mem_image_of_mem g ((mem_segment_levelEnds hM).2 ⟨hx, hx2⟩)
      exact ((mem_segment_levelEnds hM).1 this).1
    have hpqimage : h '' segment ℝ p q = segment ℝ p q := by
      have himage := image_segment_eq (f := fun s => h (lineMap p q s))
        (h.continuous.comp lineMap_continuous).continuousOn
        (h.injective.comp (lineMap_injective ℝ hpq)).injOn hpq fun s hs => by
        have hmem : lineMap p q s ∈ segment ℝ p q := by
          rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
        have h1 := hlev h hh _ c hcL.1 (hline p q hp hq _ hmem)
          (Ioo_subset_Icc_self (by
            rcases eq_or_ne s 0 with rfl | h0
            · simpa using hsuppM p hpS
            · have h1 := hsuppM p hpS
              have h2 := hsuppM q hqS
              simp only [lineMap_apply_module', Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
                smul_eq_mul]
              have hs0 := hs.1.lt_of_ne (Ne.symm h0)
              constructor <;> nlinarith [hs.2, h1.1, h1.2, h2.1, h2.2]))
        rw [tilt_apply] at h1 hp hq
        simp only [acrossLine_apply, det2, Prod.fst_sub, Prod.snd_sub]
        linear_combination (p.2 - q.2) * (h1 - hp) + ((h (lineMap p q s)).2 - p.2) * (hq - hp)
      simp only [lineMap_apply_zero, lineMap_apply_one, hhp, hhq] at himage
      refine Eq.trans ?_ himage
      rw [segment_eq_image_lineMap, image_image]
    have hhm : h m ∈ openSegment ℝ p q := mem_openSegment_of_ne_left_right
      (fun h' => hpq (left_mem_openSegment_iff.1 ((h.injective (hhp.trans h')).symm ▸ hmo')))
      (fun h' => hpq (right_mem_openSegment_iff.1 ((h.injective (hhq.trans h')).symm ▸ hmo')))
      (hpqimage ▸ mem_image_of_mem h (openSegment_subset_segment ℝ _ _ hmo'))
    have hCcomp : IsCompact (⋃ S ∈ C, segment ℝ S.1 S.2) :=
      C.finite_toSet.isCompact_biUnion fun S _ => (isSegmentUnion_segment S.1 S.2).isCompact
    obtain ⟨h₁, hh₁, hm₁, heq₁⟩ := exists_eqOn_fix_point hM hA hh hT hcL.1 hmc (hcA c hcIcc.1) hm2
      hCcomp (disjoint_left.2 fun x hx hx' => by
        have hxo := (convex_openSegment p q).segment_subset hhm hmo' hx
        obtain ⟨y, hy, rfl⟩ := hx'
        have hy' : y ∈ openSegment ℝ p q := by
          obtain ⟨y', hy', he⟩ :=
            hpqimage.symm ▸ openSegment_subset_segment ℝ _ _ hxo
          obtain rfl := h.injective he
          exact mem_openSegment_of_ne_left_right
            (fun h' => hpq (left_mem_openSegment_iff.1 ((h'.symm ▸ hhp : h y' = p) ▸ hxo)))
            (fun h' => hpq (right_mem_openSegment_iff.1 ((h'.symm ▸ hhq : h y' = q) ▸ hxo))) hy'
        rcases hy with hy | hy
        · exact (hfreepq y hy').1 hy
        · obtain ⟨S, hS, hyS⟩ := mem_iUnion₂.1 hy
          exact (hfreepq y hy').2 S hS hyS)
    have hC₁ : ∀ S ∈ C, h₁ '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2 := fun S hS =>
      (image_congr fun y hy => heq₁ (Or.inr (mem_iUnion₂.2 ⟨S, hS, hy⟩))).trans (hC S hS).2.2.2.1
    have hp₁ : h₁ p = p := (heq₁ (Or.inl hpS)).trans hhp
    have hmaps₁ : MapsTo h₁ (openRegion P) (openRegion P) :=
      mapsTo_sidesRegion (hh₁.mapsTo_band hM hA ha hb ha' hb')
        (fun S hS => ⟨(hC S hS).1, hC₁ S hS⟩) hpK hp₁ hpC
    -- the image of `r` stays in the gap
    let G : Set (ℝ × ℝ) := {x | tilt ε x = d ∧ x.2 ∈ Ioo (-M) M ∧ ∀ S ∈ C, 0 < sideOf S p x}
    have hrG : r ∈ G := ⟨hrd, hy, hyside⟩
    have hGK : ∀ x ∈ G, x ∈ closedRegion P := fun x hx => mem_closedRegion_sides.2
      ⟨mem_closedRegion_band.2 ⟨hx.1.symm ▸ hcIcc.2, Ioo_subset_Icc_self hx.2.1⟩,
        fun S hS => (hx.2.2 S hS).le⟩
    have hGconv : Convex ℝ G := by
      intro u hu v hv s t hs ht hst
      have hcomb : ∀ (ℓ : (ℝ × ℝ) →ᵃ[ℝ] ℝ), ℓ (s • u + t • v) = s * ℓ u + t * ℓ v := fun ℓ => by
        rw [Convex.combo_affine_apply hst]; rfl
      refine ⟨?_, (convex_Ioo (-M) M) hu.2.1 hv.2.1 hs ht hst, fun S hS => ?_⟩
      · rw [map_add, map_smul, map_smul, hu.1, hv.1, ← add_smul, hst, one_smul]
      · rw [hcomb]
        exact convex_Ioi (0 : ℝ) (hu.2.2 S hS) (hv.2.2 S hS) hs ht hst
    obtain ⟨-, -, -, -, -, hPopen⟩ : IsChord P (m, r) := ⟨hmr, hmK, hmo, hrK, hro, hopen⟩
    have hrr : h₁ r ∈ G := by
      have hin : h₁ r ∈ segment ℝ (levelEnds ε d M).1 (levelEnds ε d M).2 :=
        hh₁.image_level hM hA hcL.2 ▸
          mem_image_of_mem h₁ ((mem_segment_levelEnds hM).2 ⟨hrd, Ioo_subset_Icc_self hy⟩)
      obtain ⟨h1, h2⟩ := (mem_segment_levelEnds hM).1 hin
      have hrim : ∀ e : ℝ, e = -M ∨ e = M → (h₁ r).2 ≠ e := fun e he h' => by
        have hfix : h₁ (h₁ r) = h₁ r := hh₁.fixed _
          (mem_closedRegion_band.2 ⟨h1.symm ▸ hcA d hcIcc.2, h2⟩) fun ho => by
            have h'' := (mem_openRegion_band.1 ho).2
            rw [h'] at h''
            rcases he with rfl | rfl
            exacts [lt_irrefl _ h''.1, lt_irrefl _ h''.2]
        rw [h₁.injective hfix] at h'
        rcases he with rfl | rfl
        exacts [hy.1.ne' h', hy.2.ne h']
      refine ⟨h1, ⟨h2.1.lt_of_ne (hrim _ (Or.inl rfl)).symm, h2.2.lt_of_ne (hrim _ (Or.inr rfl))⟩,
        fun S hS => ?_⟩
      have hcl : h₁ r ∈ closedRegion P := (isClosed_closedRegion P).closure_subset_iff.2
        openRegion_subset_closedRegion (map_mem_closure h₁.continuous
          (mem_closure_openRegion (hPopen hx₀mr) hrK) hmaps₁)
      refine ((mem_closedRegion_sides.1 hcl).2 S hS).lt_of_ne fun h0 => ?_
      have hx0 : acrossLine S.1 S.2 p ≠ 0 := fun h00 => hpC S hS ((hC S hS).1.mem_segment hpK h00)
      rw [sideOf_apply, eq_comm] at h0
      have hmem := (hC S hS).1.mem_segment (mem_closedRegion_sides.1 hcl).1
        ((mul_eq_zero.1 h0).resolve_left hx0)
      rw [← hC₁ S hS] at hmem
      obtain ⟨w, hw, hwe⟩ := hmem
      rw [h₁.injective hwe] at hw
      exact (hyside S hS).ne' (sideOf_eq_zero hw)
    have hGfree : ∀ x ∈ G, x ∉ diagramSupport D := fun x hx hxD => by
      rcases hcover ⟨hxD, (mem_closedRegion_sides.1 (hGK x hx)).1⟩ with (hx' | hx') | hx'
      · obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.1 hx'
        exact (hx.2.2 S hS).ne' (sideOf_eq_zero hxS)
      all_goals
        rw [segment_eq_image_lineMap] at hx'
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx'
        have h1 := hx.1
        rw [lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul] at h1
        first | rw [hp] at h1 | rw [hq] at h1
        rcases hcd with ⟨hc', hd'⟩ | ⟨hc', hd'⟩ <;> nlinarith [hz.1, hz.2]
    obtain ⟨h₂, hh₂, hr₂, heq₂⟩ := exists_eqOn_fix_point hM hA hh₁ hT hcL.2 hrd (hcA d hcIcc.2) hy
      (F := (⋃ S ∈ C, segment ℝ S.1 S.2) ∪ {m}) (hCcomp.union isCompact_singleton)
      (disjoint_left.2 fun x hx hx' => by
        have hxG := hGconv.segment_subset hrr hrG hx
        obtain ⟨y', hy', rfl⟩ := hx'
        rcases hy' with hy' | hy' | rfl
        · refine hGfree y' ?_ hy'
          have hfix : h₁ y' = y' ∨ y' ∉ G := by
            by_cases hyd : tilt ε y' = d
            · rcases Finset.mem_insert.1 hcL.2 with hd | hd
              · exact absurd (hd ▸ hyd) (mem_openRegion_band.1 (hsupp hy')).1.1.ne'
              rcases Finset.mem_insert.1 hd with hd | hd
              · exact absurd (hd ▸ hyd) (mem_openRegion_band.1 (hsupp hy')).1.2.ne
              · exact Or.inl (hh₁.mark d hd y' hy' hyd)
            · exact Or.inr fun h' => hyd h'.1
          rcases hfix with hfix | hfix
          · exact hfix ▸ hxG
          · exfalso
            have hyd : tilt ε y' = d := by
              by_contra hyd
              obtain ⟨y'', hy'', he⟩ := hh₁.image_level hM hA hcL.2 |>.symm ▸
                (mem_segment_levelEnds hM).2 ⟨hxG.1, Ioo_subset_Icc_self hxG.2.1⟩
              exact hyd (h₁.injective he ▸ ((mem_segment_levelEnds hM).1 hy'').1)
            rcases Finset.mem_insert.1 hcL.2 with hd | hd
            · exact absurd (hd ▸ hyd) (mem_openRegion_band.1 (hsupp hy')).1.1.ne'
            rcases Finset.mem_insert.1 hd with hd | hd
            · exact absurd (hd ▸ hyd) (mem_openRegion_band.1 (hsupp hy')).1.2.ne
            · exact hfix (hh₁.mark d hd y' hy' hyd ▸ hxG)
        · obtain ⟨S, hS, hyS⟩ := mem_iUnion₂.1 hy'
          exact (hxG.2.2 S hS).ne' (sideOf_eq_zero (hC₁ S hS ▸ mem_image_of_mem h₁ hyS))
        · exact hcdne (by rw [← hmc, ← hxG.1, hm₁]))
    refine ⟨h₂, hh₂, ?_, hr₂, fun y hy => (heq₂ (Or.inl hy)).trans (heq₁ (Or.inl hy)),
      fun S hS => (image_congr fun y hy => heq₂ (Or.inr (Or.inl
        (mem_iUnion₂.2 ⟨S, hS, hy⟩)))).trans (hC₁ S hS)⟩
    rw [heq₂ (Or.inr (Or.inr rfl)), hm₁]
  have hWimage : h₀ '' W = W := by
    simp only [W, image_union, image_iUnion₂, hh₀.image_gridSet hM hA]
    exact congrArg _ (iUnion₂_congr hC₀)
  have hmove₀ : Moves D (openRegion P) h h₀ := Moves.of_eqOn heq₀
  obtain ⟨h₁, hmove₁, heq₁, hfar₁, hS₁, hmark₁⟩ := exists_cut (D := D) hPK hmr hmK hmo hrK hro
    hopen (h := h₀) (W := W) (u := (-ε, 1)) (u' := (-ε, 1))
    hm₀ hr₀ hh₀.far (isSegmentUnion_gridSet_union ε A M T C)
    (hWimage.symm ▸ isSegmentUnion_gridSet_union ε A M T C) hh₀.adapted.1
    (disjoint_left.2 fun x hx hxW => hWP x hxW (hopen hx)) (Or.inl hmW) (Or.inl hrW) hdockm hdockr
    {x₀} hmeetcut (fun x hx => ⟨w, by rw [Finset.mem_singleton.1 hx]; exact ⟨hwne, hwloc⟩⟩)
    (fun h' he hf => hmapsP h' (hh₀.of_moves hM hA hgap ha' hb' (empty_subset _)
      (Moves.of_eqOn (O := ∅) fun x hx => he (Or.inr hx)) hf
      fun x hx _ => he (hx.imp_left Or.inl)) (fun S hS => (image_congr fun x hx =>
      he (Or.inl (Or.inr (mem_iUnion₂.2 ⟨S, hS, hx⟩)))).trans (hC₀ S hS))
      ((he (Or.inr hpS)).trans ((heq₀ hpS).trans hhp)))
    hh₀.adapted.2
    (fun c' s s' hx h' => (hcross c' s s' hx).2
      ((convex_closedRegion _).segment_subset (mem_closedRegion_sides.1 hmK).1
        (mem_closedRegion_sides.1 hrK).1 h'))
    (fun c' s s' hx => Or.inl (((hcross c' s s' hx).1.and hx.eventually_mem).mono
      fun t ht h' => ht.1 (heq₀ ht.2 ▸ hPB h')))
  have hh₁ : IsGridMap D ε A M T h₁ := hh₀.of_moves hM hA hgap ha' hb' hPB hmove₁ hfar₁
    fun x hx => heq₁ x (hx.imp_left Or.inl)
  have hC₁ : ∀ S ∈ C, h₁ '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2 := fun S hS => by
    refine (image_congr fun x hx => heq₁ x (Or.inl (Or.inr (mem_iUnion₂.2 ⟨S, hS, hx⟩))) ?_).trans
      (hC₀ S hS)
    exact hWP _ (Or.inr (mem_iUnion₂.2 ⟨S, hS, hC₀ S hS ▸ mem_image_of_mem h₀ hx⟩))
  have hend : ∀ u ∈ diagramSupport D, h u = u → u ∉ openRegion P → h₁ u = u :=
    fun u hu hhu huo => by
    have h0 : h₀ u = u := (heq₀ hu).trans hhu
    rw [heq₁ u (Or.inr hu) (by rw [h0]; exact huo), h0]
  have hpo : p ∉ openRegion P := fun h' =>
    hcne.1 (hp ▸ (mem_openRegion_band.1 (hPB h')).1)
  have hqo : q ∉ openRegion P := fun h' =>
    hcne.1 (hq ▸ (mem_openRegion_band.1 (hPB h')).1)
  have hp₁ := hend p hpS hhp hpo
  have hq₁ := hend q hqS hhq hqo
  have hqK' : q ∈ closedRegion P := mem_closedRegion_sides.2
    ⟨hqK, fun S hS => (hside S hS q (Or.inr (left_mem_segment ℝ _ _))).le⟩
  have hpK' : p ∈ closedRegion P := mem_closedRegion_sides.2
    ⟨hpK, fun S hS => (hside S hS p (Or.inl (left_mem_segment ℝ _ _))).le⟩
  have hzP : z ∈ openRegion P := mem_openRegion_sides.2
    ⟨hzO, fun S hS => hside S hS z (Or.inl (right_mem_segment ℝ _ _))⟩
  obtain ⟨h₂, hm₂, hz₂, hp₂, hq₂⟩ := exists_moves_corner (D := D) hPK hh₁.adapted
    (hmapsP h₁ hh₁ hC₁ hp₁) hpK' hpo hqK' hqo hzP ⟨hmr, hmK, hmo, hrK, hro, hopen⟩ hS₁ hx₀mr
    hx₀open (hmark₁ x₀ (Finset.mem_singleton_self _)) hqside hopp hp₁ hq₁ hsub hmeet
    (fun c' s s' hx => by
      refine ((hcross c' s s' hx).1.and hx.eventually_mem).mono fun t ht h' => ?_
      have hout : h₀ (point D (D.overEdge c') t) ∉ openRegion P := fun h'' =>
        ht.1 (hPB (heq₀ ht.2 ▸ h''))
      exact hout (heq₁ _ (Or.inr ht.2) hout ▸ h'))
  refine ⟨h₂, hh₁.of_moves hM hA hgap ha' hb' hPB hm₂.1 ?_ (fun x _ => hm₂.2 x),
    ((hmove₀.trans hmove₁).trans hm₂.1).mono hPB, fun x hx hxo => ?_, fun S hS => ?_, hz₂, hp₂, hq₂⟩
  · exact hm₂.eventually_eq hPK openRegion_subset_closedRegion hh₁.far
  · have hxo' : h₀ x ∉ openRegion P := by rw [heq₀ hx]; exact fun h' => hxo (hPB h')
    have h1 : h₁ x = h x := (heq₁ x (Or.inr hx) hxo').trans (heq₀ hx)
    rw [hm₂.2 x (by rw [h1]; exact fun h' => hxo (hPB h')), h1]
  · refine (image_congr fun x hx => hm₂.2 x fun h' => ?_).trans (hC₁ S hS)
    exact hWP _ (Or.inr (mem_iUnion₂.2 ⟨S, hS, hC₁ S hS ▸ mem_image_of_mem h₁ hx⟩)) h'

/-- A bend whose rays end on one level of its band is put in place, the other pieces in the band
being straightened chords. -/
theorem exists_moves_sameSide (hM : 0 < M) (hA : 0 < A) {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hh : IsGridMap D ε A M T h) (ha : a ∈ insert (-A) (insert A T))
    (hb : b ∈ insert (-A) (insert A T)) (ha' : -A ≤ a) (hb' : b ≤ A)
    (hgap : ∀ t ∈ T, t ∉ Ioo a b) {C : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    (hC : ∀ S ∈ C, IsChord (band ε a b M) S ∧ tilt ε S.1 = a ∧ tilt ε S.2 = b ∧
      h '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2 ∧ segment ℝ S.1 S.2 ⊆ diagramSupport D)
    (hdisj : ∀ S ∈ C, ∀ S' ∈ C, S ≠ S' → Disjoint (segment ℝ S.1 S.2) (segment ℝ S'.1 S'.2))
    {c d : ℝ} (hcd : c = a ∧ d = b ∨ c = b ∧ d = a) {p q z : ℝ × ℝ}
    (hsupp : diagramSupport D ⊆ openRegion (band ε (-A) A M)) (hT : ∀ t ∈ T, t ∈ Ioo (-A) A)
    (hp : tilt ε p = c) (hq : tilt ε q = c) (hz : tilt ε z ∈ Ioo a b) (hpq : p ≠ q)
    (hhp : h p = p) (hhq : h q = q)
    (hsub : segment ℝ p z ∪ segment ℝ q z ⊆ diagramSupport D)
    (hmeet : segment ℝ p z ∩ segment ℝ q z = {z})
    (hoffC : ∀ S ∈ C, Disjoint (segment ℝ p z ∪ segment ℝ q z) (segment ℝ S.1 S.2))
    (hcover : diagramSupport D ∩ closedRegion (band ε a b M) ⊆
      (⋃ S ∈ C, segment ℝ S.1 S.2) ∪ segment ℝ p z ∪ segment ℝ q z)
    (hlocal : ∀ x ∈ segment ℝ p z ∪ segment ℝ q z, tilt ε x ≠ tilt ε z →
      ∃ w, (∀ᶠ y in 𝓝 x, y ∈ diagramSupport D ↔ det2 w (y - x) = 0) ∧
        ((x ∈ segment ℝ p z ∧ w = z - p) ∨ (x ∈ segment ℝ q z ∧ w = z - q)))
    (hcross : ∀ c' s s', CrossesAt D c' s s' →
      (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c') r) ∉ openRegion (band ε a b M)) ∧
        point D (D.overEdge c') s ∉ closedRegion (band ε a b M)) :
    ∃ h', IsGridMap D ε A M T h' ∧ Moves D (openRegion (band ε a b M)) h h' ∧
      (∀ x ∈ diagramSupport D, h x ∉ openRegion (band ε a b M) → h' x = h x) ∧
      (∀ S ∈ C, h' '' segment ℝ S.1 S.2 = segment ℝ S.1 S.2) ∧ h' z = z ∧
      h' '' segment ℝ p z = segment ℝ p z ∧ h' '' segment ℝ q z = segment ℝ q z := by
  classical
  have hab : a < b := hz.1.trans hz.2
  have hsuppM : ∀ x ∈ diagramSupport D, x.2 ∈ Ioo (-M) M :=
    fun x hx => (mem_openRegion_band.1 (hsupp hx)).2
  have hpD := hsub (Or.inl (left_mem_segment ℝ p z))
  have hqD := hsub (Or.inr (left_mem_segment ℝ q z))
  have hcne : c ∉ Ioo a b := by rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hcdne : d - c ≠ 0 := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sub_eq_zero, hab.ne, hab.ne']
  have hcz : tilt ε z - c ≠ 0 := fun h0 => hcne (sub_eq_zero.1 h0 ▸ hz)
  let m : ℝ × ℝ := lineMap p q (1 / 2 : ℝ)
  have hpC : ∀ S ∈ C, p ∉ segment ℝ S.1 S.2 := fun S hS =>
    (hoffC S hS).notMem_of_mem_left (Or.inl (left_mem_segment ℝ _ _))
  obtain ⟨y, hy, hyF, hyside⟩ := exists_gap hab hcd hM
    (fun S hS => ⟨(hC S hS).1, (hC S hS).2.1, (hC S hS).2.2.1,
      hsuppM _ ((hC S hS).2.2.2.2 (left_mem_segment ℝ _ _)),
      hsuppM _ ((hC S hS).2.2.2.2 (right_mem_segment ℝ _ _))⟩)
    hdisj hp hpC (Ioo_subset_Icc_self (hsuppM p hpD))
    (finite_singleton (m.2 + (d - c) * (z.2 - m.2) / (tilt ε z - c)))
  let η := acrossLine m (d - ε * y, y)
  have hm2 : m.2 = (p.2 + q.2) / 2 := by
    simp only [m, lineMap_apply_module', Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    ring
  have hηform : ∀ x, η x = (d - c) * (x.2 - m.2) - (y - m.2) * (tilt ε x - c) := fun x => by
    have hm1 : m.1 = c - ε * m.2 := by
      rw [tilt_apply] at hp hq
      simp only [m, lineMap_apply_module', Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add,
        Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      linarith
    simp only [η, acrossLine_apply, det2, Prod.fst_sub, Prod.snd_sub, tilt_apply, hm1]
    ring
  have hne : p.2 - q.2 ≠ 0 := fun h0 => hpq (by
    rw [tilt_apply] at hp hq
    have h2 : p.2 = q.2 := sub_eq_zero.1 h0
    exact Prod.ext (by rw [h2] at hp; linarith) h2)
  have hηp : η p = (d - c) * (p.2 - q.2) / 2 := by rw [hηform, hp, hm2]; ring
  have hηq : η q = -((d - c) * (p.2 - q.2) / 2) := by rw [hηform, hq, hm2]; ring
  have hηz : η z ≠ 0 := fun h0 => hyF (by
    rw [hηform] at h0
    rw [mem_singleton_iff]
    field_simp
    linarith)
  by_cases hopp : η p * η z < 0
  · exact exists_moves_sameSide_of_cut hM hA hh ha hb ha' hb' hgap hC hcd hsupp hT hp hq hz
      hpq hhp hhq hsub hmeet hoffC hcover hlocal hcross y hy hyside hopp
  have hswap : lineMap q p (1 / 2 : ℝ) = m := by
    simp only [m, lineMap_apply_module']
    module
  have hopp' : acrossLine (lineMap q p (1 / 2 : ℝ)) (d - ε * y, y) q *
      acrossLine (lineMap q p (1 / 2 : ℝ)) (d - ε * y, y) z < 0 := by
    rw [hswap]
    show η q * η z < 0
    have h0 : η p * η z ≠ 0 := mul_ne_zero (by
      rw [hηp]; exact div_ne_zero (mul_ne_zero hcdne hne) two_ne_zero) hηz
    rw [show η q = -η p by rw [hηp, hηq], neg_mul]
    linarith [(not_lt.1 hopp).lt_of_ne' h0]
  obtain ⟨h', h1, h2, h3, h4, h5, h6, h7⟩ := exists_moves_sameSide_of_cut hM hA hh ha hb ha' hb'
    hgap hC hcd hsupp hT (p := q) (q := p) hq hp hz hpq.symm hhq hhp
    (union_comm (segment ℝ p z) _ ▸ hsub) (inter_comm (segment ℝ p z) _ ▸ hmeet)
    (fun S hS => union_comm (segment ℝ p z) _ ▸ hoffC S hS)
    (fun x hx => by
      rcases hcover hx with (hx' | hx') | hx'
      exacts [Or.inl (Or.inl hx'), Or.inr hx', Or.inl (Or.inr hx')])
    (fun x hx hne' => by
      obtain ⟨w, hw, hw'⟩ := hlocal x (union_comm _ _ ▸ hx) hne'
      exact ⟨w, hw, hw'.symm⟩)
    hcross y hy (fun S hS => by
      have hpos := (hC S hS).1.sideOf_pos
        ((convex_segment p z).isPreconnected.union z (right_mem_segment ℝ _ _)
          (right_mem_segment ℝ _ _) (convex_segment q z).isPreconnected)
        (fun x hx => by
          have hK : ∀ u, tilt ε u = c → u ∈ diagramSupport D → u ∈ closedRegion (band ε a b M) :=
            fun u hu huD => mem_closedRegion_band.2 ⟨by
              rw [hu]; rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hab.le],
              Ioo_subset_Icc_self (hsuppM u huD)⟩
          have hzK : z ∈ closedRegion (band ε a b M) := mem_closedRegion_band.2
            ⟨Ioo_subset_Icc_self hz, Ioo_subset_Icc_self (hsuppM z (hsub (Or.inl
              (right_mem_segment ℝ _ _))))⟩
          rcases hx with hx | hx
          · exact (convex_closedRegion _).segment_subset (hK p hp hpD) hzK hx
          · exact (convex_closedRegion _).segment_subset (hK q hq hqD) hzK hx)
        (hoffC S hS) (Or.inl (left_mem_segment ℝ p z)) (Or.inr (left_mem_segment ℝ q z))
      have h8 := hyside S hS
      rw [sideOf_apply] at hpos h8 ⊢
      refine pos_of_mul_pos_right (a := acrossLine S.1 S.2 p * acrossLine S.1 S.2 p) ?_
        (mul_self_nonneg _)
      linarith [mul_pos hpos h8]) hopp'
  exact ⟨h', h1, h2, h3, h4, h5, h7, h6⟩

end FloerLinks.SameLink
