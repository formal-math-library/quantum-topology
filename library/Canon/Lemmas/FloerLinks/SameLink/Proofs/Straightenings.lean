/-
Straightenings exist.
-/
import Canon.Lemmas.FloerLinks.SameLink.Levels
import Canon.Lemmas.FloerLinks.SameLink.Pin
import Canon.Lemmas.FloerLinks.SameLink.Strips

/-!
# Straightenings exist

The homeomorphism is made the identity far out, a grid of levels is put in place, one level
between any two special points, and every band is straightened.

## Main results

* `FloerLinks.SameLink.hasStraightenings`: straightenings exist.

This file contains proofs only.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

/-- The lower level of the band of a special level. -/
theorem exists_band_below {V : Finset ℝ} {A δ v : ℝ} (hv : v ∈ V) (hδ : 0 < δ)
    (hsep : ∀ u ∈ V, ∀ w ∈ V, u < w → u + δ ≤ w) (hA : ∀ u ∈ V, -A < u) :
    ∃ a ∈ insert (-A) (V.image (· + δ / 2)), -A ≤ a ∧ a < v ∧
      (∀ u ∈ V, u < v → u + δ / 2 ≤ a) ∧ (∀ u ∈ V, v ≤ u → a < u) ∧
      (a = -A ∨ ∃ u ∈ V, u < v ∧ a = u + δ / 2) := by
  rcases ((V.filter (· < v))).eq_empty_or_nonempty with hne | hne
  · refine ⟨-A, Finset.mem_insert_self _ _, le_rfl, hA v hv, fun u hu huv => ?_,
      fun u hu _ => hA u hu, Or.inl rfl⟩
    exact absurd (Finset.mem_filter.2 ⟨hu, huv⟩ : u ∈ V.filter (· < v)) (by simp [hne])
  · obtain ⟨u, hu, hmax⟩ := (V.filter (· < v)).exists_max_image _root_.id hne
    rw [Finset.mem_filter] at hu
    have h1 := hsep u hu.1 v hv hu.2
    refine ⟨u + δ / 2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu.1),
      by linarith [hA u hu.1], by linarith, fun w hw hwv => ?_, fun w _ hvw => by linarith,
      Or.inr ⟨u, hu.1, hu.2, rfl⟩⟩
    have : w ≤ u := hmax w (Finset.mem_filter.2 ⟨hw, hwv⟩)
    linarith

/-- Straightenings exist. -/
theorem hasStraightenings : HasStraightenings := by
  classical
  intro D D' g σ hψ himage hmatch
  obtain ⟨ε, hinj⟩ := exists_tilt (specialPoints D)
  have hDK := (isSegmentUnion_diagramSupport D).isCompact
  obtain ⟨g₀, hg₀, hfar₀⟩ := exists_homeomorph_eqOn_eventually_id g hψ hDK
  -- the frame
  obtain ⟨K, hK, hKfix⟩ := Filter.hasBasis_cocompact.eventually_iff.1 hfar₀
  obtain ⟨R, hR⟩ := (hK.union hDK).isBounded.subset_closedBall 0
  let M : ℝ := max R 0 + 1
  let A : ℝ := (1 + |ε|) * M + 1
  have hM : 0 < M := by positivity
  have hA : 0 < A := by positivity
  have hnorm : ∀ x : ℝ × ℝ, |tilt ε x| ≤ (1 + |ε|) * ‖x‖ ∧ |x.2| ≤ ‖x‖ := fun x => by
    refine ⟨?_, norm_snd_le x⟩
    rw [tilt_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, one_mul]
    exact add_le_add (norm_fst_le x) (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg ε))
  have hsupp : diagramSupport D ⊆ openRegion (band ε (-A) A M) := fun x hx => by
    have hxR : ‖x‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.1 (hR (Or.inr hx))).trans (le_max_left _ _)
    obtain ⟨h1, h2⟩ := hnorm x
    have h3 : (1 + |ε|) * ‖x‖ ≤ (1 + |ε|) * max R 0 :=
      mul_le_mul_of_nonneg_left hxR (by positivity)
    rw [abs_le] at h1 h2
    refine mem_openRegion_band.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [A, M] <;>
      nlinarith [abs_nonneg ε]
  have hfix₀ : ∀ x ∈ closedRegion (band ε (-A) A M), x ∉ openRegion (band ε (-A) A M) →
      g₀ x = x := fun x hx hxo => by
    refine hKfix fun hxK => ?_
    have hxR : ‖x‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.1 (hR (Or.inl hxK))).trans (le_max_left _ _)
    obtain ⟨h1, h2⟩ := hnorm x
    have h3 : (1 + |ε|) * ‖x‖ ≤ (1 + |ε|) * max R 0 :=
      mul_le_mul_of_nonneg_left hxR (by positivity)
    rw [abs_le] at h1 h2
    refine hxo (mem_openRegion_band.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩) <;> simp only [A, M] <;>
      nlinarith [abs_nonneg ε]
  -- the levels
  let V := (specialPoints D).image (tilt ε)
  let δ := (insert (1 : ℝ) (((V ×ˢ V).filter fun p => p.1 < p.2).image fun p => p.2 - p.1)).min'
    (Finset.insert_nonempty _ _)
  have hδ : 0 < δ := by
    refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      exact sub_pos.2 (Finset.mem_filter.1 hp).2
  have hδ1 : δ ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hsep : ∀ u ∈ V, ∀ w ∈ V, u < w → u + δ ≤ w := fun u hu w hw huw => by
    have : δ ≤ w - u := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(u, w), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hw⟩, huw⟩, rfl⟩))
    linarith
  have hspecial : ∀ x ∈ specialPoints D, x ∈ diagramSupport D := fun x hx => by
    rcases mem_specialPoints.1 hx with ⟨e, rfl⟩ | ⟨c, rfl⟩
    · exact mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩
    · exact mem_iUnion.2
        ⟨D.overEdge c, mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c), rfl⟩⟩
  have hVA : ∀ u ∈ V, -A < u ∧ u + δ / 2 < A := fun u hu => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨h1, -⟩ := hnorm x
    have hxR : ‖x‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.1 (hR (Or.inr (hspecial x hx)))).trans (le_max_left _ _)
    have h3 : (1 + |ε|) * ‖x‖ ≤ (1 + |ε|) * max R 0 :=
      mul_le_mul_of_nonneg_left hxR (by positivity)
    rw [abs_le] at h1
    simp only [A, M]
    constructor <;> nlinarith [abs_nonneg ε]
  let T := V.image (· + δ / 2)
  have hT : ∀ t ∈ T, t ∈ Ioo (-A) A ∧ ∀ z ∈ specialPoints D, tilt ε z ≠ t := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨⟨by linarith [(hVA u hu).1], (hVA u hu).2⟩, fun z hz hzt => ?_⟩
    have := hsep u hu _ (Finset.mem_image_of_mem _ hz) (by rw [hzt]; linarith)
    linarith
  -- the start
  have hmove₀ : Moves D (openRegion (band ε (-A) A M)) g g₀ := Moves.of_eqOn hg₀
  have hadg : IsAdapted D g := by
    refine ⟨himage.symm ▸ isSegmentUnion_diagramSupport D', fun c s s' hx => ?_⟩
    obtain ⟨t, t', -, -, hu⟩ := hmatch.exists_isOverDirection hx
    exact ⟨_, hu⟩
  obtain ⟨h₁, hm₁, -, hfix₁, hfar₁, hlev₁⟩ :=
    exists_moves_lines hM hA hinj hsupp T hT (hmove₀.isAdapted hadg) hfar₀ hfix₀
  have hh₁ : IsGridMap D ε A M T h₁ := ⟨hm₁.isAdapted (hmove₀.isAdapted hadg), hfar₁, hfix₁,
    fun t ht => (hlev₁ t ht).1, fun t ht => (hlev₁ t ht).2⟩
  -- the bands, one after the other
  choose! below hbelow using fun v (hv : v ∈ V) =>
    exists_band_below hv hδ hsep fun u hu => (hVA u hu).1
  have hdone : ∀ W ⊆ V, ∃ h, IsGridMap D ε A M T h ∧
      Moves D (openRegion (band ε (-A) A M)) h₁ h ∧ ∀ x ∈ specialPoints D,
      tilt ε x ∈ W → h x = x ∧ ∀ e, h '' (segment ℝ (D.tail e) (D.head e) ∩
        {y | tilt ε y ∈ Icc (below (tilt ε x)) (tilt ε x + δ / 2)}) =
        segment ℝ (D.tail e) (D.head e) ∩
        {y | tilt ε y ∈ Icc (below (tilt ε x)) (tilt ε x + δ / 2)} := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ => ⟨h₁, hh₁, Moves.of_eqOn fun _ _ => rfl, by simp⟩
    | insert v W hvW ih =>
      intro hsub
      obtain ⟨h, hh, hmh, hW⟩ := ih fun u hu => hsub (Finset.mem_insert_of_mem hu)
      have hv := hsub (Finset.mem_insert_self v W)
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨haT, ha', hav, hbel, habove, -⟩ := hbelow _ hv
      have haT' : below (tilt ε z) ∈ insert (-A) (insert A T) := by
        rcases Finset.mem_insert.1 haT with h' | h'
        · exact h' ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')
      have hgap : ∀ t ∈ T, t ∉ Ioo (below (tilt ε z)) (tilt ε z + δ / 2) := fun t ht htI => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
        rcases lt_trichotomy u (tilt ε z) with hlt | heq | hgt
        · linarith [hbel u hu hlt, htI.1]
        · rw [heq] at htI; exact lt_irrefl _ htI.2
        · linarith [hsep _ hv u hu hgt, htI.2]
      have honly : ∀ x ∈ specialPoints D,
          tilt ε x ∈ Icc (below (tilt ε z)) (tilt ε z + δ / 2) → x = z := fun x hx hxI => by
        have hxV : tilt ε x ∈ V := Finset.mem_image_of_mem _ hx
        rcases lt_trichotomy (tilt ε x) (tilt ε z) with hlt | heq | hgt
        · linarith [hbel _ hxV hlt, hxI.1]
        · exact hinj hx hz heq
        · linarith [hsep _ hv _ hxV hgt, hxI.2]
      obtain ⟨h', hh', hm', heq', hz', hpieces⟩ := exists_moves_strip hM hA hinj hsupp
        (fun t ht => (hT t ht).1) hh haT'
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))) ha'
        (hVA _ hv).2.le hgap hz ⟨hav, by linarith⟩ honly
      refine ⟨h', hh', hmh.trans (hm'.mono fun x hx => mem_openRegion_band.2
        ⟨Ioo_subset_Ioo ha' (hVA _ hv).2.le (mem_openRegion_band.1 hx).1,
          (mem_openRegion_band.1 hx).2⟩), fun x hx hxW => ?_⟩
      rcases Finset.mem_insert.1 hxW with hxv | hxW'
      · obtain rfl := hinj hx hz hxv
        exact ⟨hz', hpieces⟩
      obtain ⟨hfixx, hpx⟩ := hW x hx hxW'
      have hxV := hsub hxW
      have hne : tilt ε x ≠ tilt ε z := fun h'' => hvW (h'' ▸ hxW')
      have hkeep : ∀ y ∈ diagramSupport D,
          tilt ε y ∈ Icc (below (tilt ε x)) (tilt ε x + δ / 2) → h' y = h y := by
        intro y hy hyI
        refine heq' y hy fun hin => ?_
        have hyz := (mem_openRegion_band.1 (hh.mem_band_of_apply_mem hM hA haT'
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)))
          ha' (hVA _ hv).2.le hin)).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hbel _ hxV hlt, hyz.1, hyI.2]
        · linarith [(hbelow _ hxV).2.2.2.1 _ hv hgt, hyz.2, hyI.1]
      refine ⟨(hkeep x (hspecial x hx) ⟨(hbelow _ hxV).2.2.1.le, by linarith⟩).trans hfixx,
        fun e => ?_⟩
      exact (image_congr fun y hy => hkeep y (mem_iUnion.2 ⟨e, hy.1⟩) hy.2).trans (hpx e)
  obtain ⟨h, -, hmh, hall⟩ := hdone V Subset.rfl
  have hcover : ∀ e, ∀ y ∈ segment ℝ (D.tail e) (D.head e), ∃ x ∈ specialPoints D,
      tilt ε y ∈ Icc (below (tilt ε x)) (tilt ε x + δ / 2) := by
    intro e y hy
    obtain ⟨s, hs, rfl⟩ := mem_segment_iff.1 hy
    have ht := (Finset.mem_image_of_mem (tilt ε) (tail_mem_specialPoints e) : _ ∈ V)
    have hh' := (Finset.mem_image_of_mem (tilt ε) (head_mem_specialPoints e) : _ ∈ V)
    have hne : (V.filter fun v => tilt ε (point D e s) ≤ v + δ / 2).Nonempty := by
      rw [tilt_point]
      rcases le_total (tilt ε (D.tail e)) (tilt ε (D.head e)) with hle | hle
      · exact ⟨_, Finset.mem_filter.2 ⟨hh', by nlinarith [hs.2]⟩⟩
      · exact ⟨_, Finset.mem_filter.2 ⟨ht, by nlinarith [hs.1]⟩⟩
    obtain ⟨w, hw, hwmin⟩ := (V.filter fun v => tilt ε (point D e s) ≤ v + δ / 2).exists_min_image
      _root_.id hne
    rw [Finset.mem_filter] at hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw.1
    refine ⟨x, hx, ?_, hw.2⟩
    obtain ⟨-, -, -, -, -, hcase⟩ := hbelow _ hw.1
    rcases hcase with hA' | ⟨u, hu, hux, hA'⟩
    · rw [hA']
      have := mem_openRegion_band.1 (hsupp (mem_iUnion.2 ⟨e, hy⟩))
      exact this.1.1.le
    · rw [hA']
      by_contra hlt
      exact hux.not_ge (hwmin u (Finset.mem_filter.2 ⟨hu, (not_le.1 hlt).le⟩))
  obtain ⟨l, hl, hstraight, -, heq⟩ := (hmove₀.trans hm₁).trans hmh
  refine ⟨l, hl, fun j c' s s' hx' => ?_, fun e => ⟨?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c'
    obtain ⟨t, t', ht, hpt, hu⟩ := hmatch.exists_isOverDirection (point_overParam c)
    obtain ⟨rfl, -⟩ := eq_params_of_crossesAt hx'
    obtain ⟨rfl, -⟩ := eq_params_of_crossesAt ht
    have := hstraight c _ _ (point_overParam c) _ hu j
    rw [hpt] at this
    exact this.of_direction
  · refine Eq.trans ?_ (hall _ (tail_mem_specialPoints e) (Finset.mem_image_of_mem _
      (tail_mem_specialPoints e))).1
    exact (heq (mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩)).symm
  · have himg : (motion l ∘ g) '' segment ℝ (D.tail e) (D.head e) =
        h '' segment ℝ (D.tail e) (D.head e) :=
      image_congr fun y hy => (heq (mem_iUnion.2 ⟨e, hy⟩)).symm
    rw [himg]
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) fun y hy => ?_
    · obtain ⟨x, hx, hxI⟩ := hcover e y hy
      have hmem := mem_image_of_mem h (show y ∈ segment ℝ (D.tail e) (D.head e) ∩
        {y | tilt ε y ∈ Icc (below (tilt ε x)) (tilt ε x + δ / 2)} from ⟨hy, hxI⟩)
      rw [(hall x hx (Finset.mem_image_of_mem _ hx)).2 e] at hmem
      exact hmem.1
    · obtain ⟨x, hx, hxI⟩ := hcover e y hy
      have hmem : y ∈ segment ℝ (D.tail e) (D.head e) ∩
          {y | tilt ε y ∈ Icc (below (tilt ε x)) (tilt ε x + δ / 2)} := ⟨hy, hxI⟩
      rw [← (hall x hx (Finset.mem_image_of_mem _ hx)).2 e] at hmem
      exact image_mono inter_subset_left hmem

end FloerLinks.SameLink
