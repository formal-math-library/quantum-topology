/-
The squares that a sided finger leaves of the regions without basepoints which it crosses.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.SidedFingerCorners

/-!
# Squares beside a sided finger

A sided finger cuts a square without basepoint into a square above it, a part of itself and a
square below it, and it leaves a square of a last bigon.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_below`: the part below is a square.
* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_above`: so is the part above.
* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_beyond`: so is what is left of the bigon.
-/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP.IsSidedFinger

open _root_.FloerAnalysis _root_.FloerAnalysis.BP _root_.FloerAnalysis.BP.IsSidedFinger
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k}
  (h : IsSidedFinger D R φ C j)

include h in
/-- A point of the rectangle above the line in the closure of a set of the surface lies in every
closed set of the plane that holds the points of that set read there. -/
theorem mem_of_mem_closure {T : Set D.Surface} {F : Set ℂ} (hF : IsClosed F) {v : ℂ}
    (hv : v ∈ Ioo (-(11 / 5) : ℝ) 3 ×ℂ Ioo (-4 : ℝ) 3) (hcl : φ v ∈ closure T)
    (hsub : ∀ u ∈ Ioo (-(11 / 5) : ℝ) 3 ×ℂ Ioo (-4 : ℝ) 3, φ u ∈ T → u ∈ F) : v ∈ F := by
  by_contra hvF
  set W := Ioo (-(11 / 5) : ℝ) 3 ×ℂ Ioo (-4 : ℝ) 3
  have hW : W ⊆ sidedBox := fun u hu => ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, huT⟩ := mem_closure_iff.1 hcl _
    (h.isDisc.isOpen_image ((isOpen_Ioo.reProdIm isOpen_Ioo).sdiff hF)
      (sdiff_subset.trans hW)) (mem_image_of_mem φ ⟨hv, hvF⟩)
  exact hu.2 (hsub u hu.1 huT)

variable {c c' : ℝ}

include h in
/-- The strip below the finger is an open disc. -/
theorem nonempty_homeomorph_below (hc : c ∈ C) (hc' : c' ∈ C) (hlt : c < c') :
    Nonempty ((φ '' belowCell c c' : Set D.Surface) ≃ₜ ball (0 : ℂ) 1) := by
  have h1 := h.lt c hc
  have h2 := h.lt_three_halves c' hc'
  set g : ℂ → ℂ := fun z => ⟨z.re, -4 + z.im * (4 - arcHeight z.re)⟩ with hg_def
  set K := Icc c c' ×ℂ Icc (0 : ℝ) 1
  set s := Ioo c c' ×ℂ Ioo (0 : ℝ) 1
  have hpos : ∀ x, 0 < 4 - arcHeight x := fun x => by linarith [arcHeight_le_one x]
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hgc : Continuous g := hmk.comp (Complex.continuous_re.prodMk (by
    have := continuous_arcHeight
    fun_prop))
  have hgK : MapsTo g K sidedBox := fun z hz => by
    refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_, ?_⟩ <;>
      · simp only [hg_def]
        nlinarith [hz.2.1, hz.2.2, hpos z.re, show 0 ≤ arcHeight z.re from Real.sqrt_nonneg _]
  have hgi : InjOn g K := fun z _ w _ e => by
    have e1 : z.re = w.re := by simpa [hg_def] using congrArg Complex.re e
    refine Complex.ext e1 ?_
    have e2 : -4 + z.im * (4 - arcHeight z.re) = -4 + w.im * (4 - arcHeight w.re) := by
      simpa only [hg_def] using congrArg Complex.im e
    rw [← e1] at e2
    exact mul_right_cancel₀ (hpos z.re).ne' (by linarith)
  have himage : g '' s = belowCell c c' := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨hw.1, ?_, ?_⟩ <;> simp only [hg_def] <;> nlinarith [hw.2.1, hw.2.2, hpos w.re]
    · rintro ⟨hre, him⟩
      refine ⟨⟨z.re, (z.im + 4) / (4 - arcHeight z.re)⟩, ⟨hre, div_pos (by linarith [him.1])
        (hpos _), (div_lt_one (hpos _)).2 (by linarith [him.2])⟩, Complex.ext rfl ?_⟩
      simp only [hg_def, div_mul_cancel₀ _ (hpos z.re).ne']
      ring
  obtain ⟨e₁⟩ := nonempty_homeomorph_image (e := φ ∘ g) (s := s)
    (isCompact_Icc.reProdIm isCompact_Icc)
    (h.isDisc.contMDiffOn.continuousOn.comp hgc.continuousOn hgK) (h.isDisc.injOn.comp hgi hgK)
    (fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hs : Convex ℝ s := ((convex_Ioo c c').linear_preimage Complex.reLm).inter
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hso : IsOpen s := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨e₂, he₂, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs
    (by rw [hso.interior_eq]; exact ⟨⟨(c + c') / 2, 1 / 2⟩, ⟨by linarith, by linarith⟩,
      by norm_num, by norm_num⟩)
    ((isCompact_Icc.reProdIm isCompact_Icc).isBounded.subset fun z hz =>
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
  rw [hso.interior_eq] at he₂
  refine ⟨((Homeomorph.setCongr ?_).trans e₁).trans
    ((e₂.image s).trans (Homeomorph.setCongr he₂))⟩
  rw [← himage, image_comp]

include h in
/-- The corners of the part below the finger: four, of which two are on the new circles. -/
theorem encard_corners_below (hc : c ∈ C) (hc' : c' ∈ C) (hlt : c < c')
    (hgap : ∀ y ∈ C, y ∉ Ioo c c')
    {cc : (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∩
      circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper : Set D.Surface) →
      OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hcc : ∀ p, IsCrossingChart univ
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper) p.1 (cc p)) :
    {d : (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∩
      circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper : Set D.Surface) × ZMod 4 |
        cornerSet (cc d.1) d.2 ⊆ φ '' belowCell c c'}.encard = 4 ∧
      (h.isStraightFinger.isFingerDisc.pairData.newCorners cc (φ '' belowCell c c')).encard =
        2 := by
  classical
  have h1 := h.lt c hc
  have h2 := h.lt_three_halves c' hc'
  obtain ⟨z₀, hz₀⟩ := (belowCell_spec hlt).2.2
  have hT : ∃ y, φ '' belowCell c c' = connectedComponentIn (offFinger h) y :=
    ⟨φ z₀, (h.component_below hc hc' hgap hz₀).symm⟩
  have hsub : belowCell c c' ⊆ sidedBox := fun w hw =>
    ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2.1],
      by linarith [hw.2.2, show 0 ≤ arcHeight w.re from Real.sqrt_nonneg _]⟩
  have hmemT : ∀ {u : ℂ}, u ∈ sidedBox →
      (φ u ∈ φ '' belowCell c c' ↔ u ∈ belowCell c c') :=
    fun hu => h.isDisc.injOn.mem_image_iff hsub hu
  have hside : ∀ {r : ℝ}, r = c ∨ r = c' → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ t in 𝓝 r, t ∈ Ioo c c' ↔ 0 < σ * (t - r) := fun {r} hr => by
    rcases hr with rfl | rfl
    · refine ⟨1, Or.inl rfl, (eventually_lt_nhds hlt).mono fun t ht => ?_⟩
      simp only [mem_Ioo, one_mul, sub_pos]
      exact and_iff_left ht
    · refine ⟨-1, Or.inr rfl, (eventually_gt_nhds hlt).mono fun t ht => ?_⟩
      simp only [mem_Ioo, neg_one_mul, neg_sub, sub_pos]
      exact and_iff_right ht
  have hline : ∀ {r : ℝ}, r = c ∨ r = c' → ∀ k, IsCrossingChart univ
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper) (φ ⟨r, -4⟩) k →
      {i : ZMod 4 | cornerSet k i ⊆ φ '' belowCell c c'}.encard = 1 := by
    intro r hr k hk
    obtain ⟨σ, hσ, hev⟩ := hside hr
    have hrC : r ∈ C := by rcases hr with rfl | rfl <;> assumption
    have hbox : (⟨r, -4⟩ : ℂ) ∈ sidedBox :=
      ⟨⟨by linarith [h.lt r hrC], by linarith [h.lt_three_halves r hrC]⟩, by norm_num, by norm_num⟩
    refine h.encard_quarters_line hrC rfl hσ hT ?_ hk
    filter_upwards [(Complex.continuous_re.tendsto (⟨r, -4⟩ : ℂ)).eventually hev,
      h.isDisc.isOpen.mem_nhds hbox, (Complex.continuous_im.tendsto (⟨r, -4⟩ : ℂ)).eventually
        (Iio_mem_nhds (show (-4 : ℝ) < -2 by norm_num))] with u hu hub him
    rw [hmemT hub]
    simp only [belowCell, mem_ofPred_eq, hu]
    exact ⟨fun hh => ⟨by linarith [hh.2.1], hh.1⟩, fun hh => ⟨hh.2, by linarith [hh.1],
      by linarith [arcHeight_le_one u.re, show u.im < -2 from him]⟩⟩
  have harc : ∀ {r : ℝ}, r = c ∨ r = c' → ∀ k, IsCrossingChart univ
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper)
        (φ ⟨r, -arcHeight r⟩) k →
      {i : ZMod 4 | cornerSet k i ⊆ φ '' belowCell c c'}.encard = 1 := by
    intro r hr k hk
    obtain ⟨σ, hσ, hev⟩ := hside hr
    have hrC : r ∈ C := by rcases hr with rfl | rfl <;> assumption
    have hpos := (arcHeight_pos (h.lt r hrC) (h.lt_three_halves r hrC)).1
    have habs : |(⟨r, -arcHeight r⟩ : ℂ).im| = arcHeight r := by simp [abs_of_pos hpos]
    refine h.encard_quarters_arc (v := ⟨r, -arcHeight r⟩) hrC habs hσ hT ?_ hk
    filter_upwards [(Complex.continuous_re.tendsto (⟨r, -arcHeight r⟩ : ℂ)).eventually hev,
      h.isDisc.isOpen.mem_nhds (h.mem_newCrossing (v := ⟨r, -arcHeight r⟩) hrC habs).2.2,
      (Complex.continuous_im.tendsto (⟨r, -arcHeight r⟩ : ℂ)).eventually
        (Ioo_mem_nhds (show -4 < -arcHeight r by linarith [arcHeight_le_one r])
          (show -arcHeight r < 0 by linarith))] with u hu hub him
    rw [hmemT hub]
    have hy := arcHeight_lt_iff (x := u.re) (y := -u.im) (by linarith [him.2])
    rw [neg_sq] at hy
    simp only [belowCell, mem_ofPred_eq, hu, ← hy]
    exact ⟨fun hh => ⟨by linarith [hh.2.2], hh.1⟩,
      fun hh => ⟨hh.2, him.1, by linarith [hh.1]⟩⟩
  have hboxr : ∀ {r y : ℝ}, r = c ∨ r = c' → y = -arcHeight r ∨ y = -4 →
      (⟨r, y⟩ : ℂ) ∈ sidedBox := fun {r y} hr hy => by
    have hr' : c ≤ r ∧ r ≤ c' := by
      rcases hr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    refine ⟨⟨by linarith [hr'.1], by linarith [hr'.2]⟩, ?_⟩
    rcases hy with rfl | rfl <;> constructor <;>
      linarith [arcHeight_le_one r, show 0 ≤ arcHeight r from Real.sqrt_nonneg _]
  set new : Finset ℂ := {⟨c, -arcHeight c⟩, ⟨c', -arcHeight c'⟩}
  set old : Finset ℂ := {⟨c, -4⟩, ⟨c', -4⟩}
  have hinbox : ↑(new ∪ old) ⊆ sidedBox := by
    intro v hv
    simp only [new, old, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_union,
      mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with (rfl | rfl) | (rfl | rfl)
    exacts [hboxr (Or.inl rfl) (Or.inl rfl), hboxr (Or.inr rfl) (Or.inl rfl),
      hboxr (Or.inl rfl) (Or.inr rfl), hboxr (Or.inr rfl) (Or.inr rfl)]
  have hne : ∀ x y : ℝ, (⟨c, x⟩ : ℂ) ≠ ⟨c', y⟩ := fun x y e =>
    hlt.ne (congrArg Complex.re e)
  have hcard : new.card = 2 ∧ (new ∪ old).card = 4 := by
    refine ⟨Finset.card_pair (hne _ _), ?_⟩
    rw [Finset.card_union_of_disjoint, Finset.card_pair (hne _ _), Finset.card_pair (hne _ _)]
    simp only [new, old, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff]
    constructor <;> rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;>
      linarith [arcHeight_le_one c, arcHeight_le_one c']
  have hcard' : ∀ S : Finset ℂ, S ⊆ new ∪ old → (S.image φ).card = S.card := fun S hS =>
    Finset.card_image_of_injOn (h.isDisc.injOn.mono fun v hv => hinbox (hS hv))
  have hX : ∀ {v : ℂ}, v.re ∈ C → v ∈ sidedBox → v.im = -4 →
      φ v ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∩
        circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper := fun {v} hv hb hi =>
    ⟨(h.mem_addPair_circles_iff hb).1.2 (Or.inr hv),
      (h.mem_addPair_circles_iff hb).2.2 (Or.inr (h.line ⟨_, hv⟩ v hb hi))⟩
  have habs : ∀ r : ℝ, |(⟨r, -arcHeight r⟩ : ℂ).im| = arcHeight r := fun r => by
    rw [show (⟨r, -arcHeight r⟩ : ℂ).im = -arcHeight r from rfl, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ arcHeight r from Real.sqrt_nonneg _)]
  -- the crossings in the closure
  have honly : ∀ p ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∩
      circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper,
      p ∈ closure (φ '' belowCell c c') → ∃ v ∈ new ∪ old, φ v = p := by
    set K := Icc c c' ×ℂ Icc (-4 : ℝ) 0 ∩ {z | z.im ≤ -arcHeight z.re} with hKdef
    have hKbox : K ⊆ sidedBox := fun z hz =>
      ⟨⟨by linarith [hz.1.1.1], by linarith [hz.1.1.2]⟩, by linarith [hz.1.2.1],
        by linarith [hz.1.2.2]⟩
    have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).inter_right
      (isClosed_le Complex.continuous_im (continuous_arcHeight.comp Complex.continuous_re).neg)
    intro p hp hcl
    obtain ⟨v, hv, rfl⟩ := closure_minimal (image_mono (show belowCell c c' ⊆ K from fun w hw =>
      ⟨⟨Ioo_subset_Icc_self hw.1, hw.2.1.le,
        by linarith [hw.2.2, show 0 ≤ arcHeight w.re from Real.sqrt_nonneg _]⟩, hw.2.2.le⟩))
      (hK.image_of_continuousOn (h.isDisc.contMDiffOn.continuousOn.mono hKbox)).isClosed hcl
    obtain ⟨hl, hu⟩ := hp
    rw [(h.mem_addPair_circles_iff (hKbox hv)).1] at hl
    rw [(h.mem_addPair_circles_iff (hKbox hv)).2] at hu
    have hre : v.re ∈ C := hl.resolve_left fun e => by nlinarith [hv.1.1.1]
    have hre' : v.re = c ∨ v.re = c' := by
      by_contra hn
      rw [not_or] at hn
      exact hgap _ hre ⟨hv.1.1.1.lt_of_ne' hn.1, hv.1.1.2.lt_of_ne hn.2⟩
    have him : v.im = -arcHeight v.re ∨ v.im = -4 := by
      rcases hu with e | e
      · refine Or.inl ?_
        have := (mem_sphere_half_iff_arcHeight ⟨by linarith [h.lt _ hre],
          h.lt_three_halves _ hre⟩).1 (mem_spheres_iff.2.2 e)
        rw [abs_of_nonpos hv.1.2.2] at this
        linarith
      · exact Or.inr (h.mem_upper v (hKbox hv) e)
    refine ⟨v, ?_, rfl⟩
    simp only [new, old, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Complex.ext_iff]
    rcases hre' with e | e <;> rcases him with e' | e' <;> simp [e, e']
  constructor
  · rw [show {d : (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∩
        circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper : Set D.Surface) ×
        ZMod 4 | cornerSet (cc d.1) d.2 ⊆ φ '' belowCell c c'} =
        {d | (d.1 : D.Surface) ∈ univ ∧ cornerSet (cc d.1) d.2 ⊆ φ '' belowCell c c'} by simp]
    refine (encard_corners_eq_card h.isStraightFinger.isFingerDisc.pairData.addPair
      ((new ∪ old).image φ) hcc ?_ (fun p hp _ hcl => ?_) ?_).trans ?_
    · simp only [new, old, Finset.image_union, Finset.image_insert, Finset.image_singleton,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rintro p ((rfl | rfl) | (rfl | rfl))
      exacts [⟨(h.mem_newCrossing (v := ⟨c, _⟩) hc (habs c)).1, mem_univ _⟩,
        ⟨(h.mem_newCrossing (v := ⟨c', _⟩) hc' (habs c')).1, mem_univ _⟩,
        ⟨hX (v := ⟨c, -4⟩) hc (hboxr (Or.inl rfl) (Or.inr rfl)) rfl, mem_univ _⟩,
        ⟨hX (v := ⟨c', -4⟩) hc' (hboxr (Or.inr rfl) (Or.inr rfl)) rfl, mem_univ _⟩]
    · exact Finset.mem_image.2 (honly p hp hcl)
    · simp only [new, old, Finset.image_union, Finset.image_insert, Finset.image_singleton,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rintro p ((rfl | rfl) | (rfl | rfl))
      exacts [harc (Or.inl rfl), harc (Or.inr rfl), hline (Or.inl rfl), hline (Or.inr rfl)]
    · rw [hcard' _ subset_rfl, hcard.2]
      rfl
  · refine (encard_corners_eq_card h.isStraightFinger.isFingerDisc.pairData.addPair
      (new.image φ) hcc ?_ (fun p hp hn hcl => ?_) ?_).trans ?_
    · simp only [new, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      rintro p (rfl | rfl)
      exacts [⟨(h.mem_newCrossing (v := ⟨c, _⟩) hc (habs c)).1,
          (h.mem_newCrossing (v := ⟨c, _⟩) hc (habs c)).2.1⟩,
        ⟨(h.mem_newCrossing (v := ⟨c', _⟩) hc' (habs c')).1,
          (h.mem_newCrossing (v := ⟨c', _⟩) hc' (habs c')).2.1⟩]
    · obtain ⟨v, hv, rfl⟩ := honly p hp hcl
      obtain ⟨w, hw, he, hws, -⟩ := h.exists_of_newCrossing hp hn
      obtain rfl := h.isDisc.injOn (fingerBox_subset (closedBall_subset_fingerBox hw))
        (hinbox hv) he
      simp only [new, old, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with hv | hv
      · exact Finset.mem_image.2 ⟨w, by simpa [new] using hv, rfl⟩
      · rcases hv with rfl | rfl <;> nlinarith
    · simp only [new, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      rintro p (rfl | rfl)
      exacts [harc (Or.inl rfl), harc (Or.inr rfl)]
    · rw [hcard' _ Finset.subset_union_left, hcard.1]
      rfl

include h in
/-- **The part of a square below the finger is a square.** -/
theorem isPolygonRegion_below (hc : c ∈ C) (hc' : c' ∈ C) (hlt : c < c')
    (hgap : ∀ y ∈ C, y ∉ Ioo c c') :
    IsPolygonRegion univ (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper) 4
      (φ '' belowCell c c') := by
  obtain ⟨z₀, hz₀⟩ := (belowCell_spec hlt).2.2
  have hcomp := h.component_below hc hc' hgap hz₀
  have hoff : φ z₀ ∈ offFinger h := connectedComponentIn_nonempty_iff.1
    (hcomp.symm ▸ ⟨_, mem_image_of_mem φ hz₀⟩)
  choose cc hcc using fun p : (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∩
      circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper : Set D.Surface) =>
    h.isStraightFinger.isFingerDisc.pairData.addPair.exists_isCrossingChart p.2
  exact ⟨⟨_, hoff, hcomp.symm⟩, h.nonempty_homeomorph_below hc hc' hlt, cc, hcc,
    (h.encard_corners_below hc hc' hlt hgap hcc).1⟩

include h in
/-- **The part of a square above the finger is a square.** -/
theorem isPolygonRegion_above {x : ℝ} (hc : c ∈ C) (hc' : c' ∈ C) (hx : x ∈ Ioo c c')
    (hgap : ∀ y ∈ C, y ∉ Ioo c c') :
    IsPolygonRegion univ (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper) 4
      (cellRegion D φ x \
        φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re}) := by
  classical
  have h1 := h.lt c hc
  have h2 := h.lt_three_halves c' hc'
  have hlt : c < c' := hx.1.trans hx.2
  have hxC : x ∉ C := fun e => hgap x e hx
  obtain ⟨hdisj, hQ⟩ := h.square x hxC ⟨c, hc, hx.1⟩ ⟨c', hc', hx.2⟩
  obtain ⟨hToff, hTcomp⟩ := h.component_above hc hc' hx hgap
  set P := h.isStraightFinger.isFingerDisc.pairData
  set T := cellRegion D φ x \
    φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re} with hTdef
  obtain ⟨e⟩ := h.nonempty_homeomorph_above hc hc' hx hgap
  obtain ⟨hdisc⟩ := hQ.2.1
  have hxQ : φ x ∈ cellRegion D φ x := by
    simpa using h.mem_cellRegion_self (z := (x : ℂ))
      (by simp; constructor <;> linarith [hx.1, hx.2])
      (by simp) (by simpa using hxC)
  obtain ⟨y₀, hy₀⟩ : T.Nonempty := ⟨_, (e ⟨_, hxQ⟩).2⟩
  have hbox : Ioo c c' ⊆ Ioo (-(11 / 5) : ℝ) 3 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hW : φ '' (Ioo c c' ×ℂ Ioo (-4 : ℝ) 3) ⊆ cellRegion D φ x :=
    h.slab_subset (convex_Ioo _ _) hbox hgap hx
  have hbelow : belowCell c c' ⊆
      {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re} := fun z hz => by
    have h0 : 0 ≤ arcHeight z.re := Real.sqrt_nonneg _
    exact ⟨⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩, by linarith [hz.2.2]⟩
  set Z : Set ℂ := {z | z.re ∈ Icc c c' ∧ |z.im| ≤ arcHeight z.re}
  have hZbox : Z ⊆ sidedBox := fun z hz => by
    obtain ⟨ha, hb⟩ := abs_le.1 (hz.2.trans (arcHeight_le_one _))
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith, by linarith⟩
  have hZc : IsClosed (φ '' Z) := by
    refine (IsCompact.image_of_continuousOn ?_
      (h.isDisc.contMDiffOn.continuousOn.mono hZbox)).isClosed
    refine (isCompact_Icc.reProdIm (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_le
        Complex.continuous_im.abs (continuous_arcHeight.comp Complex.continuous_re)))
      fun z hz => ⟨hz.1, abs_le.1 (hz.2.trans (arcHeight_le_one _))⟩
  refine P.isPolygonRegion_of_split (n := 4) (m := 4) (a := 2) (b := 2)
    (O := φ '' belowCell c c') (Z := φ '' Z) hQ
    ⟨y₀, hToff hy₀, (hTcomp y₀ hy₀).symm⟩ ⟨e.symm.trans hdisc⟩ (Or.inr ?_) sdiff_subset
    ((image_mono fun z hz => (hbelow hz).1).trans hW) ?_ ?_ ?_ ?_ rfl
  · obtain ⟨z₀, hz₀⟩ := (belowCell_spec hlt).2.2
    exact ⟨φ z₀, (h.component_below hc hc' hgap hz₀).symm⟩
  · exact disjoint_left.2 fun p hp hp' => hp.2 (image_mono hbelow hp')
  · rintro p ⟨hp, -⟩
    rcases region_cases_middle (c := c) (c' := c') hp with e' | e' | ⟨z, rfl, hz⟩
    exacts [Or.inl (Or.inl e'), Or.inl (Or.inr e'),
      Or.inr (mem_image_of_mem φ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)]
  · rw [hZc.closure_eq, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨-, hu⟩
    linarith [h.mem_upper z (hZbox hz) hu,
      (abs_le.1 (hz.2.trans (arcHeight_le_one z.re))).1]
  intro cc hcc
  obtain ⟨hm, ha⟩ := h.encard_corners_below hc hc' hlt hgap hcc
  refine ⟨hm, ha, ?_⟩
  -- the two corners at the upper arc
  have hxbox : x ∈ Ioo (-(11 / 5) : ℝ) 3 := hbox hx
  have hmem : ∀ {u : ℂ}, u ∈ Ioo (-(11 / 5) : ℝ) 3 ×ℂ Ioo (-4 : ℝ) 3 →
      (φ u ∈ T ↔ u.re ∈ Ioo c c' ∧ arcHeight u.re < u.im) := fun {u} hu => by
    constructor
    · rintro ⟨hR, hn⟩
      have hre : u.re ∈ Ioo c c' :=
        ⟨(h.re_mem_of_mem_cellRegion hc hxbox hxC hdisj hu.1 hu.2 hR).1 hx.1,
          (h.re_mem_of_mem_cellRegion hc' hxbox hxC hdisj hu.1 hu.2 hR).2 hx.2⟩
      exact ⟨hre, not_le.1 fun hle => hn (mem_image_of_mem φ ⟨⟨hre, hu.2⟩, hle⟩)⟩
    · rintro ⟨hre, hlt'⟩
      refine ⟨hW ⟨u, ⟨hre, hu.2⟩, rfl⟩, ?_⟩
      rintro ⟨w, hw, he⟩
      obtain rfl := h.isDisc.injOn
        (show w ∈ sidedBox from ⟨hbox hw.1.1, by linarith [hw.1.2.1], hw.1.2.2⟩)
        (show u ∈ sidedBox from ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩) he
      exact hlt'.not_ge hw.2
  have hone : ∀ {r : ℝ}, r = c ∨ r = c' → ∀ k, IsCrossingChart univ
      (circleSet P.addPair.lower) (circleSet P.addPair.upper) (φ ⟨r, arcHeight r⟩) k →
      {i : ZMod 4 | cornerSet k i ⊆ T}.encard = 1 := by
    intro r hr k hk
    have hrC : r ∈ C := by rcases hr with rfl | rfl <;> assumption
    have hpos := (arcHeight_pos (h.lt r hrC) (h.lt_three_halves r hrC)).1
    obtain ⟨σ, hσ, hev⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ᶠ t in 𝓝 r, t ∈ Ioo c c' ↔ 0 < σ * (t - r) := by
      rcases hr with rfl | rfl
      · refine ⟨1, Or.inl rfl, (eventually_lt_nhds hlt).mono fun t ht => ?_⟩
        simp only [mem_Ioo, one_mul, sub_pos]
        exact and_iff_left ht
      · refine ⟨-1, Or.inr rfl, (eventually_gt_nhds hlt).mono fun t ht => ?_⟩
        simp only [mem_Ioo, neg_one_mul, neg_sub, sub_pos]
        exact and_iff_right ht
    refine h.encard_quarters_arc (v := ⟨r, arcHeight r⟩) hrC (abs_of_pos hpos) hσ
      ⟨y₀, (hTcomp y₀ hy₀).symm⟩ ?_ hk
    filter_upwards [(Complex.continuous_re.tendsto (⟨r, arcHeight r⟩ : ℂ)).eventually hev,
      (Complex.continuous_re.tendsto (⟨r, arcHeight r⟩ : ℂ)).eventually
        (Ioo_mem_nhds (show (-(11 / 5) : ℝ) < r by linarith [h.lt r hrC])
          (show r < 3 by linarith [h.lt_three_halves r hrC])),
      (Complex.continuous_im.tendsto (⟨r, arcHeight r⟩ : ℂ)).eventually
        (Ioo_mem_nhds (show (0 : ℝ) < arcHeight r from hpos)
          (show arcHeight r < 3 by linarith [arcHeight_le_one r]))] with u hu hre him
    rw [hmem (show u ∈ _ from ⟨hre, by linarith [him.1], him.2⟩), hu,
      ← arcHeight_lt_iff him.1, and_comm]
  set T' : Finset D.Surface := {φ ⟨c, arcHeight c⟩, φ ⟨c', arcHeight c'⟩} with hT'
  have hnew : ∀ {r : ℝ}, r ∈ C → φ ⟨r, arcHeight r⟩ ∈
      circleSet P.addPair.lower ∩ circleSet P.addPair.upper ∧
      φ ⟨r, arcHeight r⟩ ∈ range P.a ∪ range P.b ∧ (⟨r, arcHeight r⟩ : ℂ) ∈ sidedBox :=
    fun {r} hr => h.mem_newCrossing (v := ⟨r, arcHeight r⟩) hr (abs_of_nonneg (Real.sqrt_nonneg _))
  refine (encard_corners_eq_card P.addPair T' hcc ?_ (fun p hp hn hcl => ?_) ?_).trans ?_
  · simp only [hT', Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl)
    exacts [⟨(hnew hc).1, (hnew hc).2.1⟩, ⟨(hnew hc').1, (hnew hc').2.1⟩]
  · obtain ⟨v, hv2, rfl, hvu, hvre⟩ := h.exists_of_newCrossing hp hn
    obtain ⟨hvre2, hvim2⟩ : |v.re| ≤ 2 ∧ |v.im| ≤ 2 := by
      rw [mem_closedBall_zero_iff] at hv2
      exact ⟨(Complex.abs_re_le_norm v).trans hv2, (Complex.abs_im_le_norm v).trans hv2⟩
    obtain ⟨hvI, hvge⟩ := h.mem_of_mem_closure (T := T)
      (F := {z | z.re ∈ Icc c c' ∧ arcHeight z.re ≤ z.im})
      ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_le
        (continuous_arcHeight.comp Complex.continuous_re) Complex.continuous_im))
      ⟨⟨by linarith [abs_le.1 hvre2], by linarith [abs_le.1 hvre2]⟩,
        by linarith [abs_le.1 hvim2], by linarith [abs_le.1 hvim2]⟩ hcl
      fun u hu hm => ⟨Ioo_subset_Icc_self ((hmem hu).1 hm).1, ((hmem hu).1 hm).2.le⟩
    have hvC : v.re ∈ C := hvre.resolve_left fun e => by linarith [hvI.1]
    have hre : v.re = c ∨ v.re = c' := by
      by_contra hn'
      rw [not_or] at hn'
      exact hgap _ hvC ⟨hvI.1.lt_of_ne' hn'.1, hvI.2.lt_of_ne hn'.2⟩
    have him : v.im = arcHeight v.re := by
      have := (mem_sphere_half_iff_arcHeight ⟨by linarith [h.lt _ hvC],
        h.lt_three_halves _ hvC⟩).1 (mem_spheres_iff.2.2 hvu)
      rwa [abs_of_nonneg ((Real.sqrt_nonneg _).trans hvge)] at this
    simp only [hT', Finset.mem_insert, Finset.mem_singleton]
    rcases hre with e' | e' <;> [left; right] <;> congr 1 <;>
      exact Complex.ext e' (him.trans (congrArg arcHeight e'))
  · simp only [hT', Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl)
    exacts [hone (Or.inl rfl), hone (Or.inr rfl)]
  · rw [hT', Finset.card_pair fun he =>
      hlt.ne (congrArg Complex.re (h.isDisc.injOn (hnew hc).2.2 (hnew hc').2.2 he)), Nat.cast_ofNat]

include h in
/-- **What is left of a last bigon is a square.** -/
theorem isPolygonRegion_beyond {x : ℝ} (hc : c ∈ C) (hmax : ∀ y ∈ C, y ≤ c) (hx : x ∈ Ioo c 3)
    (hd : Disjoint (cellRegion D φ x) (range D.w)) :
    IsPolygonRegion univ (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper) 4
      (cellRegion D φ x \ φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 ∩ closedBall (1 / 2) 1)) := by
  classical
  have h1 := h.lt c hc
  have h2 := h.lt_three_halves c hc
  have hbox : Ioo c 3 ⊆ Ioo (-(11 / 5) : ℝ) 3 := Ioo_subset_Ioo_left (by linarith)
  have hgap : ∀ y ∈ C, y ∉ Ioo c 3 := fun y hy hy' => (hmax y hy).not_gt hy'.1
  have hxC : x ∉ C := fun e => hgap x e hx
  have hW : ∀ {y : ℝ}, y ∈ Ioo c 3 →
      φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3) ⊆ cellRegion D φ y :=
    fun hy => h.slab_subset (convex_Ioo _ _) hbox hgap hy
  have h2m : (2 : ℝ) ∈ Ioo c 3 := ⟨by linarith, by norm_num⟩
  have hQ : cellRegion D φ x = cellRegion D φ 2 :=
    (connectedComponentIn_eq (hW hx ⟨(2 : ℝ), ⟨by simpa using h2m, by norm_num⟩, rfl⟩)).trans
      (connectedComponentIn_eq
        (hW h2m ⟨(2 : ℝ), ⟨by simpa using h2m, by norm_num⟩, rfl⟩)).symm
  have hbigon := h.last ⟨c, hc⟩ (hQ ▸ hd)
  rw [← hQ] at hbigon
  obtain ⟨hToff, hTcomp⟩ := h.component_beyond hc hmax hx hd
  set P := h.isStraightFinger.isFingerDisc.pairData
  set T := cellRegion D φ x \ φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 ∩ closedBall (1 / 2) 1) with hTdef
  obtain ⟨e⟩ := h.nonempty_homeomorph_beyond hc hmax hx
  obtain ⟨hdisc⟩ := hbigon.2.1
  have hxQ : φ x ∈ cellRegion D φ x :=
    hW hx ⟨(x : ℂ), ⟨by simpa using hx, by norm_num⟩, rfl⟩
  obtain ⟨y₀, hy₀⟩ : T.Nonempty := ⟨_, (e ⟨_, hxQ⟩).2⟩
  have hball : closedBall (1 / 2 : ℂ) 1 ⊆ sidedBox :=
    ((BP.ball_half_subset (c := 1 / 2) (by simp)).2.2.trans closedBall_subset_fingerBox).trans
      fingerBox_subset
  refine P.isPolygonRegion_of_split (n := 2) (m := 0) (a := 0) (b := 2) (O := ∅)
    (Z := φ '' closedBall (1 / 2) 1) hbigon
    ⟨y₀, hToff hy₀, (hTcomp y₀ hy₀).symm⟩ ⟨e.symm.trans hdisc⟩ (Or.inl rfl) sdiff_subset
    (empty_subset _) (disjoint_empty _) ?_ ?_ ?_ rfl
  · rintro p ⟨hp, -⟩
    by_cases hm : p ∈ φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 ∩ closedBall (1 / 2) 1)
    exacts [Or.inr (image_mono inter_subset_right hm), Or.inl (Or.inl ⟨hp, hm⟩)]
  · rw [(((isCompact_closedBall _ _).image_of_continuousOn
      (h.isDisc.contMDiffOn.continuousOn.mono hball)).isClosed).closure_eq, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨-, hu⟩
    have := h.mem_upper z (hball hz) hu
    have hz' := (BP.ball_half_subset (c := 1 / 2) (by simp)).2.2 hz
    rw [mem_closedBall_zero_iff] at hz'
    linarith [abs_le.1 ((Complex.abs_im_le_norm z).trans hz')]
  intro cc hcc
  refine ⟨?_, ?_, ?_⟩
  · rw [encard_eq_zero.2]
    · rfl
    exact eq_empty_of_forall_notMem fun d hd' =>
      notMem_empty _ (hd' (cornerSet_nonempty _ _).some_mem)
  · rw [encard_eq_zero.2]
    · rfl
    exact eq_empty_of_forall_notMem fun d hd' =>
      notMem_empty _ (hd'.2 (cornerSet_nonempty _ _).some_mem)
  -- the two corners over the last vertical
  have hxbox : x ∈ Ioo (-(11 / 5) : ℝ) 3 := hbox hx
  have hmem : ∀ {u : ℂ}, u ∈ Ioo (-(11 / 5) : ℝ) 3 ×ℂ Ioo (-4 : ℝ) 3 →
      (φ u ∈ T ↔ 0 < (u.re - 1 / 2) ^ 2 + u.im ^ 2 - 1 ∧ c < u.re) := fun {u} hu => by
    have hb : u ∈ closedBall (1 / 2 : ℂ) 1 ↔ (u.re - 1 / 2) ^ 2 + u.im ^ 2 ≤ 1 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
      exact mem_balls_real.2.1
    constructor
    · rintro ⟨hR, hn⟩
      have hre := (h.re_mem_of_mem_cellRegion hc hxbox hxC hd hu.1 hu.2 hR).1 hx.1
      refine ⟨?_, hre⟩
      by_contra hle
      exact hn ⟨u, ⟨⟨⟨hre, hu.1.2⟩, hu.2⟩, hb.2 (by linarith)⟩, rfl⟩
    · rintro ⟨hout, hre⟩
      refine ⟨hW hx ⟨u, ⟨⟨hre, hu.1.2⟩, hu.2⟩, rfl⟩, ?_⟩
      rintro ⟨w, hw, he⟩
      obtain rfl := h.isDisc.injOn
        (show w ∈ sidedBox from ⟨hbox hw.1.1, by linarith [hw.1.2.1], hw.1.2.2⟩)
        (show u ∈ sidedBox from ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩) he
      linarith [hb.1 hw.2]
  have hpos := (arcHeight_pos h1 h2).1
  set T' : Finset D.Surface := {φ ⟨c, arcHeight c⟩, φ ⟨c, -arcHeight c⟩} with hT'
  have hnew : ∀ {y : ℝ}, |y| = arcHeight c → φ ⟨c, y⟩ ∈
      circleSet P.addPair.lower ∩ circleSet P.addPair.upper ∧
      φ ⟨c, y⟩ ∈ range P.a ∪ range P.b ∧ (⟨c, y⟩ : ℂ) ∈ sidedBox :=
    fun {y} hy => h.mem_newCrossing (v := ⟨c, y⟩) hc hy
  have hone : ∀ {y : ℝ}, |y| = arcHeight c → ∀ k, IsCrossingChart univ
      (circleSet P.addPair.lower) (circleSet P.addPair.upper) (φ ⟨c, y⟩) k →
      {i : ZMod 4 | cornerSet k i ⊆ T}.encard = 1 := by
    intro y hy k hk
    obtain ⟨hy1, hy2⟩ := abs_le.1 (hy.trans_le (arcHeight_le_one c))
    refine h.encard_quarters_arc (v := ⟨c, y⟩) hc hy (Or.inl rfl)
      ⟨y₀, (hTcomp y₀ hy₀).symm⟩ ?_ hk
    filter_upwards [(Complex.continuous_re.tendsto (⟨c, y⟩ : ℂ)).eventually
        (Ioo_mem_nhds (show (-(11 / 5) : ℝ) < c by linarith) (show c < 3 by linarith)),
      (Complex.continuous_im.tendsto (⟨c, y⟩ : ℂ)).eventually
        (Ioo_mem_nhds (show (-4 : ℝ) < y by linarith) (show y < 3 by linarith))] with u hre him
    rw [hmem ⟨hre, him⟩]
    simp only [one_mul, sub_pos]
  refine (encard_corners_eq_card P.addPair T' hcc ?_ (fun p hp hn hcl => ?_) ?_).trans ?_
  · simp only [hT', Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl)
    exacts [⟨(hnew (abs_of_pos hpos)).1, (hnew (abs_of_pos hpos)).2.1⟩,
      ⟨(hnew ((abs_neg _).trans (abs_of_pos hpos))).1,
        (hnew ((abs_neg _).trans (abs_of_pos hpos))).2.1⟩]
  · obtain ⟨v, hv2, rfl, hvu, hvre⟩ := h.exists_of_newCrossing hp hn
    obtain ⟨hvre2, hvim2⟩ : |v.re| ≤ 2 ∧ |v.im| ≤ 2 := by
      rw [mem_closedBall_zero_iff] at hv2
      exact ⟨(Complex.abs_re_le_norm v).trans hv2, (Complex.abs_im_le_norm v).trans hv2⟩
    have hge : c ≤ v.re := h.mem_of_mem_closure (T := T) (F := {z | c ≤ z.re})
      (isClosed_le continuous_const Complex.continuous_re)
      ⟨⟨by linarith [abs_le.1 hvre2], by linarith [abs_le.1 hvre2]⟩,
        by linarith [abs_le.1 hvim2], by linarith [abs_le.1 hvim2]⟩ hcl
      fun u hu hm => ((hmem hu).1 hm).2.le
    have hvC : v.re ∈ C := hvre.resolve_left fun e => by linarith
    have hre : v.re = c := le_antisymm (hmax _ hvC) hge
    have him := (mem_sphere_half_iff_arcHeight ⟨by linarith [h.lt _ hvC],
      h.lt_three_halves _ hvC⟩).1 (mem_spheres_iff.2.2 hvu)
    rw [hre] at him
    simp only [hT', Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_eq_neg_of_abs_eq him with e' | e' <;> [left; right] <;> congr 1 <;>
      exact Complex.ext hre e'
  · simp only [hT', Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl)
    exacts [hone (abs_of_pos hpos), hone ((abs_neg _).trans (abs_of_pos hpos))]
  · rw [hT', Finset.card_pair fun he => ?_, Nat.cast_ofNat]
    have := congrArg Complex.im (h.isDisc.injOn (hnew (abs_of_pos hpos)).2.2
      (hnew ((abs_neg _).trans (abs_of_pos hpos))).2.2 he)
    simp only at this
    linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.BP.IsSidedFinger

end
