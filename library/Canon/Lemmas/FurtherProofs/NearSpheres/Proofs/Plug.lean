/-
Smooth spheres near a set bound balls after a lens is glued to it along three sides.
-/
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Lens

/-!
# Gluing a lens to a set along three sides

A lens over a square lies in a closed 3-manifold so that exactly the part over three sides of the
square goes to a given compact set.  If smooth spheres near that set bound balls, so do those near
the union.  The union is seen through the distance from the middle of the fourth side, whose
fibres off the set are images of lenses over arcs.

## Main results

* `FurtherProofs.NearSpheres.BallsNear.union_lens`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.NearSpheres

/-- The distance of a point of the unit square from the middle of its right side, measured so that
the other sides have distance one. -/
private noncomputable def sideDist (p : ℂ) : ℝ := max (1 - p.re) |2 * p.im - 1|

/-- The point of the unit square at distance `w.im` from the middle of the right side in the
direction `w.re`, which goes from `-2` to `2`. -/
private noncomputable def sidePoint (w : ℂ) : ℂ :=
  ⟨1 - w.im * min 1 (2 - |w.re|), (1 + w.im * max (-1) (min 1 w.re)) / 2⟩

private theorem continuous_sideDist : Continuous sideDist :=
  (continuous_const.sub Complex.continuous_re).max
    ((continuous_const.mul Complex.continuous_im).sub continuous_const).abs

private theorem continuous_sidePoint : Continuous sidePoint := by
  have h1 := Complex.continuous_re
  have h2 := Complex.continuous_im
  exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const.sub (h2.mul
    (continuous_const.min (continuous_const.sub h1.abs)))).prodMk ((continuous_const.add
      (h2.mul (continuous_const.max (continuous_const.min h1)))).div_const 2))

/-- The greater of the two coordinates of a direction is one. -/
private theorem max_direction (a : ℝ) : max (min 1 (2 - |a|)) |max (-1) (min 1 a)| = 1 := by
  rcases le_total |a| 1 with h | h
  · have := abs_le.1 h
    rw [min_eq_left (by linarith), min_eq_right this.2, max_eq_right this.1, max_eq_left h]
  · have h' : |max (-1) (min 1 a)| = 1 := by
      rcases le_abs.1 h with h | h
      · rw [min_eq_left h]
        norm_num
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        norm_num
    rw [h', max_eq_right (min_le_left _ _)]

/-- A direction is determined by its coordinates. -/
private theorem direction_eq (a : ℝ) :
    max (-1) (min 1 a) * (2 - min 1 (2 - |a|)) = a := by
  rcases le_total |a| 1 with h | h
  · have := abs_le.1 h
    rw [min_eq_left (by linarith : 1 ≤ 2 - |a|), min_eq_right this.2, max_eq_right this.1]
    ring
  · rw [min_eq_right (by linarith : 2 - |a| ≤ 1)]
    rcases le_abs.1 h with h | h
    · rw [min_eq_left h, max_eq_right (by norm_num), abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring

/-- Two numbers whose greater absolute value is one are the coordinates of a direction. -/
private theorem exists_direction {X Y : ℝ} (hX : 0 ≤ X) (h : max X |Y| = 1) :
    ∃ a ∈ Icc (-2) 2, min 1 (2 - |a|) = X ∧ max (-1) (min 1 a) = Y := by
  have hX1 : X ≤ 1 := h ▸ le_max_left _ _
  have hY := abs_le.1 (h ▸ le_max_right X |Y|)
  rcases max_choice X |Y| with h' | h'
  · have h1 : X = 1 := h' ▸ h
    refine ⟨Y, ⟨by linarith, by linarith⟩, ?_, by rw [min_eq_right hY.2, max_eq_right hY.1]⟩
    rw [h1, min_eq_left (by linarith [h ▸ le_max_right X |Y|])]
  · have h1 : |Y| = 1 := h' ▸ h
    rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
    · refine ⟨2 - X, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith), sub_sub_cancel, min_eq_right hX1]
      · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · refine ⟨X - 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith), neg_sub, sub_sub_cancel, min_eq_right hX1]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem sub_re_sidePoint (w : ℂ) :
    1 - (sidePoint w).re = w.im * min 1 (2 - |w.re|) := by simp [sidePoint]

private theorem im_sidePoint (w : ℂ) :
    2 * (sidePoint w).im - 1 = w.im * max (-1) (min 1 w.re) := by
  simp only [sidePoint]
  ring

private theorem sideDist_sidePoint {w : ℂ} (hw : 0 ≤ w.im) : sideDist (sidePoint w) = w.im := by
  rw [sideDist, sub_re_sidePoint, im_sidePoint, abs_mul, abs_of_nonneg hw,
    ← mul_max_of_nonneg _ _ hw, max_direction, mul_one]

private theorem injOn_sidePoint : InjOn sidePoint {w | 0 < w.im} := fun w hw w' hw' h => by
  have him : w.im = w'.im := by rw [← sideDist_sidePoint hw.le, h, sideDist_sidePoint hw'.le]
  have h1 := sub_re_sidePoint w
  have h2 := im_sidePoint w
  rw [h, sub_re_sidePoint, ← him, mul_right_inj' hw.ne'] at h1
  rw [h, im_sidePoint, ← him, mul_right_inj' hw.ne'] at h2
  exact Complex.ext (by rw [← direction_eq w.re, ← direction_eq w'.re, h1, h2]) him

/-- The points of the unit square are reached. -/
private theorem exists_sidePoint {p : ℂ} (hp : p.re ≤ 1) (h0 : 0 < sideDist p) :
    ∃ w : ℂ, w.re ∈ Icc (-2) 2 ∧ w.im = sideDist p ∧ sidePoint w = p := by
  obtain ⟨a, ha, h1, h2⟩ := exists_direction (X := (1 - p.re) / sideDist p)
    (Y := (2 * p.im - 1) / sideDist p) (div_nonneg (sub_nonneg.2 hp) h0.le) (by
      rw [abs_div, abs_of_pos h0, max_div_div_right h0.le]
      exact div_self h0.ne')
  refine ⟨⟨a, sideDist p⟩, ha, rfl, Complex.ext ?_ ?_⟩
  · have := sub_re_sidePoint ⟨a, sideDist p⟩
    simp only [h1, mul_div_cancel₀ _ h0.ne'] at this
    linarith
  · have := im_sidePoint ⟨a, sideDist p⟩
    simp only [h2, mul_div_cancel₀ _ h0.ne'] at this
    linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {P : Set N} {ρ : ℂ → ℝ} {F : ℂ × ℝ → N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A function that vanishes on the set and measures on the lens how far a point is from the three
sides. -/
private theorem exists_height [NormalSpace N] (hP : IsCompact P) (hρ : Continuous ρ)
    (hF : ContinuousOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ))
    (hi : InjOn F {q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ | sideDist q.1 < 1})
    (hm : ∀ q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ, F q ∈ P ↔ sideDist q.1 = 1)
    (hle : ∀ q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ, sideDist q.1 ≤ 1) :
    ∃ u : N → ℝ, Continuous u ∧ (∀ x ∈ P, u x = 0) ∧
      ∀ q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ, u (F q) = 1 - sideDist q.1 := by
  classical
  set L := lens (Icc 0 1 ×ℂ Icc 0 1) ρ
  have hL : IsCompact L := isCompact_lens hρ
  let g : N → ℝ := fun x => if x ∈ P then 0 else 1 - sideDist (invFunOn F L x).1
  have hgP : ∀ x ∈ P, g x = 0 := fun x hx => if_pos hx
  have hgF : ∀ q ∈ L, g (F q) = 1 - sideDist q.1 := fun q hq => by
    by_cases hqP : F q ∈ P
    · rw [hgP _ hqP, (hm q hq).1 hqP, sub_self]
    · have hlt : ∀ q' ∈ L, F q' = F q → sideDist q'.1 < 1 := fun q' hq' h =>
        (hle q' hq').lt_of_ne fun h1 => hqP (h ▸ (hm q' hq').2 h1)
      have hex : ∃ q' ∈ L, F q' = F q := ⟨q, hq, rfl⟩
      have h1 := invFunOn_mem hex
      have h2 := invFunOn_eq hex
      simp only [g, if_neg hqP, hi ⟨h1, hlt _ h1 h2⟩ ⟨hq, hlt q hq rfl⟩ h2]
  have hgL : ContinuousOn g (F '' L) := continuousOn_iff_isClosed.2 fun T hT => by
    refine ⟨F '' (L ∩ {q | 1 - sideDist q.1 ∈ T}), ((hL.inter_right (hT.preimage
      (continuous_const.sub (continuous_sideDist.comp continuous_fst)))).image_of_continuousOn
        (hF.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      exact ⟨⟨q, ⟨hq, (hgF q hq ▸ hx : 1 - sideDist q.1 ∈ T)⟩, rfl⟩, q, hq, rfl⟩
    · rintro ⟨⟨q, ⟨hq, hqT⟩, rfl⟩, hx⟩
      exact ⟨(hgF q hq ▸ hqT : g (F q) ∈ T), hx⟩
  have hgc : ContinuousOn g (P ∪ F '' L) :=
    (continuousOn_const.congr hgP).union_of_isClosed hgL hP.isClosed
      (hL.image_of_continuousOn hF).isClosed
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq
    (hP.union (hL.image_of_continuousOn hF)).isClosed ⟨_, hgc.domRestrict⟩
  have hug : ∀ x ∈ P ∪ F '' L, u x = g x := fun x hx => DFunLike.congr_fun hu ⟨x, hx⟩
  exact ⟨u, u.continuous, fun x hx => (hug x (.inl hx)).trans (hgP x hx),
    fun q hq => (hug _ (.inr ⟨q, hq, rfl⟩)).trans (hgF q hq)⟩

/-- The part of a lens over the points of the square at given distances from the middle of the
right side is a lens over a rectangle. -/
private theorem image_sidePoint {s t : ℝ} (hs : 0 < s) (ht : t ≤ 1) :
    (fun q => (sidePoint q.1, q.2)) '' lens (Icc (-2) 2 ×ℂ Icc s t) (ρ ∘ sidePoint) =
      {q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ | sideDist q.1 ∈ Icc s t} := by
  ext q
  constructor
  · rintro ⟨w, ⟨hw, hwρ⟩, rfl⟩
    have h0 : 0 ≤ w.1.im := hs.le.trans hw.2.1
    have hd := sideDist_sidePoint h0
    have h1 : sideDist (sidePoint w.1) ≤ 1 := hd.le.trans (hw.2.2.trans ht)
    have h2 := abs_le.1 ((le_max_right _ _).trans h1)
    have h3 := (le_max_left _ _).trans h1
    have h4 : 0 ≤ min 1 (2 - |w.1.re|) := le_min one_pos.le (sub_nonneg.2 (abs_le.2 hw.1))
    have h5 := sub_re_sidePoint w.1
    have h6 := mul_nonneg h0 h4
    exact ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith [h2.1], by linarith [h2.2]⟩, hwρ⟩,
      (hd.symm ▸ hw.2 : sideDist (sidePoint w.1) ∈ Icc s t)⟩
  · rintro ⟨⟨hq, hqρ⟩, hqd⟩
    obtain ⟨w, hw, hwd, hwq⟩ := exists_sidePoint hq.1.2 (hs.trans_le hqd.1)
    exact ⟨(w, q.2), ⟨⟨hw, (hwd ▸ hqd : w.im ∈ Icc s t)⟩, by simpa [hwq] using hqρ⟩,
      Prod.ext hwq rfl⟩

/-- If smooth spheres near a compact set bound balls, so do smooth spheres near its union with a
lens over a square that meets it over three sides. -/
theorem BallsNear.union_lens (hP : IsCompact P) (h : BallsNear P) (hρ : Continuous ρ)
    (h0 : ∀ p, 0 ≤ ρ p) (hF : ContinuousOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ))
    (hi : InjOn F {q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ | q.1.re ≠ 0 ∧ q.1.im ≠ 0 ∧ q.1.im ≠ 1})
    (hm : ∀ q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ,
      F q ∈ P ↔ q.1.re = 0 ∨ q.1.im = 0 ∨ q.1.im = 1) :
    BallsNear (P ∪ F '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ) := by
  set L := lens (Icc 0 1 ×ℂ Icc 0 1) ρ
  have hle : ∀ q ∈ L, sideDist q.1 ≤ 1 := fun q hq =>
    max_le (by linarith [hq.1.1.1]) (abs_le.2 ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩)
  have hone : ∀ q ∈ L, sideDist q.1 = 1 ↔ q.1.re = 0 ∨ q.1.im = 0 ∨ q.1.im = 1 := fun q hq => by
    refine ⟨fun h => ?_, fun h => (hle q hq).antisymm ?_⟩
    · rcases max_choice (1 - q.1.re) |2 * q.1.im - 1| with h' | h'
      · exact .inl (by linarith [h'.symm.trans h])
      · rcases eq_or_eq_neg_of_abs_eq (h'.symm.trans h) with h' | h'
        exacts [.inr (.inr (by linarith)), .inr (.inl (by linarith))]
    · rcases h with h | h | h
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by simp [h])
      · exact le_max_of_le_right (by norm_num [h])
  have hi' : InjOn F {q ∈ L | sideDist q.1 < 1} := hi.mono fun q hq => by
    have := (hone q hq.1).not.1 hq.2.ne
    push Not at this
    exact ⟨hq.1, this⟩
  obtain ⟨u, hu, huP, huF⟩ := exists_height hP hρ hF hi'
    (fun q hq => (hm q hq).trans (hone q hq).symm) hle
  -- a slab off the set is the image of a lens
  have hslab : ∀ s t, 0 < s → t < 1 → (P ∪ F '' L) ∩ u ⁻¹' Icc s t =
      F ∘ (fun q => (sidePoint q.1, q.2)) ''
        lens (Icc (-2) 2 ×ℂ Icc (1 - t) (1 - s)) (ρ ∘ sidePoint) := fun s t hs ht => by
    rw [image_comp, image_sidePoint (by linarith) (by linarith)]
    ext x
    constructor
    · rintro ⟨hx | ⟨q, hq, rfl⟩, hxu⟩
      · exact absurd (huP x hx ▸ hxu.1) hs.not_ge
      · have : u (F q) ∈ Icc s t := hxu
        rw [huF q hq] at this
        exact ⟨q, ⟨hq, by linarith [this.2], by linarith [this.1]⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqd⟩, rfl⟩
      refine ⟨.inr ⟨q, hq, rfl⟩, (?_ : u (F q) ∈ Icc s t)⟩
      rw [huF q hq]
      exact ⟨by linarith [hqd.2], by linarith [hqd.1]⟩
  have hmaps : ∀ s t, 0 < s → t < 1 → MapsTo (fun q : ℂ × ℝ => (sidePoint q.1, q.2))
      (lens (Icc (-2) 2 ×ℂ Icc (1 - t) (1 - s)) (ρ ∘ sidePoint)) {q ∈ L | sideDist q.1 < 1} :=
    fun s t hs ht q hq => by
      have := (image_sidePoint (by linarith) (by linarith)).le (mem_image_of_mem _ hq)
      exact ⟨this.1, this.2.2.trans_lt (by linarith)⟩
  have hc : ∀ s t, 0 < s → t < 1 → ContinuousOn (F ∘ fun q => (sidePoint q.1, q.2))
      (lens (Icc (-2) 2 ×ℂ Icc (1 - t) (1 - s)) (ρ ∘ sidePoint)) := fun s t hs ht =>
    hF.comp ((continuous_sidePoint.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => (hmaps s t hs ht hq).1
  have hinj : ∀ s t, 0 < s → t < 1 → InjOn (F ∘ fun q => (sidePoint q.1, q.2))
      (lens (Icc (-2) 2 ×ℂ Icc (1 - t) (1 - s)) (ρ ∘ sidePoint)) := fun s t hs ht =>
    hi'.comp (fun q hq q' hq' h => Prod.ext (injOn_sidePoint ((sub_pos.2 ht).trans_le hq.1.2.1)
      ((sub_pos.2 ht).trans_le hq'.1.2.1) (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
      (hmaps s t hs ht)
  have hρ' := hρ.comp continuous_sidePoint
  refine BallsNear.of_fibres (hP.union ((isCompact_lens hρ).image_of_continuousOn hF)) hu (b := 1)
    ?_ ?_ (fun t => ?_) fun s t hs hst ht => ?_
  · rintro _ (hx | ⟨q, hq, rfl⟩)
    exacts [(huP _ hx).ge, (sub_nonneg.2 (hle q hq)).trans_eq (huF q hq).symm]
  · rintro _ (hx | ⟨q, hq, rfl⟩)
    · exact (huP _ hx).trans_le one_pos.le
    · exact (huF q hq).trans_le (sub_le_self _ ((abs_nonneg _).trans (le_max_right _ _)))
  · rcases le_or_gt t 0 with ht0 | ht0
    · refine h.mono ?_
      rintro _ ⟨hx | ⟨q, hq, rfl⟩, hxt⟩
      · exact hx
      · have : u (F q) = t := hxt
        exact (hm q hq).2 ((hone q hq).1 ((hle q hq).antisymm (by linarith [huF q hq])))
    rcases lt_or_ge t 1 with ht1 | ht1
    · rw [← Icc_self t, hslab t t ht0 ht1]
      exact ballsNear_image_lens hρ' (fun _ => h0 _) (hc t t ht0 ht1) (hinj t t ht0 ht1)
    · have hsub : lens (Icc 1 1 ×ℂ Icc (1 / 2) (1 / 2)) ρ ⊆ {q ∈ L | sideDist q.1 < 1} :=
        fun q hq => by
          have h1 : q.1.re = 1 := le_antisymm hq.1.1.2 hq.1.1.1
          have h2 : q.1.im = 1 / 2 := le_antisymm hq.1.2.2 hq.1.2.1
          refine ⟨⟨⟨?_, ?_⟩, hq.2⟩, ?_⟩
          · simp [h1]
          · rw [mem_preimage, h2]; norm_num
          · simp [sideDist, h1, h2]
      refine (ballsNear_image_lens hρ h0 (hF.mono fun q hq => (hsub hq).1) (hi'.mono hsub)).mono ?_
      rintro _ ⟨hx | ⟨q, hq, rfl⟩, hxt⟩
      · exact absurd ((huP _ hx).symm.trans hxt) (by linarith)
      · have hut : u (F q) = t := hxt
        have hd : sideDist q.1 ≤ 0 := by linarith [huF q hq]
        have h1 := (le_max_left _ _).trans hd
        have h2 := abs_le.1 ((le_max_right _ _).trans hd)
        exact ⟨q, ⟨⟨⟨by linarith, hq.1.1.2⟩, by linarith [h2.1], by linarith [h2.2]⟩, hq.2⟩, rfl⟩
  · rw [hslab s t hs ht]
    exact loopsFill_image_lens hρ' (fun _ => h0 _) (hc s t hs ht) (hinj s t hs ht)

end FurtherProofs.NearSpheres
