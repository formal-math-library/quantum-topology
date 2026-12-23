/-
Maps between the regular parts of two flat covers extend over the singular points.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.AffineMap
import Canon.Lemmas.Surface.FlatCover.Entire
import Canon.Lemmas.Surface.FlatCover.Lines
import Canon.Lemmas.Surface.FlatCover.StepSet

/-!
# Extension over the singular points

A map between the regular parts of two flat covers which is linear in natural coordinates, has an
inverse of the same kind and commutes with the deck group carries the prongs of a special point to
prongs of one special point, and no singular point to a cusp.  So it extends over the singular
points.

* `FurtherTheorems.PseudoAnosov.CarriesLeaves`: maps which carry leaf segments to leaf segments.
* `FurtherTheorems.PseudoAnosov.exists_homeomorph_extension`: the extension.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' : FlatCover G X} {a b : ℝ} {h h' : X → X}

/-- The map `h` is continuous at the regular points of `D'`, where its values are regular for `D`,
and carries the leaf segments of `D'` to those of `D`, stretched by `a` and `b`. -/
structure CarriesLeaves (D D' : FlatCover G X) (a b : ℝ) (h : X → X) : Prop where
  continuousAt : ∀ x, (∀ q, D'.point q ≠ some x) → ContinuousAt h x
  point_ne : ∀ x, (∀ q, D'.point q ≠ some x) → ∀ q, D.point q ≠ some (h x)
  hseg : ∀ g s, D'.IsHSeg g s → D.IsHSeg (fun t => h (g (t / a))) ((a * ·) '' s)
  vseg : ∀ g s, D'.IsVSeg g s → D.IsVSeg (fun t => h (g (t / b))) ((b * ·) '' s)

/-- The description by leaf segments with the foliations exchanged. -/
theorem CarriesLeaves.rotate (H : CarriesLeaves D D' a b h) :
    CarriesLeaves D.rotate D'.rotate b a h where
  continuousAt := H.continuousAt
  point_ne := H.point_ne
  hseg g s hg := by
    have e : (b * ·) '' (-s) = -((b * ·) '' s) := by
      rw [← image_neg_eq_neg, ← image_neg_eq_neg, image_image, image_image]
      simp
    have := H.vseg _ _ (isHSeg_rotate.1 hg)
    rw [e] at this
    exact isHSeg_rotate.2 (by simpa [neg_div] using this)
  vseg g s hg := isVSeg_rotate.2 (H.hseg g s (isVSeg_rotate.1 hg))

/-- **Maps which are linear in natural coordinates carry leaf segments to leaf segments.** -/
theorem carriesLeaves_of_isAffineAt (ha : 0 < a) (hb : 0 < b)
    (reg : ∀ x, (∀ q, D'.point q ≠ some x) → ∀ q, D.point q ≠ some (h x))
    (H : ∀ x, (∀ q, D'.point q ≠ some x) → IsAffineAt D D' a b h x) :
    CarriesLeaves D D' a b h where
  continuousAt x hx := (H x hx).continuousAt ha hb
  point_ne := reg
  hseg _ _ hg := IsAffineAt.isHSeg ha hb hg (fun _ ht => H _ (hg.point_ne ht))
    (forall_mem_image.2 fun _ ht => by simpa [mul_div_cancel_left₀ _ ha.ne'] using ht)
  vseg _ _ hg := IsAffineAt.isVSeg ha hb hg
    (fun t ht => H _ (by simpa using point_ne_of_isNatural hg (mem_image_of_mem _ ht)))
    (forall_mem_image.2 fun _ ht => by simpa [mul_div_cancel_left₀ _ hb.ne'] using ht)

/-- The even quarters have horizontal edges. -/
theorem isHSeg_quarter (D : FlatCover G X) (q : D.Special) (j : ℤ) :
    D.IsHSeg (fun t => D.quarter q (2 * j) t) (Ioo 0 D.radius) := by
  refine (isHSeg_comp (D.isNatural_halfMap q j) 1 0 (s := Ioo 0 D.radius) fun t ht => ?_).congr
    fun t ht => ?_
  · refine ⟨by simp, by simpa using ht.1.ne', by simpa [abs_of_pos ht.1] using ht.2⟩
  · simpa using D.halfMap_ofReal q j ht.1.le

/-- An edge of a quarter does not tend to a regular point. -/
theorem not_tendsto_quarter [T2Space X] (D : FlatCover G X) (q : D.Special) (k : ℤ) {x : X}
    (hx : ∀ q, D.point q ≠ some x) :
    ¬ Tendsto (fun t : ℝ => D.quarter q k t) (𝓝[>] 0) (𝓝 x) := fun h => by
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ∈ quarterDisc D.radius := by
    filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with t ht using ofReal_mem_quarterDisc ht
  have hlim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[quarterDisc D.radius] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) hmem
  rcases hq : D.point q with _ | y
  · obtain ⟨u, -, hu0, hu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have hu' : Tendsto u atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (.of_forall hu0)
    obtain ⟨s, hs, hK⟩ := D.eventually_notMem_compact q hq _ (h.comp hu').isCompact_insert_range
    obtain ⟨n, hn⟩ := (hu'.eventually (Ioo_mem_nhdsGT hs)).exists
    exact hK k _ (ofReal_mem_quarterDisc hn) (mem_insert_of_mem _ ⟨n, rfl⟩)
  · exact hx q (tendsto_nhds_unique ((D.tendsto_point q y hq k).comp hlim) h ▸ hq)

/-- **Prongs go to prongs.** -/
theorem CarriesLeaves.exists_quarter_eq [T2Space X] (ha : 0 < a) (H : CarriesLeaves D D' a b h)
    (H' : CarriesLeaves D' D a⁻¹ b⁻¹ h') (hl : ∀ x, (∀ q, D'.point q ≠ some x) → h' (h x) = x)
    (q' : D'.Special) (j : ℤ) : ∃ q k, ∀ᶠ t : ℝ in 𝓝[>] 0,
      h (D'.quarter q' (2 * j) (t / a : ℝ)) = D.quarter q k t := by
  have hr := D'.radius_pos
  set c := a * (D'.radius / 2)
  have hc : 0 < c := by positivity
  have hg : D.IsHSeg (fun t => h (D'.quarter q' (2 * j) ((c - t) / a : ℝ))) (Ico 0 c) := by
    refine (H.hseg _ _ (isHSeg_quarter D' q' j)).comp_const_sub c fun t ht => ?_
    refine ⟨(c - t) / a, ⟨div_pos (by linarith [ht.2]) ha, ?_⟩, by field_simp⟩
    rw [div_lt_iff₀ ha]
    simp only [c]
    nlinarith [ht.1]
  rcases hg.extends_or_germ hc with ⟨T', hT', g', hg', he⟩ | ⟨q, k, hqk⟩
  · have hcT : c ∈ Ico 0 T' := ⟨hc.le, hT'⟩
    refine absurd ?_ (not_tendsto_quarter D' q' (2 * j) (H'.point_ne _ (hg'.point_ne hcT)))
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (D'.radius / 2) := Ioo_mem_nhdsGT (half_pos hr)
    have hIco : ∀ t ∈ Ioo 0 (D'.radius / 2), c - a * t ∈ Ico 0 c := fun t ht =>
      ⟨by simp only [c]; nlinarith [ht.2], by nlinarith [ht.1]⟩
    have hlim : Tendsto (fun t => c - a * t) (𝓝[>] 0) (𝓝[Ico 0 T'] c) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) 0 c (by simp)).mono_left nhdsWithin_le_nhds)
        (hsmall.mono fun t ht => ⟨(hIco t ht).1, (hIco t ht).2.trans hT'⟩)
    refine (((H'.continuousAt _ (hg'.point_ne hcT)).tendsto.comp
      (hg'.continuousOn.continuousWithinAt hcT)).comp hlim).congr' ?_
    filter_upwards [hsmall] with t ht
    have hq : D'.quarter q' (2 * j) ((c - (c - a * t)) / a : ℝ) = D'.quarter q' (2 * j) t := by
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ ha.ne']
    rw [Function.comp_apply, Function.comp_apply, he (hIco t ht)]
    show h' (h (D'.quarter q' (2 * j) ((c - (c - a * t)) / a : ℝ))) = _
    rw [hq]
    exact hl _ fun q'' h'' => D'.quarter_ne_point q' _
      (ofReal_mem_quarterDisc ⟨ht.1, ht.2.trans (half_lt_self hr)⟩) h'' rfl
  · exact ⟨q, k, by simpa using hqk⟩

/-- The star of a special point without its centre. -/
def puncturedStar (D : FlatCover G X) (q : D.Special) (r : ℝ) : Set X :=
  ⋃ k, D.quarter q k '' quarterDisc r

/-- A smaller star lies in a larger one. -/
theorem puncturedStar_mono (D : FlatCover G X) (q : D.Special) {r s : ℝ} (h : r ≤ s) :
    puncturedStar D q r ⊆ puncturedStar D q s :=
  iUnion_mono fun _ => image_mono (quarterDisc_mono h)

/-- Half stars lie in the star. -/
theorem halfMap_mem_puncturedStar {q : D.Special} {j : ℤ} {r : ℝ} (hr : r ≤ D.radius) {w : ℂ}
    (hw : w ∈ halfDisc r) : D.halfMap q j w ∈ puncturedStar D q r := by
  obtain ⟨k, z, hz, hn, e⟩ := exists_halfMap_eq_quarter q j
    (show w ∈ halfDisc D.radius from ⟨hw.1, hw.2.1, hw.2.2.trans_le hr⟩)
  have := e 1 one_pos le_rfl
  rw [ofReal_one, one_mul, one_mul] at this
  exact mem_iUnion.2 ⟨k, z, ⟨hz.1, hz.2.1, hz.2.2.1, hn ▸ hw.2.2⟩, this.symm⟩

/-- The stars do not change when the foliations are exchanged. -/
theorem puncturedStar_rotate (D : FlatCover G X) (q : D.Special) (r : ℝ) :
    puncturedStar D.rotate q r = puncturedStar D q r :=
  (Equiv.subRight (1 : ℤ)).surjective.iUnion_comp fun k => D.quarter q k '' quarterDisc r

/-- Different stars are disjoint. -/
theorem eq_of_mem_puncturedStar {q q' : D.Special} {r r' : ℝ} (hr : r ≤ D.radius)
    (hr' : r' ≤ D.radius) {x : X} (hx : x ∈ puncturedStar D q r) (hx' : x ∈ puncturedStar D q' r') :
    q = q' := by
  obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨k', z', hz', e⟩ := mem_iUnion.1 hx'
  exact (quarter_eq_quarter (quarterDisc_mono hr hz) (quarterDisc_mono hr' hz') e.symm).1

/-- A horizontal segment leads from a star to a slightly larger one. -/
theorem mem_puncturedStar_of_hseg [T2Space X] {q : D.Special} {s l r : ℝ} (hl : 0 ≤ l)
    (hlr : s + l ≤ r) (hr : r ≤ D.radius) {g : ℝ → X} (hg : D.IsHSeg g (Icc 0 l))
    (h0 : g 0 ∈ puncturedStar D q s) : g l ∈ puncturedStar D q r := by
  obtain ⟨k, z, hz, e⟩ := mem_iUnion.1 h0
  obtain ⟨j, hj⟩ := hg.exists_halfMap (left_mem_Icc.2 hl) (by linarith) hz e hlr hr
  obtain ⟨w, hw, e'⟩ := hj l (right_mem_Icc.2 hl)
  exact e' ▸ halfMap_mem_puncturedStar hr hw

/-- A vertical segment leads from a star to a slightly larger one. -/
theorem mem_puncturedStar_of_vseg [T2Space X] {q : D.Special} {s l r : ℝ} (hl : 0 ≤ l)
    (hlr : s + l ≤ r) (hr : r ≤ D.radius) {g : ℝ → X} (hg : D.IsVSeg g (Icc 0 l))
    (h0 : g 0 ∈ puncturedStar D q s) : g l ∈ puncturedStar D q r := by
  rw [← puncturedStar_rotate] at h0 ⊢
  refine mem_puncturedStar_of_hseg (D := D.rotate) hl hlr hr (isHSeg_rotate.2 ?_) h0
  simpa using hg.comp_affine (-1) 0 (s' := -Icc 0 l) fun t ht => by simpa using mem_neg.1 ht

/-- **The image of a half star** lies near the special point at the end of the image of its
vertical prong. -/
theorem CarriesLeaves.exists_halfMap_mem [T2Space X] (ha : 0 < a) (hb : 0 < b)
    (H : CarriesLeaves D D' a b h) {q' : D'.Special} {j : ℤ} {q : D.Special} {k : ℤ}
    (hqk : ∀ᶠ t : ℝ in 𝓝[>] 0, h (D'.quarter q' (2 * j + 1) (t / b : ℝ)) = D.quarter q k t) {r : ℝ}
    (hr : 0 < r) (hrD : r ≤ D.radius) :
    ∃ ε > 0, ∀ w ∈ halfDisc ε, h (D'.halfMap q' j w) ∈ puncturedStar D q r := by
  obtain ⟨δ, hδ, hqδ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one (0 : ℝ))).1 hqk
  have hr' := D'.radius_pos
  have sgn : ∀ x : ℝ, ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) * |x| = x := fun x => by
    rcases le_or_gt 0 x with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_neg h]⟩
  -- the points above the horizontal edges
  have hup : ∀ ε > 0, ε ≤ D'.radius → b * ε ≤ δ → b * ε + a * ε ≤ D.radius → ∀ w ∈ halfDisc ε,
      0 < w.im → h (D'.halfMap q' j w) ∈ puncturedStar D q (b * ε + a * ε) := by
    intro ε hε hεr hεδ hεD w hw him
    obtain ⟨σ, hσ⟩ := sgn w.re
    have hσ1 : |((σ : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have hre := (abs_re_le_norm w).trans_lt hw.2.2
    have himε := ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt hw.2.2
    have hg : D'.IsHSeg (fun t => D'.halfMap q' j (((σ : ℤ) : ℂ) * t + w.im * I))
        (Icc 0 |w.re|) := by
      refine isHSeg_comp (D'.isNatural_halfMap q' j) σ _ fun t ht => ⟨by simpa using him.le,
        fun h0 => him.ne' (by simpa using congrArg im h0), ?_⟩
      have e : ((σ : ℤ) : ℂ) * t + w.im * I = (((σ : ℤ) * t : ℝ) : ℂ) + w.im * I := by
        push_cast
        rfl
      show ‖((σ : ℤ) : ℂ) * t + w.im * I‖ < _
      rw [e, norm_add_mul_I]
      refine (Real.sqrt_le_sqrt ?_).trans_lt (((norm_add_mul_I _ _).symm.trans_lt
        ((congrArg norm (re_add_im w)).trans_lt hw.2.2)).trans_le hεr)
      refine add_le_add_left (sq_le_sq.2 ?_) _
      rw [abs_mul, hσ1, one_mul, abs_of_nonneg ht.1]
      exact ht.2
    have hh := H.hseg _ _ hg
    rw [image_mul_left_Icc' ha, mul_zero] at hh
    have := mem_puncturedStar_of_hseg (q := q) (s := b * ε) (r := b * ε + a * ε) (by positivity)
      (by nlinarith) hεD hh ?_
    · rw [mul_div_cancel_left₀ _ ha.ne'] at this
      convert this
      rw [← ofReal_intCast, ← ofReal_mul, hσ, re_add_im]
    · have hb1 : h (D'.quarter q' (2 * j + 1) (b * w.im / b : ℝ)) = D.quarter q k (b * w.im : ℝ) :=
        hqδ (show b * w.im ∈ Ioo 0 δ from ⟨by positivity, by nlinarith⟩)
      have hy : (w.im : ℂ) * I ∈ halfDisc D'.radius := ⟨by simpa using him.le,
        mul_ne_zero (ofReal_ne_zero.2 him.ne') I_ne_zero, by
          simpa [abs_of_pos him] using himε.trans_le hεr⟩
      have h1 := D'.halfMap_of_re_nonpos (q := q') (j := j) hy (by simp)
      rw [mul_div_cancel_right₀ _ I_ne_zero] at h1
      rw [mul_div_cancel_left₀ _ hb.ne', ← h1] at hb1
      refine mem_iUnion.2 ⟨k, (b * w.im : ℝ),
        ofReal_mem_quarterDisc ⟨by positivity, by nlinarith⟩, ?_⟩
      rw [← hb1]
      simp
  obtain ⟨ε, hε, h1, h2, h3⟩ : ∃ ε > 0, 2 * ε ≤ D'.radius ∧ b * (2 * ε) ≤ δ ∧
      b * (2 * ε) + a * (2 * ε) + b * ε ≤ r := by
    refine ⟨min (D'.radius / 2) (min (δ / (2 * b)) (r / (3 * b + 2 * a))), by
      have : 0 < δ := hδ
      positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (D'.radius / 2) (min (δ / (2 * b)) (r / (3 * b + 2 * a)))]
    · have h4 := (min_le_right (D'.radius / 2) (min (δ / (2 * b)) (r / (3 * b + 2 * a)))).trans
        (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
    · have h4 := (min_le_right (D'.radius / 2) (min (δ / (2 * b)) (r / (3 * b + 2 * a)))).trans
        (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
  have hbε : 0 < b * ε := by positivity
  refine ⟨ε, hε, fun w hw => ?_⟩
  have hlarge := hup (2 * ε) (by positivity) h1 h2 (by linarith)
  rcases hw.1.lt_or_eq with him | him
  · exact puncturedStar_mono D q (by linarith)
      (hlarge w ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩ him)
  -- the horizontal edges are reached by vertical segments
  have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hx : |w.re| < ε := (abs_re_le_norm w).trans_lt hw.2.2
  have hx0 : w.re ≠ 0 := fun h0 => hw.2.1 (by rw [hw', h0, ofReal_zero])
  have hmem : ∀ t ∈ Icc 0 |w.re|, (w.re : ℂ) + (|w.re| - t : ℝ) * I ∈ halfDisc (2 * ε) :=
    fun t ht => by
      refine ⟨by simpa using ht.2, fun h0 => hx0 (by simpa using congrArg re h0),
        (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
      have h4 : |(|w.re| - t)| ≤ |w.re| := by
        rw [abs_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
      simp
      linarith
  have hg : D'.IsVSeg (fun t => D'.halfMap q' j (((-1 : ℤˣ) : ℤ) * (t * I) +
      ((w.re : ℂ) + |w.re| * I))) (Icc 0 |w.re|) := by
    refine isVSeg_comp (D'.isNatural_halfMap q' j) (-1) _ fun t ht => ?_
    have h5 := hmem t ht
    have e : (((-1 : ℤˣ) : ℤ) : ℂ) * (t * I) + ((w.re : ℂ) + |w.re| * I) =
        (w.re : ℂ) + (|w.re| - t : ℝ) * I := by push_cast; ring
    show (((-1 : ℤˣ) : ℤ) : ℂ) * (t * I) + ((w.re : ℂ) + |w.re| * I) ∈ _
    rw [e]
    exact ⟨h5.1, h5.2.1, h5.2.2.trans_le h1⟩
  have hh := H.vseg _ _ hg
  rw [image_mul_left_Icc' hb, mul_zero] at hh
  have := mem_puncturedStar_of_vseg (q := q) (s := b * (2 * ε) + a * (2 * ε)) (r := r)
    (by positivity) (by nlinarith) hrD hh ?_
  · rw [mul_div_cancel_left₀ _ hb.ne'] at this
    convert this
    rw [hw']
    push_cast
    simp
  · have h6 := hlarge _ (hmem 0 (left_mem_Icc.2 (abs_nonneg _))) (by simpa using hx0)
    convert h6 using 2
    simp

/-- **The special point at the end of the image of a star.** -/
theorem CarriesLeaves.exists_special [T2Space X] (ha : 0 < a) (hb : 0 < b)
    (H : CarriesLeaves D D' a b h) (H' : CarriesLeaves D' D a⁻¹ b⁻¹ h')
    (hl : ∀ x, (∀ q, D'.point q ≠ some x) → h' (h x) = x) (q' : D'.Special) :
    ∃ q, (∃ k' k, ∀ᶠ t : ℝ in 𝓝[>] 0, h (D'.quarter q' k' (t / b : ℝ)) = D.quarter q k t) ∧
      ∀ k, ∀ r > 0, r ≤ D.radius → ∃ ε > 0, ∀ z ∈ quarterDisc ε,
        h (D'.quarter q' k z) ∈ puncturedStar D q r := by
  have hprong : ∀ j : ℤ, ∃ q k, ∀ᶠ t : ℝ in 𝓝[>] 0,
      h (D'.quarter q' (2 * j + 1) (t / b : ℝ)) = D.quarter q k t := fun j => by
    obtain ⟨q, k, hqk⟩ := H.rotate.exists_quarter_eq hb H'.rotate hl q' (j + 1)
    refine ⟨q, k - 1, ?_⟩
    have e : D'.rotate.quarter q' (2 * (j + 1)) = D'.quarter q' (2 * j + 1) := by
      show D'.quarter q' (2 * (j + 1) - 1) = _
      ring_nf
    rw [e] at hqk
    exact hqk
  choose q k hqk using hprong
  have hr' := D'.radius_pos
  have hstar : ∀ j, ∀ r > 0, r ≤ D.radius → ∃ ε > 0, ε ≤ D'.radius ∧ ∀ w ∈ halfDisc ε,
      h (D'.halfMap q' j w) ∈ puncturedStar D (q j) r := fun j r hr hrD => by
    obtain ⟨ε, hε, h1⟩ := H.exists_halfMap_mem ha hb (hqk j) hr hrD
    exact ⟨min ε D'.radius, lt_min hε hr', min_le_right _ _, fun w hw =>
      h1 w ⟨hw.1, hw.2.1, hw.2.2.trans_le (min_le_left _ _)⟩⟩
  -- neighbouring half stars go to the same star
  have hper : Function.Periodic q 1 := fun j => by
    obtain ⟨ε₁, hε₁, hεr, h1⟩ := hstar j D.radius D.radius_pos le_rfl
    obtain ⟨ε₂, hε₂, -, h2⟩ := hstar (j + 1) D.radius D.radius_pos le_rfl
    set t := min ε₁ ε₂ / 2
    have ht : 0 < t := half_pos (lt_min hε₁ hε₂)
    have ht1 : t < ε₁ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left _ _)
    have ht2 : t < ε₂ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right _ _)
    have h3 := h1 (-(t : ℂ)) ⟨by simp, by simpa using ht.ne', by simpa [abs_of_pos ht] using ht1⟩
    have h4 := h2 t ⟨by simp, by simpa using ht.ne', by simpa [abs_of_pos ht] using ht2⟩
    rw [D'.halfMap_neg_ofReal q' j ht (ht1.trans_le hεr), show 2 * j + 2 = 2 * (j + 1) by ring,
      ← D'.halfMap_ofReal q' (j + 1) ht.le] at h3
    exact eq_of_mem_puncturedStar le_rfl le_rfl h4 h3
  have hq : ∀ j, q j = q 0 := fun j => by simpa using hper.int_mul_eq j
  refine ⟨q 0, ⟨_, _, hqk 0⟩, fun k r hr hrD => ?_⟩
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · obtain ⟨ε, hε, -, h1⟩ := hstar j r hr hrD
    refine ⟨ε, hε, fun z hz => ?_⟩
    have := h1 z ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩
    rwa [halfMap, if_pos hz.1, hq] at this
  · obtain ⟨ε, hε, hεr, h1⟩ := hstar j r hr hrD
    refine ⟨ε, hε, fun z hz => ?_⟩
    have hw : z * I ∈ halfDisc ε :=
      ⟨by simpa using hz.1, mul_ne_zero hz.2.2.1 I_ne_zero, by simpa using hz.2.2.2⟩
    have := h1 _ hw
    rwa [D'.halfMap_of_re_nonpos ⟨hw.1, hw.2.1, hw.2.2.trans_le hεr⟩ (by simpa using hz.2.1),
      mul_div_cancel_right₀ _ I_ne_zero, hq] at this

/-- **A cusp is fixed by a deck transformation.** -/
theorem exists_smul_quarter_of_cusp [T2Space X] (D : FlatCover G X) {q : D.Special}
    (hq : D.point q = none) : ∃ γ : G, γ ≠ 1 ∧ ∃ k k', ∀ z ∈ quarterDisc D.radius,
      γ • D.quarter q k z = D.quarter q k' z := by
  obtain ⟨F, hF, hFq⟩ := D.exists_finite_quarters
  choose γ p hp hγ using hFq q
  obtain ⟨k, -, k', -, hkk, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (fun k _ => hp k) hF
  have key : ∀ z ∈ quarterDisc D.radius, ((γ k')⁻¹ * γ k) • D.quarter q k z = D.quarter q k' z :=
    fun z hz => by rw [mul_smul, hγ k z hz, e, ← hγ k' z hz, inv_smul_smul]
  refine ⟨(γ k')⁻¹ * γ k, fun h1 => hkk ?_, k, k', key⟩
  have hz : ((D.radius / 2 : ℝ) : ℂ) ∈ quarterDisc D.radius :=
    ofReal_mem_quarterDisc ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩
  have h2 := key _ hz
  rw [h1, one_smul] at h2
  have hpos : 0 < ((D.radius / 2 : ℝ) : ℂ).re := by simpa using D.radius_pos
  obtain ⟨-, -, h3⟩ := D.quarter_injective q q k k' _ _ hz hz hpos hpos h2
  rw [(D.period_eq_zero_iff q).2 hq, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at h3
  exact h3.symm

/-- Around a singular point a property which holds in each quarter near its end holds in a star. -/
theorem exists_forall_quarter (D : FlatCover G X) {q : D.Special} {x : X} (hq : D.point q = some x)
    {P : X → Prop} (h : ∀ k, ∃ ε > 0, ∀ z ∈ quarterDisc ε, P (D.quarter q k z)) :
    ∃ ε > 0, ε < D.radius ∧ ∀ y ∈ puncturedStar D q ε, P y := by
  have hp : 0 < (D.period q : ℤ) := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [(D.period_eq_zero_iff q).1 h0] at hq
    exact Option.some_ne_none x hq.symm
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin (D.period q), ∀ z ∈ quarterDisc ε,
      P (D.quarter q i z) := eventually_all.2 fun i => by
    obtain ⟨ε, hε, h1⟩ := h i
    filter_upwards [Ioo_mem_nhdsGT hε] with ε' hε' z hz using h1 z (quarterDisc_mono hε'.2.le hz)
  obtain ⟨ε, h1, hε⟩ := (hev.and (Ioo_mem_nhdsGT D.radius_pos)).exists
  refine ⟨ε, hε.1, hε.2, fun y hy => ?_⟩
  obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hy
  have hm := Int.emod_lt_of_pos k hp
  have hm0 := Int.emod_nonneg k hp.ne'
  have hk : D.quarter q k = D.quarter q ((k % (D.period q : ℤ)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hm0]
    exact quarter_eq_of_dvd q ⟨k / D.period q, by
      have := Int.emod_add_mul_ediv k (D.period q : ℤ); linarith⟩
  rw [hk]
  exact h1 ⟨(k % (D.period q : ℤ)).toNat, by omega⟩ z hz

/-- **A singular point does not go to a cusp**, and the map tends to a singular point there. -/
theorem CarriesLeaves.exists_tendsto [T2Space X] (ha : 0 < a) (hb : 0 < b)
    (H : CarriesLeaves D D' a b h) (H' : CarriesLeaves D' D a⁻¹ b⁻¹ h')
    (hl : ∀ x, (∀ q, D'.point q ≠ some x) → h' (h x) = x)
    (hr : ∀ x, (∀ q, D.point q ≠ some x) → h (h' x) = x)
    (hcomm : ∀ (γ : G) x, (∀ q, D'.point q ≠ some x) → h (γ • x) = γ • h x) {q' : D'.Special}
    {x : X} (hx : D'.point q' = some x) :
    ∃ p, (∃ q, D.point q = some p) ∧ Tendsto h (𝓝[≠] x) (𝓝 p) := by
  obtain ⟨q, ⟨k', k, hkk⟩, hstar⟩ := H.exists_special ha hb H' hl q'
  rcases hq : D.point q with _ | p
  · exfalso
    have hD := D.radius_pos
    have hD' := D'.radius_pos
    have hIoo : ∀ {c : ℝ}, 0 < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 c := fun hc => Ioo_mem_nhdsGT hc
    obtain ⟨q'', -, hstar'⟩ := H'.exists_special (inv_pos.2 ha) (inv_pos.2 hb)
      (by simpa using H) hr q
    -- the star of the cusp goes back to the star of the singular point
    obtain rfl : q' = q'' := by
      obtain ⟨ε, hε, h1⟩ := hstar' k _ hD' le_rfl
      obtain ⟨t, ht, ht1, ht2⟩ := (hkk.and ((hIoo (by positivity : 0 < b * D'.radius)).and
        (hIoo hε))).exists
      have hz : ((t / b : ℝ) : ℂ) ∈ quarterDisc D'.radius := ofReal_mem_quarterDisc
        ⟨div_pos ht1.1 hb, (div_lt_iff₀' hb).2 ht1.2⟩
      have h2 := h1 t (ofReal_mem_quarterDisc ht2)
      rw [← ht, hl _ fun q'' h'' => D'.quarter_ne_point q' k' hz h'' rfl] at h2
      exact eq_of_mem_puncturedStar le_rfl le_rfl (mem_iUnion.2 ⟨k', _, hz, rfl⟩) h2
    obtain ⟨γ, hγ, k₁, k₂, hγk⟩ := exists_smul_quarter_of_cusp D hq
    obtain ⟨ε₁, hε₁, h1⟩ := hstar' k₁ _ hD' le_rfl
    obtain ⟨ε₂, hε₂, h2⟩ := hstar' k₂ _ hD' le_rfl
    obtain ⟨t, ht, ht1, ht2⟩ := ((hIoo hD).and ((hIoo hε₁).and (hIoo hε₂))).exists
    have h3 := h1 t (ofReal_mem_quarterDisc ht1)
    set y := D.quarter q k₁ t
    have hy : ∀ q, D.point q ≠ some y := fun q'' h'' =>
      D.quarter_ne_point q k₁ (ofReal_mem_quarterDisc ht) h'' rfl
    have hy' := H'.point_ne y hy
    have h4 : γ • h' y ∈ puncturedStar D' q' D'.radius := by
      rw [← hl _ (point_ne_smul hy' γ), hcomm γ _ hy', hr y hy, hγk t (ofReal_mem_quarterDisc ht)]
      exact h2 t (ofReal_mem_quarterDisc ht2)
    obtain ⟨m, z, hz, e⟩ := mem_iUnion.1 h3
    obtain ⟨q₂, n, -, hq₂, h5⟩ := D'.smul_quarter γ q'
    rw [← e, h5 m z hz] at h4
    obtain rfl := eq_of_mem_puncturedStar le_rfl le_rfl h4 (mem_iUnion.2 ⟨m + n, z, hz, rfl⟩)
    rw [hx, Option.map_some, Option.some_inj] at hq₂
    exact hγ (D.eq_one_of_smul_eq hq₂.symm)
  refine ⟨p, ⟨q, hq⟩, fun O hO => ?_⟩
  obtain ⟨r, hr0, hrD, hrO⟩ := exists_forall_quarter D hq (P := (· ∈ O)) fun k => by
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (D.tendsto_point q p hq k hO)
    exact ⟨min ε D.radius, lt_min hε D.radius_pos, fun z hz =>
      h1 ⟨mem_ball_zero_iff.2 (hz.2.2.2.trans_le (min_le_left _ _)),
        quarterDisc_mono (min_le_right _ _) hz⟩⟩
  obtain ⟨ε, hε, hεD, h1⟩ := exists_forall_quarter D' hx (P := fun y => h y ∈ puncturedStar D q r)
    fun k => hstar k r hr0 hrD.le
  rw [mem_map]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (D'.mem_nhds_point q' x hx ε ⟨hε, hεD⟩),
    self_mem_nhdsWithin] with y hy hyx
  exact hrO _ (h1 y (hy.resolve_left hyx))

/-- The map extends continuously over the singular points. -/
theorem CarriesLeaves.exists_continuous [T2Space X] (ha : 0 < a) (hb : 0 < b)
    (H : CarriesLeaves D D' a b h) (H' : CarriesLeaves D' D a⁻¹ b⁻¹ h')
    (hl : ∀ x, (∀ q, D'.point q ≠ some x) → h' (h x) = x)
    (hr : ∀ x, (∀ q, D.point q ≠ some x) → h (h' x) = x)
    (hcomm : ∀ (γ : G) x, (∀ q, D'.point q ≠ some x) → h (γ • x) = γ • h x) :
    ∃ K : X → X, Continuous K ∧ ∀ x, (∀ q, D'.point q ≠ some x) → K x = h x := by
  have hlim : ∀ x, ∃ p, (∃ q, D'.point q = some x) → Tendsto h (𝓝[≠] x) (𝓝 p) := fun x => by
    by_cases hx : ∃ q, D'.point q = some x
    · obtain ⟨q, hq⟩ := hx
      exact (H.exists_tendsto ha hb H' hl hr hcomm hq).imp fun p hp _ => hp.2
    · exact ⟨x, fun h => absurd h hx⟩
  choose p hp using hlim
  classical
  refine ⟨fun x => if ∃ q, D'.point q = some x then p x else h x,
    continuous_iff_continuousAt.2 fun x => ?_, fun x hx => if_neg (by simpa using hx)⟩
  by_cases hx : ∃ q, D'.point q = some x
  · rw [continuousAt_iff_punctured_nhds, if_pos hx]
    refine (hp x hx).congr' ?_
    obtain ⟨q, hq⟩ := hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (D'.mem_nhds_point q x hq (D'.radius / 2)
      ⟨half_pos D'.radius_pos, half_lt_self D'.radius_pos⟩), self_mem_nhdsWithin] with y hy hyx
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 (hy.resolve_left hyx)
    refine (if_neg ?_).symm
    rintro ⟨q', hq'⟩
    exact D'.quarter_ne_point q k (quarterDisc_mono (half_le_self D'.radius_pos.le) hz) hq' rfl
  · have hx' : ∀ q, D'.point q ≠ some x := by simpa using hx
    obtain ⟨e, he, hxe⟩ := D'.exists_chart x hx'
    refine (H.continuousAt x hx').congr ?_
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    refine (if_neg ?_).symm
    rintro ⟨q', hq'⟩
    exact D'.notMem_source q' y hq' e he hy

/-- **Extension over the singular points.** Two maps between the regular parts of two flat covers
which are inverse to each other, linear in natural coordinates and commute with the deck group
extend to a homeomorphism. -/
theorem exists_homeomorph_extension [T2Space X] (ha : 0 < a) (hb : 0 < b)
    (reg : ∀ x, (∀ q, D'.point q ≠ some x) → ∀ q, D.point q ≠ some (h x))
    (aff : ∀ x, (∀ q, D'.point q ≠ some x) → IsAffineAt D D' a b h x)
    (reg' : ∀ x, (∀ q, D.point q ≠ some x) → ∀ q, D'.point q ≠ some (h' x))
    (aff' : ∀ x, (∀ q, D.point q ≠ some x) → IsAffineAt D' D a⁻¹ b⁻¹ h' x)
    (hl : ∀ x, (∀ q, D'.point q ≠ some x) → h' (h x) = x)
    (hr : ∀ x, (∀ q, D.point q ≠ some x) → h (h' x) = x)
    (hcomm : ∀ (γ : G) x, (∀ q, D'.point q ≠ some x) → h (γ • x) = γ • h x) :
    ∃ H : X ≃ₜ X, ∀ x, (∀ q, D'.point q ≠ some x) → H x = h x := by
  have H := carriesLeaves_of_isAffineAt ha hb reg aff
  have H' := carriesLeaves_of_isAffineAt (inv_pos.2 ha) (inv_pos.2 hb) reg' aff'
  have hcomm' : ∀ (γ : G) x, (∀ q, D.point q ≠ some x) → h' (γ • x) = γ • h' x := fun γ x hx => by
    rw [← hl _ (point_ne_smul (reg' x hx) γ), hcomm γ _ (reg' x hx), hr x hx]
  obtain ⟨K, hK, hKh⟩ := H.exists_continuous ha hb H' hl hr hcomm
  obtain ⟨K', hK', hKh'⟩ := H'.exists_continuous (inv_pos.2 ha) (inv_pos.2 hb) (by simpa using H)
    hr hl hcomm'
  -- a continuous map which is the identity at the regular points is the identity
  have key : ∀ (E : FlatCover G X) (K : X → X), Continuous K →
      (∀ x, (∀ q, E.point q ≠ some x) → K x = x) → ∀ x, K x = x := fun E K hK h x => by
    by_cases hx : ∀ q, E.point q ≠ some x
    · exact h x hx
    push Not at hx
    obtain ⟨q, hq⟩ := hx
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ∈ quarterDisc E.radius := by
      filter_upwards [Ioo_mem_nhdsGT E.radius_pos] with t ht using ofReal_mem_quarterDisc ht
    have hlim : Tendsto (fun t : ℝ => E.quarter q 0 t) (𝓝[>] 0) (𝓝 x) :=
      (E.tendsto_point q x hq 0).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) hmem)
    refine tendsto_nhds_unique ((hK.tendsto x).comp hlim) (hlim.congr' ?_)
    filter_upwards [hmem] with t ht
    exact (h _ fun q' hq' => E.quarter_ne_point q 0 ht hq' rfl).symm
  refine ⟨⟨⟨K, K', key D' _ (hK'.comp hK) fun x hx => ?_, key D _ (hK.comp hK') fun x hx => ?_⟩,
    hK, hK'⟩, hKh⟩
  · rw [hKh x hx, hKh' _ (reg x hx), hl x hx]
  · rw [hKh' x hx, hKh _ (reg' x hx), hr x hx]

end FurtherTheorems.PseudoAnosov
