import Canon.Lemmas.Links2.Proofs.RibbonLevel.Walls
import Canon.Lemmas.Links2.RibbonSlices.Strands

/-!
# Slices directly above each other

When a coloured ribbon graph is cut by horizontal planes into slices, there may be layers of
parallel strands below, between and above the slices.  Such a layer can be joined to the slice above
it, and a slice can end a little lower.  So the planes can be chosen such that the first slice
begins at the lowest plane and the others begin where the first one ends (`isSliced_cons_iff`).
-/

open CategoryTheory RibbonGraphB Set Topology
open Published2.RibbonSlices

universe v u

namespace Published2.Links.RibbonSlices

/-- A wall between two compact sets of the plane can be chosen through every point that lies between
them. -/
theorem exists_wall_through {K L : Set (ℝ × ℝ)} (hK : IsCompact K) (hL : IsCompact L)
    (h : ∀ p ∈ K, ∀ q ∈ L, p.1 = q.1 → p.2 < q.2) {x y : ℝ} (h1 : ∀ p ∈ K, p.1 = x → p.2 < y)
    (h2 : ∀ q ∈ L, q.1 = x → y < q.2) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ p ∈ K, p.2 < f p.1) ∧ (∀ q ∈ L, f q.1 < q.2) ∧ f x = y := by
  obtain ⟨f, hf, hfK, hfL⟩ := RibbonLevel.exists_wall hK hL h
  set B : Set ℝ := Prod.fst '' (K ∩ {p | y ≤ p.2}) ∪ Prod.fst '' (L ∩ {q | q.2 ≤ y}) with hB
  have hBc : IsClosed B :=
    ((hK.inter_right (isClosed_le continuous_const continuous_snd)).image
      continuous_fst).isClosed.union
    ((hL.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst).isClosed
  have hx : Disjoint B {x} := by
    rw [disjoint_singleton_right]
    rintro (⟨p, ⟨hp, hy⟩, hpx⟩ | ⟨q, ⟨hq, hy⟩, hqx⟩)
    exacts [(h1 p hp hpx).not_ge hy, (h2 q hq hqx).not_ge hy]
  obtain ⟨w, hw0, hw1, hw⟩ := exists_continuous_zero_one_of_isClosed hBc isClosed_singleton hx
  have key : ∀ t, w t = 0 ∨ (∀ p ∈ K, p.1 = t → p.2 < y) ∧ ∀ q ∈ L, q.1 = t → y < q.2 := by
    intro t
    by_cases ht : t ∈ B
    · exact .inl (hw0 ht)
    · exact .inr ⟨fun p hp e => not_le.1 fun hy => ht (.inl ⟨p, ⟨hp, hy⟩, e⟩),
        fun q hq e => not_le.1 fun hy => ht (.inr ⟨q, ⟨hq, hy⟩, e⟩)⟩
  refine ⟨fun t => (1 - w t) * f t + w t * y, by fun_prop, fun p hp => ?_, fun q hq => ?_, ?_⟩
  · have h3 := hfK p hp
    obtain ⟨h4, h5⟩ := hw p.1
    rcases key p.1 with e | ⟨e, -⟩
    · simpa [e] using h3
    · exact convex_Ioi p.2 h3 (e p hp rfl) (sub_nonneg.2 h5) h4 (sub_add_cancel _ _)
  · have h3 := hfL q hq
    obtain ⟨h4, h5⟩ := hw q.1
    rcases key q.1 with e | ⟨-, e⟩
    · simpa [e] using h3
    · exact convex_Iio q.2 h3 (e q hq rfl) (sub_nonneg.2 h5) h4 (sub_add_cancel _ _)
  · have : w x = 1 := hw1 rfl
    simp [this]

variable {C : Type u} [Category.{v} C] {T : Figure C}

/-- Along strands the row of a part of a ribbon graph does not change while each strand stays in
this part or outside it. -/
theorem isRowAt_part {J : Set ℝ} {w : List (C × Bool)} {γ : Fin w.length → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ t ∈ J, IsRowOf T t w fun i => γ i t) {R : Set (ℝ × ℝ × ℝ)} {t t' : ℝ} (ht : t ∈ J)
    (ht' : t' ∈ J) (hR : ∀ i, γ i t ∈ R ↔ γ i t' ∈ R) (hc : ∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ t')
    {l : List (C × Bool)} (H : IsRowAt (part T R) t l) : IsRowAt (part T R) t' l := by
  obtain ⟨-, P, hP⟩ := isRowAt_iff.1 H
  have hex (j : Fin l.length) : ∃ i, γ i t = P j := by
    obtain ⟨z, hz, hzj⟩ := hP.exists_mem j
    obtain ⟨i, hi⟩ := (hγ t ht).exists_eq z hz.1 (hzj ▸ hP.height j)
    exact ⟨i, hi.trans hzj⟩
  choose σ hσ using hex
  have hσR (j : Fin l.length) : γ (σ j) t ∈ R := by
    obtain ⟨z, hz, hzj⟩ := hP.exists_mem j
    rw [hσ, ← hzj]
    exact hz.2
  have hσm : StrictMono σ := fun i j hij => (hγ t ht).strictMono.lt_iff_lt.1 <| by
    simpa only [hσ] using hP.strictMono hij
  have hget (j : Fin l.length) : w.get (σ j) = l.get j := by
    obtain ⟨z, hz, hzj⟩ := hP.exists_mem j
    obtain ⟨h1, h2⟩ := hP.along z hz j hzj
    obtain ⟨h3, h4⟩ := (hγ t ht).along z hz.1 (σ j) (hzj.trans (hσ j).symm)
    exact Prod.ext (h3.symm.trans h1) (eq_of_outward_mul_pos h4 h2)
  refine isRowAt_iff.2 ⟨fun κ hκ => hc κ hκ.1, fun j => γ (σ j) t', fun j => (hγ t' ht').height _,
    fun i j hij => (hγ t' ht').strictMono (hσm hij), fun j => ?_, fun z hz hh => ?_,
    fun z hz j hj => hget j ▸ (hγ t' ht').along z hz.1 (σ j) hj⟩
  · obtain ⟨z, hz, hzj⟩ := (hγ t' ht').exists_mem (σ j)
    exact ⟨z, ⟨hz, hzj ▸ (hR _).1 (hσR j)⟩, hzj⟩
  · obtain ⟨i, hi⟩ := (hγ t' ht').exists_eq z hz.1 hh
    obtain ⟨z', hz', hi'⟩ := (hγ t ht).exists_mem i
    obtain ⟨j, hj⟩ := hP.exists_eq z' ⟨hz', hi' ▸ (hR i).2 (hi ▸ hz.2)⟩ (hi' ▸ (hγ t ht).height i)
    have : σ j = i := (hγ t ht).strictMono.injective (congrArg (fun p => p.2.1)
      ((hσ j).trans (hj.trans hi')))
    exact ⟨j, this ▸ hi⟩

/-- Between parallel strands over an interval there are two walls through any two points between
the strands in one plane. -/
theorem exists_walls {a b : ℝ} {w : List (C × Bool)} {γ : Fin w.length → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ t ∈ Icc a b, IsRowOf T t w fun i => γ i t) (hγc : ∀ i, ContinuousOn (γ i) (Icc a b))
    {e u v : ℝ} (he : e ∈ Icc a b) (huv : u < v) (hu : ∀ i, (γ i e).2.1 ≠ u)
    (hv : ∀ i, (γ i e).2.1 ≠ v) : ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ f e = u ∧ g e = v ∧
      ∀ t ∈ Icc a b, f t < g t ∧ ∀ i,
        (if (γ i e).2.1 < u then (γ i t).2.1 < f t else f t < (γ i t).2.1) ∧
        if (γ i e).2.1 < v then (γ i t).2.1 < g t else g t < (γ i t).2.1 := by
  classical
  let G (i : Fin w.length) : Set (ℝ × ℝ) := (fun t => (t, (γ i t).2.1)) '' Icc a b
  have hG (i) : IsCompact (G i) := isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk (continuous_snd.fst.comp_continuousOn (hγc i)))
  have hlt {i j t} (ht : t ∈ Icc a b) (hij : (γ i e).2.1 < (γ j e).2.1) :
      (γ i t).2.1 < (γ j t).2.1 :=
    (hγ t ht).strictMono ((hγ e he).strictMono.lt_iff_lt.1 hij)
  have hge {i x} (h : ∀ i, (γ i e).2.1 ≠ x) (hi : ¬(γ i e).2.1 < x) : x < (γ i e).2.1 :=
    (h i).symm.lt_of_le (not_lt.1 hi)
  obtain ⟨f, hf, hf1, hf2, hfe⟩ := exists_wall_through (x := e) (y := u)
    (K := ⋃ i ∈ {i | (γ i e).2.1 < u}, G i) (L := ⋃ i ∈ {i | ¬(γ i e).2.1 < u}, G i)
    ((toFinite _).isCompact_biUnion fun i _ => hG i)
    ((toFinite _).isCompact_biUnion fun i _ => hG i) (by
      simp only [mem_iUnion]
      rintro _ ⟨i, hi, t, ht, rfl⟩ _ ⟨j, hj, t', ht', rfl⟩ (rfl : t = t')
      exact hlt ht (lt_trans hi (hge hu hj))) (by
      simp only [mem_iUnion]
      rintro _ ⟨i, hi, t, ht, rfl⟩ (rfl : t = e)
      exact hi) (by
      simp only [mem_iUnion]
      rintro _ ⟨i, hi, t, ht, rfl⟩ (rfl : t = e)
      exact hge hu hi)
  have hf1' {i t} (ht : t ∈ Icc a b) (hi : (γ i e).2.1 < u) : (γ i t).2.1 < f t :=
    hf1 _ (mem_biUnion hi (mem_image_of_mem _ ht))
  have hf2' {i t} (ht : t ∈ Icc a b) (hi : ¬(γ i e).2.1 < u) : f t < (γ i t).2.1 :=
    hf2 _ (mem_biUnion hi (mem_image_of_mem _ ht))
  obtain ⟨g, hg, hg1, hg2, hge'⟩ := exists_wall_through (x := e) (y := v)
    (K := (⋃ i ∈ {i | (γ i e).2.1 < v}, G i) ∪ (fun t => (t, f t)) '' Icc a b)
    (L := ⋃ i ∈ {i | ¬(γ i e).2.1 < v}, G i)
    (((toFinite _).isCompact_biUnion fun i _ => hG i).union
      (isCompact_Icc.image (continuous_id.prodMk hf)))
    ((toFinite _).isCompact_biUnion fun i _ => hG i) (by
      simp only [mem_union, mem_iUnion]
      rintro _ (⟨i, hi, t, ht, rfl⟩ | ⟨t, ht, rfl⟩) _ ⟨j, hj, t', ht', rfl⟩ (rfl : t = t')
      · exact hlt ht (lt_trans hi (hge hv hj))
      · exact hf2' ht (huv.trans (hge hv hj)).not_gt) (by
      simp only [mem_union, mem_iUnion]
      rintro _ (⟨i, hi, t, ht, rfl⟩ | ⟨t, ht, rfl⟩) (rfl : t = e)
      exacts [hi, hfe.trans_lt huv]) (by
      simp only [mem_iUnion]
      rintro _ ⟨i, hi, t, ht, rfl⟩ (rfl : t = e)
      exact hge hv hi)
  refine ⟨f, g, hf, hg, hfe, hge', fun t ht =>
    ⟨hg1 (t, f t) (.inr ⟨t, ht, rfl⟩), fun i => ⟨?_, ?_⟩⟩⟩
  · split_ifs with hi
    exacts [hf1' ht hi, hf2' ht hi]
  · split_ifs with hi
    exacts [hg1 _ (.inl (mem_biUnion hi (mem_image_of_mem _ ht))),
      hg2 _ (mem_biUnion hi (mem_image_of_mem _ ht))]

/-- The exceptional points of the ribbons lie on coupons. -/
abbrev IsCouponed (T : Figure C) : Prop :=
  IsRegularCurve T {p | ∃ κ ∈ T.2, ∃ q, κ.1 q = p}

variable [MonoidalCategory C] [RightRigidCategory C]

/-- An elementary ribbon graph stays the same with parallel strands below it. -/
theorem isPiece_extend {a h b : ℝ} {l m : List (C × Bool)} {p : Piece C l m} (H : IsPiece T h b p)
    (ha : a ≤ h) (hf : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b → (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1)
    (hl : ∀ t ∈ Icc a h, IsRowAt T t l) : IsPiece T a b p := by
  obtain ⟨-, c, d, hhc, hcd, hdb, h1, h2, h3⟩ := H
  exact ⟨hf, c, d, ha.trans_lt hhc, hcd, hdb, fun t ht => (le_total t h).elim
    (fun e => hl t ⟨ht.1, e⟩) fun e => h1 t ⟨e, ht.2⟩, h2, h3⟩

/-- **A slice with parallel strands below it is a slice.** -/
theorem isSlice_extend (hT : IsCouponed T) {a h k : ℝ} {w : List (C × Bool)}
    (hv : IsVertical T a h w) {s : Slice C} (hs : IsSlice T h k s) : IsSlice T a k s := by
  have hk := hs.lt
  have hflat : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a k → (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1 :=
    fun z hz hh => (le_total z.1.2.2 h).elim (fun e => hv.2.2 z hz ⟨hh.1, e⟩)
      fun e => hs.flat z hz ⟨e, hh.2⟩
  obtain ⟨f₀, g₀, hf₀, hg₀, hfg₀, hw₀, h1, h2, h3⟩ := hs
  have hh : h ∈ Icc a h := right_mem_Icc.2 hv.1
  have hh' : h ∈ Icc h k := left_mem_Icc.2 hk.le
  have hreg : ∀ t ∈ Icc a h, ∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ t := fun t ht => (hv.2.1 t ht).1.2.1
  obtain ⟨γ, hγc, hγ⟩ := hT.exists_strands (J := Icc a h) (w := w)
    (by rintro _ ⟨κ, hκ, q, rfl⟩ ht; exact hreg _ ht κ hκ q rfl) hv.2.1
  have hne (i) : (γ i h).2.1 ≠ f₀ h ∧ (γ i h).2.1 ≠ g₀ h := by
    obtain ⟨z, hz, hzi⟩ := (hγ h hh).exists_mem i
    have e := (hγ h hh).height i
    refine ⟨fun he => (hw₀ (γ i h) (by rwa [e]) (.inl ?_)).1 z hz hzi,
      fun he => (hw₀ (γ i h) (by rwa [e]) (.inr ?_)).1 z hz hzi⟩ <;> rw [he, e]
  obtain ⟨f₁, g₁, hf₁, hg₁, hfe, hge, hfg⟩ := exists_walls hγ hγc hh (hfg₀ h hh')
    (fun i => (hne i).1) fun i => (hne i).2
  -- the walls
  have glue {u₀ u₁ : ℝ → ℝ} (h0 : ContinuousOn u₀ (Icc h k)) (h1 : Continuous u₁)
      (he : u₁ h = u₀ h) : ∃ u : ℝ → ℝ, ContinuousOn u (Icc a k) ∧ (∀ t ≤ h, u t = u₁ t) ∧
        ∀ t, h ≤ t → u t = u₀ t := by
    have ha : ∀ t ≤ h, (if t ≤ h then u₁ t else u₀ t) = u₁ t := fun t ht => if_pos ht
    have hb : ∀ t, h ≤ t → (if t ≤ h then u₁ t else u₀ t) = u₀ t := fun t ht => by
      rcases ht.eq_or_lt with rfl | ht
      exacts [(if_pos le_rfl).trans he, if_neg ht.not_ge]
    refine ⟨fun t => if t ≤ h then u₁ t else u₀ t, ?_, ha, hb⟩
    rw [← Icc_union_Icc_eq_Icc hv.1 hk.le]
    exact (h1.continuousOn.congr fun t ht => ha t ht.2).union_of_isClosed
      (h0.congr fun t ht => hb t ht.1) isClosed_Icc isClosed_Icc
  obtain ⟨f, hf, hfa, hfb⟩ := glue hf₀ hf₁ hfe
  obtain ⟨g, hg, hga, hgb⟩ := glue hg₀ hg₁ hge
  -- the parts
  have hpart {R R' : Set (ℝ × ℝ × ℝ)} (hR : ∀ p ∈ R, p.2.2 ∈ Icc a k)
      (hR' : ∀ p ∈ R', p.2.2 ∈ Icc h k) (H : ∀ p, p.2.2 ∈ Icc h k → (p ∈ R ↔ p ∈ R')) (κ) :
      κ ∈ (part T R).2 ↔ κ ∈ (part T R').2 := by
    refine and_congr_right fun hκ => exists_congr fun q => ⟨fun hq => (H _ ⟨?_, (hR _ hq).2⟩).1 hq,
      fun hq => (H _ (hR' _ hq)).2 hq⟩
    exact le_of_not_ge fun hle => hreg _ ⟨(hR _ hq).1, hle⟩ κ hκ q rfl
  have hrow {R : Set (ℝ × ℝ × ℝ)} (hRγ : ∀ t ∈ Icc a h, ∀ i, γ i h ∈ R ↔ γ i t ∈ R)
      {l : List (C × Bool)} (H : IsRowAt (part T R) h l) (t) (ht : t ∈ Icc a h) :
      IsRowAt (part T R) t l :=
    isRowAt_part hγ hh ht (hRγ t ht) (hreg t ht) H
  have side {x y x' y' : ℝ} (hxy : x ≠ y) (H : if x < y then x' < y' else y' < x') :
      (x < y ↔ x' < y') ∧ (y < x ↔ y' < x') := by
    split_ifs at H with h
    exacts [⟨iff_of_true h H, iff_of_false h.not_gt H.not_gt⟩,
      ⟨iff_of_false h H.not_gt, iff_of_true (hxy.symm.lt_of_le (not_lt.1 h)) H⟩]
  have hI {t} (ht : t ∈ Icc a h) : t ∈ Icc a k := ⟨ht.1, ht.2.trans hk.le⟩
  have hI' {t} (ht : t ∈ Icc h k) : t ∈ Icc a k := ⟨hv.1.trans ht.1, ht.2⟩
  have hsf (t) (ht : t ∈ Icc a h) (i) := side (hne i).1 ((hfg t ht).2 i).1
  have hsg (t) (ht : t ∈ Icc a h) (i) := side (hne i).2 ((hfg t ht).2 i).2
  have hvert {R R' : Set (ℝ × ℝ × ℝ)} (hR : ∀ p ∈ R, p.2.2 ∈ Icc a k)
      (hR' : ∀ p ∈ R', p.2.2 ∈ Icc h k) (H : ∀ p, p.2.2 ∈ Icc h k → (p ∈ R ↔ p ∈ R'))
      (hRγ : ∀ t ∈ Icc a h, ∀ i, γ i h ∈ R ↔ γ i t ∈ R) {l : List (C × Bool)}
      (hl : IsVertical (part T R') h k l) : IsVertical (part T R) a k l := by
    have := hl.congr (S := part T R) (fun z hz => and_congr_right fun _ => H _ hz)
      fun κ hκ _ => (hpart hR hR' H κ).1 hκ
    exact ⟨hv.1.trans hk.le, fun t ht => (le_total t h).elim
      (fun e => hrow hRγ (this.2.1 h hh') t ⟨ht.1, e⟩) fun e => this.2.1 t ⟨e, ht.2⟩,
      fun z hz hh => ⟨hflat z hz.1 hh, hz.2⟩⟩
  have hγh {i t} (ht : t ∈ Icc a h) : (γ i t).2.2 = t := (hγ t ht).height i
  have hγI {t} (ht : t ∈ Icc a h) (i) : (γ i h).2.2 ∈ Icc a k ↔ (γ i t).2.2 ∈ Icc a k := by
    rw [hγh hh, hγh ht]
    exact iff_of_true (hI hh) (hI ht)
  refine ⟨f, g, hf, hg, fun t ht => ?_, fun p hp hy => ?_,
    hvert (fun p hp => hp.1) (fun p hp => hp.1)
      (fun p hp => and_congr (iff_of_true (hI' hp) hp) (by rw [hfb _ hp.1]))
      (fun t ht i => and_congr (hγI ht i) ?_) h1, ?_,
    hvert (fun p hp => hp.1) (fun p hp => hp.1)
      (fun p hp => and_congr (iff_of_true (hI' hp) hp) (by rw [hgb _ hp.1]))
      (fun t ht i => and_congr (hγI ht i) ?_) h3⟩
  · rcases le_total t h with e | e
    · rw [hfa t e, hga t e]
      exact (hfg t ⟨ht.1, e⟩).1
    · rw [hfb t e, hgb t e]
      exact hfg₀ t ⟨e, ht.2⟩
  · rcases le_total p.2.2 h with e | e
    · refine ⟨?_, fun κ hκ q hq => hreg _ ⟨hp.1, e⟩ κ hκ q (hq ▸ rfl)⟩
      rintro z hz rfl
      obtain ⟨i, hi⟩ := (hγ _ ⟨hp.1, e⟩).exists_eq z hz rfl
      have h4 := (hfg _ ⟨hp.1, e⟩).2 i
      rw [hfa _ e, hga _ e, ← congrArg (fun p => p.2.1) hi] at hy
      rcases hy with h5 | h5
      · have := h4.1
        split_ifs at this
        exacts [this.ne h5, this.ne' h5]
      · have := h4.2
        split_ifs at this
        exacts [this.ne h5, this.ne' h5]
    · exact hw₀ p ⟨e, hp.2⟩ (by rwa [← hfb _ e, ← hgb _ e])
  · rw [hγh hh, hγh ht, hfb h le_rfl, hfa t ht.2]
    exact (hsf t ht i).1
  · have hR (p : ℝ × ℝ × ℝ) (hp : p.2.2 ∈ Icc h k) : (p.2.2 ∈ Icc a k ∧ f p.2.2 < p.2.1 ∧
        p.2.1 < g p.2.2) ↔ (p.2.2 ∈ Icc h k ∧ f₀ p.2.2 < p.2.1 ∧ p.2.1 < g₀ p.2.2) :=
      and_congr (iff_of_true (hI' hp) hp) (by rw [hfb _ hp.1, hgb _ hp.1])
    have h5 := h2.congr (S := part T {p | p.2.2 ∈ Icc a k ∧ f p.2.2 < p.2.1 ∧ p.2.1 < g p.2.2})
      (fun z hz => and_congr_right fun _ => hR z.1 hz)
      fun κ _ => hpart (fun p hp => hp.1) (fun p hp => hp.1) hR κ
    obtain ⟨-, c, d, hhc, -, -, h6, -⟩ := id h5
    refine isPiece_extend h5 hv.1 (fun z hz hh => ⟨hflat z hz.1 hh, hz.2⟩)
      (hrow (fun t ht i => and_congr (hγI ht i) ?_) (h6 h ⟨le_rfl, hhc⟩))
    rw [hγh hh, hγh ht, hfb h le_rfl, hfa t ht.2, hgb h le_rfl, hga t ht.2]
    exact and_congr (hsf t ht i).2 (hsg t ht i).1
  · rw [hγh hh, hγh ht, hgb h le_rfl, hga t ht.2]
    exact (hsg t ht i).2

/-- At the top of a slice there are parallel strands: a little less of a slice is a slice, too. -/
theorem exists_isSlice_isVertical {a b : ℝ} {s : Slice C} (hs : IsSlice T a b s) :
    ∃ c ∈ Ioo a b, IsSlice T a c s ∧ IsVertical T c b (s.left ++ s.target ++ s.right) := by
  have hflat := hs.flat
  obtain ⟨f, g, hf, hg, hfg, hw, h1, ⟨h4, c, d, hac, hcd, hdb, h5, h6, h7⟩, h3⟩ := hs
  obtain ⟨e, hde, heb⟩ := exists_between hdb
  have hae : a < e := hac.trans_le (hcd.trans hde.le)
  have hI : Icc a e ⊆ Icc a b := Icc_subset_Icc_right heb.le
  have mono {P : ℝ × ℝ × ℝ → Prop} {κ} (hκ : κ ∈ (part T {p | p.2.2 ∈ Icc a e ∧ P p}).2) :
      κ ∈ (part T {p | p.2.2 ∈ Icc a b ∧ P p}).2 :=
    ⟨hκ.1, hκ.2.imp fun _ hq => ⟨hI hq.1, hq.2⟩⟩
  refine ⟨e, ⟨hae, heb⟩, ⟨f, g, hf.mono hI, hg.mono hI, fun t ht => hfg t (hI ht),
    fun p hp => hw p (hI hp), ?_, ?_, ?_⟩, heb.le, fun t ht => ?_, fun z hz hh =>
      hflat z hz ⟨hae.le.trans hh.1, hh.2⟩⟩
  · exact (h1.mono le_rfl hae.le heb.le).congr (fun z hz => and_congr_right fun _ =>
      and_congr_left fun _ => iff_of_true hz (hI hz)) fun κ hκ _ => mono hκ
  · refine IsPiece.congr (T := part T {p | p.2.2 ∈ Icc a b ∧ f p.2.2 < p.2.1 ∧ p.2.1 < g p.2.2})
      ⟨fun z hz hh => h4 z hz (hI hh), c, d, hac, hcd, hde, h5,
        fun t ht => h6 t ⟨ht.1, ht.2.trans heb.le⟩, h7⟩ (fun z hz => and_congr_right fun _ =>
      and_congr_left fun _ => iff_of_true hz (hI hz)) fun κ ⟨q, hq⟩ => ⟨mono, fun hκ => ?_⟩
    refine ⟨hκ.1, q, hq, lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · refine (h1.2.1 _ (hI hq)).1.2.1 κ ⟨hκ.1, q, hI hq, hle.lt_of_ne fun he => ?_⟩ q rfl
      exact (hw _ (hI hq) (.inl he)).2 κ hκ.1 q rfl
    · refine (h3.2.1 _ (hI hq)).1.2.1 κ ⟨hκ.1, q, hI hq, hle.lt_of_ne' fun he => ?_⟩ q rfl
      exact (hw _ (hI hq) (.inr he)).2 κ hκ.1 q rfl
  · exact (h3.mono le_rfl hae.le heb.le).congr (fun z hz => and_congr_right fun _ =>
      and_congr_left fun _ => iff_of_true hz (hI hz)) fun κ hκ _ => mono hκ
  · have ht' : t ∈ Icc a b := ⟨hae.le.trans ht.1, ht.2⟩
    exact isRowAt_of_walls ht' rfl rfl (hfg t ht') hw (h1.2.1 t ht')
      (h6 t ⟨hde.trans_le ht.1, ht.2⟩) (h3.2.1 t ht')

/-- **The first slice** of a ribbon graph can begin at the plane below it. -/
theorem isSliced_cons_iff (hT : IsCouponed T) {a b : ℝ} {s : Slice C} {L : List (Slice C)} :
    IsSliced T a b (s :: L) ↔ ∃ c ∈ Ioo a b, IsSlice T a c s ∧ IsSliced T c b L := by
  refine ⟨fun ⟨h, k, ⟨w, h1⟩, h2, h3⟩ => ?_, fun ⟨c, hc, h1, h2⟩ => h1.isSliced.append h2⟩
  obtain ⟨c, hc, h4, h5⟩ := exists_isSlice_isVertical (isSlice_extend hT h1 h2)
  exact ⟨c, ⟨hc.1, hc.2.trans_le h3.le⟩, h4, IsSliced.append (L := []) ⟨_, h5⟩ h3⟩

end Published2.Links.RibbonSlices
