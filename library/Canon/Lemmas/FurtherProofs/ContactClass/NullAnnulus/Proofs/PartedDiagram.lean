/-
Diagrams of an open book with a pair of circles pulled apart.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.GraphDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PartedAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.StripLines
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.SingleMiddle

/-!
# Diagrams with a pair of circles pulled apart

When the circles of one strip of an open book are pulled apart, the lower one meets a single upper
circle, that of another strip.  Then every generator takes this crossing, and no generator contains
the middle of the other strip.

## Main results

* `FurtherProofs.ContactClass.notMem_points_of_disjoint`: no generator contains the middle.
* `FurtherProofs.ContactClass.IsStripBook.ae_exists_parted`: the diagrams, at almost every height.
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer FloerAnalysis
open FloerAnalysis.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Generators without a crossing.**  If a lower circle meets the upper circle `j` alone, no
generator contains a crossing of the lower and the upper circle `j`. -/
theorem notMem_points_of_disjoint {D : AnalyticDiagram o} {i j : Fin (D.genus + 1 - 1)}
    (hij : i ≠ j) (h : ∀ k ≠ j, Disjoint (range (D.lower i)) (range (D.upper k))) {p : D.Surface}
    (hp : p ∈ range (D.lower j) ∩ range (D.upper j)) (x : D.Generator) :
    p ∉ SymmetricProductSpace.points x.1 := by
  obtain ⟨hcl, hcu, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hdis : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}, CurveFamily.IsCurveFamily c →
      ∀ {i k z}, z ∈ range (c i) → z ∈ range (c k) → i = k := fun hc i k z hi hk => by
    by_contra h
    exact disjoint_left.1 (hc.disjoint h) hi hk
  intro hx
  obtain ⟨q, hq, hqx⟩ := x.2.1
  obtain ⟨q', hq', hqx'⟩ := x.2.2
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q q').1 (hqx.trans hqx'.symm)
  obtain ⟨k, hk⟩ := (SymmetricProductSpace.mem_points_mk).1 (hqx ▸ hx)
  obtain rfl := hdis hcl (hk ▸ hq k) hp.1
  obtain ⟨l, hl⟩ := (SymmetricProductSpace.mem_points_mk).1 (hqx' ▸ hx)
  obtain rfl := hdis hcu (hl ▸ hq' l) hp.2
  have h1 : σ l = l := hdis hcl (hq (σ l)) (by
    rw [show q (σ l) = p from hl, ← hk]
    exact hq l)
  have h2 : σ.symm i ≠ l := fun h => hij (by rw [← h1, ← h, Equiv.apply_symm_apply])
  refine disjoint_left.1 (h _ h2) (hq i) ?_
  have := hq' (σ.symm i)
  rwa [show (q ∘ σ) (σ.symm i) = q i from congrArg q (σ.apply_symm_apply i)] at this

variable {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ}
  {F : Fin d → ℝ × ℝ → M} [CompactSpace M] [ConnectedSpace M]

/-- **Diagrams with a pair of circles pulled apart.**  When a strip of an open book can be pulled
apart off the strip `F i₀`, the book has at almost every height an admissible diagram of which every
inner page about the strip `F i₀` is a free page and no generator contains the middle. -/
theorem IsStripBook.ae_exists_parted (hB : IsStripBook o T ρ δ F) {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : IsTurnedBook o T ρ H) {i₀ i₁ : Fin d} (hP : IsParted L ρ H F i₀ i₁) {w : M}
    (hw : w ∈ openPage L ρ) (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∀ (Q : Set M) (σ : ℝ → ℝ),
      IsInnerPage L ρ (fun j => contactStrip c (F j)) (fun _ : Unit => i₀) (fun _ => σ) Q → w ∈ Q →
      ∃ D : AnalyticDiagram (-o), D.inclusion D.basepoint = w ∧
        D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} ∧ D.IsAdmissible ∧
        HasFreePage D Q (fun _ : Unit => innerStrip (contactStrip c (F i₀)) σ) ∧
        middles D (fun _ : Unit => innerStrip (contactStrip c (F i₀)) σ) = ∅ := by
  obtain ⟨Q₀, a₀, hQ₀⟩ := hB.exists_isPageCut
  obtain ⟨g, hd, hg⟩ := hB.exists_isOfType
  have hF := hB.isStripSystem
  have hw' : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := ⟨hw, fun h => by
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
    exact hwF i ⟨p, ⟨hp.1, le_trans (by norm_num) hp.2.1, hp.2.2.trans (by norm_num)⟩, he⟩⟩
  have key := fun q : ℚ => ae_exists_graphDiagram o hB.pos hB.isOpenBook.1 hB.apply_tube hH.map_add
    hH.isPageTurn hH.turn_tube hF hQ₀ hd hg hw' (f := fun i x => if i = i₁ then 9 / 20 else -x / 2)
    (fun i => by split_ifs; exacts [contDiff_const, contDiff_neg.div_const 2])
    (fun i x hx => by
      split_ifs
      · norm_num
      · rw [abs_div, abs_neg, abs_two]
        linarith [abs_le.2 hx]) (fun i => if i = i₁ then (q : ℝ) else 0)
  filter_upwards [MeasureTheory.ae_all_iff.2 key] with c h hc Q σ hQ hwQ
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show -(1 / 2) - c < -(9 / 20) - c from sub_lt_sub_right
      (by norm_num) _)
  obtain ⟨hdisc, -⟩ := h 0 fun i => by
    simp only [Rat.cast_zero, ite_self, zero_add]
    exact hc.trans_le (by norm_num)
  obtain ⟨-, D, e, -, hDw, h₁, h₂, hlow, hup⟩ := h q fun i => by
    rw [abs_lt]
    split_ifs <;> constructor <;> linarith
  rw [iUnion_congr fun i => congrArg (levelArc (F i))
    (show (if i = i₁ then ((0 : ℚ) : ℝ) else 0) + c = c by simp),
    ← e.surjective.iUnion_comp] at hdisc
  -- the strips in the order of the diagram
  have hFe : IsStripSystem ρ T δ (F ∘ e) := ⟨hF.pos, hF.le_quarter, fun _ => hF.continuousOn _,
    fun _ => hF.injOn _, fun _ _ h => hF.disjoint (e.injective.ne h), fun _ => hF.mem_page _,
    fun _ => hF.contMDiffOn _, fun _ => hF.mfderiv_injective _, fun _ => hF.exists_end_one _,
    fun _ => hF.exists_end_zero _⟩
  have hE := isArcBasis_contactStrip hc hFe hdisc
  -- the lines of the new circles in the contact strip
  obtain ⟨u, hu, hue⟩ := exists_climb_crossShift_eq c (v := 9 / 20) (by norm_num)
  obtain ⟨u', hu', hue'⟩ := exists_climb_crossShift_eq c (v := q + c)
    (abs_lt.2 ⟨by linarith, lt_sub_iff_add_lt.1 (hq2.trans_le (sub_le_sub (by norm_num) le_rfl))⟩)
  set i := e.symm i₁ with hi
  have hei : ∀ {k}, k ≠ i → e k ≠ i₁ := fun h he => h (by rw [hi, ← he, e.symm_apply_apply])
  set a : Fin (D.genus + 1 - 1) → ℝ → ℝ := fun k s => if k = i then u else 2 * s - 1 with ha
  set b : Fin (D.genus + 1 - 1) → ℝ → ℝ := fun k _ => if k = i then u' else 0 with hb
  have hga : ∀ k, graphArc (F (e k)) (fun x => if e k = i₁ then 9 / 20 else -x / 2) =
      (fun s => contactStrip c (F (e k)) (s, a k s)) '' Icc 0 1 := fun k => by
    by_cases hk : k = i
    · simp only [ha, hk, hi, e.apply_symm_apply, if_true]
      exact (image_contactStrip_eq_levelArc hc hue _).symm
    · simp only [ha, if_neg hk, if_neg (hei hk)]
      exact (push_contactStrip hc _).symm
  have hgb : ∀ k, levelArc (F (e k)) ((if e k = i₁ then (q : ℝ) else 0) + c) =
      (fun s => contactStrip c (F (e k)) (s, b k s)) '' Icc 0 1 := fun k => by
    by_cases hk : k = i
    · simp only [hb, hk, hi, e.apply_symm_apply, if_true]
      exact (image_contactStrip_eq_levelArc hc hue' _).symm
    · simp only [hb, if_neg hk, if_neg (hei hk), zero_add]
      exact (arc_contactStrip hc _).symm
  have hlow' : ∀ k, range (D.inclusion ∘ D.lower k) =
      (fun s => contactStrip c (F (e k)) (s, a k s)) '' Icc 0 1 ∪
        H π '' ((fun s => contactStrip c (F (e k)) (s, a k s)) '' Icc 0 1) := fun k =>
    hga k ▸ hlow k
  have hup' : ∀ k, range (D.inclusion ∘ D.upper k) =
      (fun s => contactStrip c (F (e k)) (s, b k s)) '' Icc 0 1 ∪
        H π ⁻¹' ((fun s => contactStrip c (F (e k)) (s, b k s)) '' Icc 0 1) := fun k =>
    hgb k ▸ hup k
  -- the page
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt (abs_lt.2 hu) (abs_lt.2 hu'))
  obtain ⟨hur, hur'⟩ := max_lt_iff.1 hr
  have hmem : ∀ {k}, k ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))) → k ≠ i := fun h => h
  have hz : D.inclusion D.basepoint ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ k, contactStrip c (F (e k)) '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rw [hDw]
    refine ⟨hw, fun h => ?_⟩
    obtain ⟨k, p, hp, he⟩ := mem_iUnion.1 h
    have := contactStrip_coord_mem hc hp
    exact hwF (e k) ⟨_, ⟨this.1, le_trans (by norm_num) this.2.1, this.2.2.trans (by norm_num)⟩, he⟩
  have hha : ∀ k ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))), ∀ s, a k s = 2 * s - 1 := fun k hk s =>
    if_neg hk
  have hhb : ∀ k ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))), ∀ s, b k s = 0 := fun k hk s =>
    if_neg hk
  have hhar : ∀ k ∉ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))), ∀ s, |a k s| ≤ r := fun k hk s => by
    simp only [ha, if_pos (show k = i from not_not.1 hk)]
    exact hur.le
  have hhbr : ∀ k ∉ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))), ∀ s, |b k s| ≤ r := fun k hk s => by
    simp only [hb, if_pos (show k = i from not_not.1 hk)]
    exact hur'.le
  obtain ⟨hpage, hG⟩ := isPage_of_graphs hB.isOpenBook h₂ h₁ hH.isPageTurn hE hr1 hha hhb hhar hhbr
    hup' hlow' hz
  -- the circles of the strip `i₁`
  have hei' : e i = i₁ := e.apply_symm_apply i₁
  have hlowi : range (D.inclusion ∘ D.lower i) = levelArc (F i₁) (9 / 20) ∪
      H π '' levelArc (F i₁) (9 / 20) := by
    rw [hlow i, graphArc, hei']
    simp only [if_true]
    rfl
  have hupk : ∀ k, ∃ x, |x| < 1 / 2 ∧ (e k = i₁ → x < -(9 / 20)) ∧ (e k ≠ i₁ → x = c) ∧
      range (D.inclusion ∘ D.upper k) = levelArc (F (e k)) x ∪ H π ⁻¹' levelArc (F (e k)) x :=
    fun k => by
      refine ⟨_, ?_, fun h => ?_, fun h => ?_, hup k⟩
      · rw [abs_lt]
        split_ifs <;> constructor <;> linarith
      · rw [if_pos h]
        exact lt_sub_iff_add_lt.1 hq2
      · rw [if_neg h, zero_add]
  have hh : stripHeight (9 / 20) ∈ Icc (1 / 4 : ℝ) (1 / 2) :=
    ⟨(one_quarter_lt_stripHeight le_rfl).le,
      (abs_lt.1 (abs_stripHeight_lt_half (by norm_num [abs_of_pos]))).2.le⟩
  have hh' : ∀ {x}, x < -(9 / 20) → stripHeight x ≤ -1 / 4 := fun {x} hx => by
    have := one_quarter_lt_stripHeight (show 9 / 20 ≤ -x from le_neg.2 hx.le)
    rw [stripHeight_neg] at this
    linarith
  have hh2 : ∀ {x}, |x| < 1 / 2 → stripHeight x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun hx => by
    have := abs_lt.1 (abs_stripHeight_lt_half (hx.trans (by norm_num)))
    constructor <;> linarith [this.1, this.2]
  refine ⟨D, hDw, h₂, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hx1, -, hxi⟩ := hupk i
    rw [hei'] at hxi
    have hr0 : 0 ≤ r := (abs_nonneg u).trans hur.le
    have hmono := strictMonoOn_climb_crossShift hc
    set v := climb (crossShift c ((1 + (1 + r) / 2) / 2)) with hv
    have hv1 := abs_lt.1 (abs_climb_lt (crossShift c ((1 + (1 + r) / 2) / 2)))
    -- points of the page off the other strips
    have hxQ : ∀ x, D.inclusion x ∈ openPage L ρ →
        (∀ k, k ≠ i → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F (e k) p ≠ D.inclusion x) →
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-r) r, contactStrip c (F i₁) p ≠ D.inclusion x) →
        x ∈ D.inclusion ⁻¹' (({q | ρ q = -1} \ ⋃ i, range (L i)) \
          ⋃ k ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1)))ᶜ,
            contactStrip c ((F ∘ e) k) '' (Icc 0 1 ×ˢ Icc (-r) r)) \
          ⋃ k ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))),
            stripMap D.inclusion (contactStrip c ((F ∘ e) k)) '' midLine := by
      refine fun x hx h1 h2 => ⟨⟨hx, fun h => ?_⟩, fun h => ?_⟩
      · obtain ⟨k, hk, p, hp, he⟩ := mem_iUnion₂.1 h
        obtain rfl : k = i := not_not.1 hk
        exact h2 p hp (by rw [← he, comp_apply, hei'])
      · obtain ⟨k, hk, w, hw, he⟩ := mem_iUnion₂.1 h
        have := contactStrip_coord_mem hc (p := (w.re, w.im)) ⟨hw.1.1, hw.1.2⟩
        refine h1 k hk _ ⟨this.1, le_trans (by norm_num) this.2.1, this.2.2.trans (by norm_num)⟩ ?_
        rw [← he, hG k w hw.1]
        rfl
    refine hP.isAdmissible hH hF (i := i) ?_ hh ⟨(hh2 hx).1, hh' (hx1 hei')⟩ hlowi hxi hpage
      (fun x hx => ?_) (v := v) ⟨?_, hv1.2.trans_le (by norm_num)⟩ fun x hx => ?_
    · rw [D.isDiagram.complexStructure.range_eq, h₁, h₂,
        halfBook_inter fun q hq => (hB.isOpenBook.1 q hq).2.1]
      ext x
      simp only [mem_ofPred_eq, mem_union]
      tauto
    · refine hxQ x hx.1 (fun k _ p hp he => hx.2 (mem_iUnion.2 ⟨e k, p, hp, he⟩)) fun p hp he => ?_
      have := contactStrip_coord_mem hc (p := p) ⟨hp.1, (neg_le_neg hr1.le).trans hp.2.1,
          hp.2.2.trans hr1.le⟩
      exact hx.2 (mem_iUnion.2
        ⟨i₁, _, ⟨this.1, le_trans (by norm_num) this.2.1, this.2.2.trans (by norm_num)⟩, he⟩)
    · rw [← hue]
      exact hmono (Ioo_subset_Icc_self hu)
          ⟨(le_div_iff₀ zero_lt_two).2 (le_add_of_le_of_nonneg (by norm_num) hr0), by linarith⟩
        (by linarith [le_abs_self u])
    · have hbox : ((1 / 2 : ℝ), v) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨by norm_num, le_trans (by norm_num) hv1.1.le, hv1.2.le.trans (by norm_num)⟩
      refine hxQ x ?_ (fun k hk p hp he => ?_) fun p hp he => ?_
      · rw [hx]
        exact hF.mem_page i₁ _ ⟨by norm_num, hbox.2⟩
      · exact hei hk (hF.eq_of_apply_eq hp hbox (he.trans hx)).1
      · have hp1 : p.2 ∈ Icc (-1 : ℝ) 1 := ⟨(neg_le_neg hr1.le).trans hp.2.1, hp.2.2.trans hr1.le⟩
        have := contactStrip_coord_mem hc (p := p) ⟨hp.1, hp1⟩
        have h1 := hF.injOn i₁ ⟨this.1, le_trans (by norm_num) this.2.1, this.2.2.trans
            (by norm_num)⟩ hbox
          (he.trans hx)
        have h2 : p.2 = (1 + r) / 2 := hmono.injOn hp1
            ⟨(le_div_iff₀ zero_lt_two).2 (le_add_of_le_of_nonneg (by norm_num) hr0), by linarith⟩
          (congrArg Prod.snd h1)
        linarith [hp.2.2]
  · have hne : e.symm i₀ ≠ i := fun h => hP.ne (e.symm.injective h).symm
    have := (hQ.comp_equiv e).hasFreePage_of_graphs hB.isOpenBook h₂ h₁ hH.isPageTurn hE (J := {i}ᶜ)
      (by rintro _ ⟨k, rfl⟩; exact hne) (fun _ => ⟨_, hne⟩) hr1
      (fun k => by simp only [ha]; split_ifs <;> fun_prop)
      (fun k => by simp only [hb]; split_ifs <;> fun_prop) hha hhb hhar hhbr hup' hlow' hz
      (hDw ▸ hwQ)
    simpa only [comp_apply, e.apply_symm_apply] using this
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨p, hp, he⟩ := hx ()
    replace he : D.inclusion p = F i₀ (crossTime c, stripHeight c) :=
      he.trans (innerStrip_half hc _ (hQ.isStripChange ()).apply_half)
    have hι := D.isDiagram.complexStructure.isEmbedding.injective
    have hct : crossTime c ∈ Icc (0 : ℝ) 1 := by
      rw [← crossShift_half]
      exact (crossShift_spec hc).2.1.le (mem_image_of_mem _ (by norm_num))
    have he₀ : e (e.symm i₀) = i₀ := e.apply_symm_apply i₀
    refine notMem_points_of_disjoint (i := i) (j := e.symm i₀) (fun h => hP.ne (e.symm.injective h))
      (fun k hk => ?_) ⟨?_, ?_⟩ x hp
    · obtain ⟨x, hx, hx1, -, hxk⟩ := hupk k
      have : Disjoint (range (D.inclusion ∘ D.lower i)) (range (D.inclusion ∘ D.upper k)) := by
        rw [hlowi, hxk]
        exact hP.disjoint_circles hH hF hh (fun h => hk (by rw [← h, e.symm_apply_apply])) (hh2 hx)
          fun h => hh' (hx1 h)
      rw [range_comp, range_comp] at this
      exact this.of_image
    · obtain ⟨t, ht⟩ := (hlow (e.symm i₀)).ge (Or.inl ⟨crossTime c, hct, rfl⟩)
      refine ⟨t, hι (ht.trans ?_)⟩
      rw [he, he₀]
      simp only [if_neg hP.ne.symm]
      exact congrArg (fun v => F i₀ (crossTime c, v)) (climb_crossTime hc)
    · obtain ⟨t, ht⟩ := (hup (e.symm i₀)).ge (Or.inl ⟨crossTime c, hct, rfl⟩)
      refine ⟨t, hι (ht.trans ?_)⟩
      rw [he, he₀]
      simp only [if_neg hP.ne.symm, zero_add]

end FurtherProofs.ContactClass
