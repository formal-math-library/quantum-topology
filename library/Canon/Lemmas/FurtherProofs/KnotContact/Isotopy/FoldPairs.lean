/-
Pairs of chords near a time at which chords are born or die.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ChordPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ChordNeighbourhoods
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldLines
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.NearFold
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.OneStrip
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ShortDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.SplitStructures

/-!
# Pairs of chords near a fold

On one side of a time at which chords are born or die there are two chords near each degenerate one.
For structures near one that is split there, there is exactly one strip between these two.

## Main results

* `KnotContact.HasSimpleFolds.exists_hasPairs`: regular structures on both sides of the fold, with
  one limit, for which the new chords form pairs.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (relDist)

variable {F : ℝ → SpaceKnot} {P : ℝ → Space} {t₀ s : ℝ}

/-- There are times near `t₀` on each side. -/
private theorem neBot_side (hs : |s| = 1) : (𝓝[{t | 0 < s * (t - t₀)}] t₀).NeBot := by
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
  · have h : {t | 0 < 1 * (t - t₀)} = Ioi t₀ := by ext; simp
    rw [h]
    infer_instance
  · have h : {t | 0 < -1 * (t - t₀)} = Iio t₀ := by ext; simp
    rw [h]
    infer_instance

/-- The links of a family stay in a ball for some time. -/
private theorem exists_bound (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (hP : ContDiff ℝ ∞ P)
    (t₀ : ℝ) : ∃ R : ℝ, ∀ᶠ t in 𝓝 t₀, (∀ s, ‖F t 0 s‖ < R) ∧ ‖P t‖ < R := by
  have hI : IsCompact (Icc (t₀ - 1) (t₀ + 1)) := isCompact_Icc
  obtain ⟨B, hB⟩ := hI.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨C, hC⟩ := (hI.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
    ).exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨max B C + 1, ?_⟩
  filter_upwards [Icc_mem_nhds (sub_one_lt t₀) (lt_add_one t₀)] with t ht
  refine ⟨fun s => ?_, (hB t ht).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))⟩
  obtain ⟨s', hs, e⟩ := ((F t).periodic 0).exists_mem_Ico₀ Real.two_pi_pos s
  rw [e]
  exact (hC (t, s') ⟨ht, Ico_subset_Icc_self hs⟩).trans_lt
    ((le_max_right _ _).trans_lt (lt_add_one _))

/-- A sequence of times on one side of a fold, with the names of the chords. -/
private theorem HasSimpleFolds.exists_times (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀)
    {G : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → LineFamily}
    {τ : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → ℝ}
    {k : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ → ℝ → ℝ}
    {σ r ε δ : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ}
    (hG : ∀ c, IsFoldFamily (fun t => conormalCone (F t) ∪ fibreCone (P t)) t₀ c.1.start c.1.length
      (G c) (τ c) (k c) (σ c) (r c) 1 (ε c) (δ c)) (hs : |s| = 1) {p : ℝ → Prop}
    (hp : ∀ᶠ t in 𝓝[{t | 0 < s * (t - t₀)}] t₀, p t) :
    ∃ (t : ℕ → ℝ) (e : ∀ n, {c : LinkChord (F t₀) (P t₀) // c.IsNondegenerate} ⊕
        ({c // σ c = s} ⊕ {c // σ c = s}) ≃ LinkChord (F (t n)) (P (t n)))
      (a : ℕ → {c // σ c = s} → ℝ), Tendsto t atTop (𝓝[{t | 0 < s * (t - t₀)}] t₀) ∧
        ChordsTendsto (Sum.elim Subtype.val (Sum.elim (fun q => q.1.1) fun q => q.1.1)) e ∧
        (∀ q, Tendsto (fun n => a n q) atTop (𝓝 0)) ∧ ∀ n, p (t n) ∧ ∀ q, a n q ∈ Ioo 0 (δ q.1) ∧
          τ q.1 (a n q) = t n ∧
          ((e n (.inr (.inl q))).start = (G q.1 (a n q)).point (a n q, 0) 0 1 ∧
            (e n (.inr (.inl q))).length = k q.1 (a n q) (a n q)) ∧
          (e n (.inr (.inr q))).start = (G q.1 (a n q)).point (-a n q, 0) 0 1 ∧
            (e n (.inr (.inr q))).length = k q.1 (a n q) (-a n q) := by
  have hη (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have hball (n : ℕ) : ∀ᶠ t in 𝓝[{t | 0 < s * (t - t₀)}] t₀,
      t ∈ ball t₀ (1 / (n + 1)) ∧ 0 < s * (t - t₀) :=
    (eventually_mem_set.2 (nhdsWithin_le_nhds (ball_mem_nhds t₀ (hη n)))).and self_mem_nhdsWithin
  have := neBot_side (t₀ := t₀) hs
  have h1 (n : ℕ) := ((hball n).and (hp.and (h.eventually_exists_equiv hF hP hG hs (hη n)))).exists
  choose t ht hpt e he hdeg ha using h1
  choose a ha hat h2 h3 h4 h5 using ha
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨t, e, a, tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun n => (mem_ball.1 (ht n).1).le) hlim), .of_forall fun n => (ht n).2⟩,
    ⟨fun b => ?_, fun b => ?_, ?_, fun n b => (he n b).2.2.1, fun n b => (he n b).2.2.2.1,
      fun n b => (he n b).2.2.2.2⟩, fun q => ?_, fun n => ⟨hpt n, fun q => ⟨⟨(ha n q).1,
        (ha n q).2.trans_le (min_le_right _ _)⟩, hat n q, ⟨h2 n q, h3 n q⟩, h4 n q, h5 n q⟩⟩⟩
  · exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (he n b).1.le) hlim)
  · exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (he n b).2.1.le) hlim)
  · rintro n (c | q | q) hc
    exacts [hdeg n c, (q.1.2 hc).elim, (q.1.2 hc).elim]
  · exact squeeze_zero (fun n => (ha n q).1.le)
      (fun n => ((ha n q).2.trans_le (min_le_left _ _)).le) hlim

/-- **Pairs of chords near a fold.**  On the side `s` of a time at which chords are born or die
there are times `t n` that tend to it, regular structures `J n` with a limit that is the same on
both sides, and names for the chords by those at this time, two for each degenerate one with
`σ c = s` and none for the others.  The two form a pair. -/
theorem HasSimpleFolds.exists_hasPairs (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀)
    (hl : HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀))) :
    ∃ (R : ℝ) (J₀ : Phase → Phase →L[ℝ] Phase)
      (σ : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} → ℝ), IsAdmissible J₀ ∧
      ∀ s : ℝ, |s| = 1 → ∃ (t : ℕ → ℝ)
        (e : ∀ n, {c : LinkChord (F t₀) (P t₀) // c.IsNondegenerate} ⊕
          ({c // σ c = s} ⊕ {c // σ c = s}) ≃ LinkChord (F (t n)) (P (t n)))
        (J : ℕ → Phase → Phase →L[ℝ] Phase),
        Tendsto t atTop (𝓝[{t | 0 < s * (t - t₀)}] t₀) ∧
        ChordsTendsto (Sum.elim Subtype.val (Sum.elim (fun q => q.1.1) fun q => q.1.1)) e ∧
        StructureTendsto R J J₀ ∧
        ∀ n, IsStandardRegular (F (t n)) (J n) ∧
          IsRegularLinkStructure (F (t n)) (P (t n)) (J n) ∧ HasPairs (J n) (e n) := by
  have := h.finite_linkChord hF hP
  obtain ⟨η, hη, hdis⟩ := hl.exists_disjoint_cthickening
  choose G τ k σ r ε δ hG hreg using
    fun c : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} =>
      h.exists_isFoldFamily hF hP hl c.1 c.2 (half_pos hη)
  have h0 c : (0 : ℝ) ∈ Icc 0 (δ c) := ⟨le_rfl, (hG c).pos.le⟩
  -- the coordinates stay near the chords
  have hnear c {a : ℝ} (ha : a ∈ Icc 0 (δ c)) {y : Phase}
      (hy : y ∈ (G c a).region (2 * r c) c.1.length) :
      unitCovector y ∈ cthickening η c.1.segment := by
    have h1 := c.1.unitCovector_mem_cthickening (hreg c a ha y hy)
    rwa [mul_div_cancel₀ _ two_ne_zero] at h1
  have hdis' {c d} (hcd : c ≠ d) {a b : ℝ} (ha : a ∈ Icc 0 (δ c)) (hb : b ∈ Icc 0 (δ d)) :
      Disjoint ((G c a).region (2 * r c) c.1.length) ((G d b).region (2 * r d) d.1.length) :=
    Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (hdis (Subtype.coe_injective.ne hcd))
      (hnear c ha hy) (hnear d hb hy')
  obtain ⟨R₁, hR₁⟩ := exists_bound hF hP t₀
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, ∀ c, ∀ a ∈ Icc 0 (δ c), ∀ y ∈ (G c a).region (2 * r c) c.1.length,
      ‖y.1‖ < R₂ := by
    have h1 : Bornology.IsBounded (⋃ c : LinkChord (F t₀) (P t₀), cthickening η c.segment) :=
      Bornology.isBounded_iUnion.2 fun c => c.isCompact_segment.isBounded.cthickening
    obtain ⟨R₂, -, h2⟩ := h1.exists_pos_norm_lt
    exact ⟨R₂, fun c a ha y hy => (norm_fst_le (unitCovector y)).trans_lt
      (h2 _ (mem_iUnion.2 ⟨c.1, hnear c ha hy⟩))⟩
  obtain ⟨J₀, hJ₀, -, hsplit⟩ := LineFamily.exists_isSplit (R := max R₁ R₂)
    (G₀ := fun c => G c 0) (r := r) (b := fun c => c.1.length)
    (fun c => (hG c).isContact 0 (h0 c)) (fun c d hcd => hdis' hcd (h0 c) (h0 d))
    fun c y hy => (hR₂ c 0 (h0 c) y hy).trans_le (le_max_right _ _)
  refine ⟨max R₁ R₂, J₀, σ, hJ₀, fun s hs => ?_⟩
  have hgood : ∀ᶠ t in 𝓝[{t | 0 < s * (t - t₀)}] t₀, (HasMorseLinkChords (F t) (P t) ∧
      HasSimpleLines (unitConormal (F t) ∪ unitFibre (P t))) ∧
        (∀ s, ‖F t 0 s‖ < R₁) ∧ ‖P t‖ < R₁ := by
    have h1 : {t | 0 < s * (t - t₀)} ⊆ {t₀}ᶜ := fun t ht h1 => by
      rw [mem_singleton_iff.1 h1] at ht
      simp at ht
    exact (((h.eventually_hasMorseLinkChords hF hP).filter_mono (nhdsWithin_mono _ h1)).and
      ((eventually_hasSimpleLines hF hP h.notMem hl).filter_mono nhdsWithin_le_nhds)).and
        (hR₁.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, e, a, ht, he, ha0, hna⟩ := h.exists_times hF hP hG hs hgood
  choose hn ha hat hx hy using hna
  have ht0 : Tendsto t atTop (𝓝 t₀) := ht.mono_right nhdsWithin_le_nhds
  -- structures that are split near the pairs
  let b (n : ℕ) c : ℝ := if hc : σ c = s then a n ⟨c, hc⟩ else 0
  have hbq n (q : {c // σ c = s}) : b n q.1 = a n q := dif_pos q.2
  have hb n c : b n c ∈ Icc 0 (δ c) := by
    by_cases hc : σ c = s
    · exact hbq n ⟨c, hc⟩ ▸ Ioo_subset_Icc_self (ha n ⟨c, hc⟩)
    · simpa only [b, dif_neg hc] using h0 c
  have hb0 c : Tendsto (fun n => b n c) atTop (𝓝 0) := by
    by_cases hc : σ c = s
    · exact (ha0 ⟨c, hc⟩).congr fun n => (hbq n ⟨c, hc⟩).symm
    · simp only [b, dif_neg hc, tendsto_const_nhds]
  obtain ⟨J', hJ', hlim', hsp⟩ := hsplit (fun c n => G c (b n c))
    (fun c n => (hG c).isContact _ (hb n c)) (fun n c d hcd => hdis' hcd (hb n c) (hb n d))
    (fun c n y hy => (hR₂ c _ (hb n c) y hy).trans_le (le_max_right _ _)) fun c =>
      Compactness.tendstoSmoothlyOn_family
        (P := fun a ζ => ((G c a).base ζ, (G c a).direction ζ)) isOpen_Ioo isOpen_ball
        (hG c).contDiffOn ⟨neg_lt_zero.2 (hG c).pos, by linarith [(hG c).pos]⟩ (hb0 c)
  -- regular structures near them
  let O (c : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate}) : Set Phase :=
    {y | y.2 ≠ 0 ∧ unitCovector y ∈ cthickening (δ c / 2) c.1.segment}
  have h1 (n : ℕ) : ∃ J : Phase → Phase →L[ℝ] Phase, IsStructureClose (max R₁ R₂) n (J' n) J ∧
      (IsStandardRegular (F (t n)) J ∧ IsRegularLinkStructure (F (t n)) (P (t n)) J) ∧
      ∀ q : {c // σ c = s}, let x := e n (.inr (.inl q)); let y := e n (.inr (.inr q))
        x.degree = y.degree + 1 ∧ (∃ D : LinkDisc (F (t n)) (P (t n)) J, D.IsStrip x y) ∧
        ∀ D D' : LinkDisc (F (t n)) (P (t n)) J, D.IsStrip x y → D'.IsStrip x y →
          (∀ z ∈ puncturedHalf D.puncture, D.toFun z ∈ O q.1) →
          (∀ z ∈ puncturedHalf D'.puncture, D'.toFun z ∈ O q.1) →
            HalfMap.IsMoved (Units.posSubgroup ℝ) D.isDisc.halfMap D'.isDisc.halfMap := by
    obtain ⟨S, hS, hSr⟩ := (hJ' n).exists_isRegularStructure (ι := Unit) (K := fun _ => F (t n))
      (p := fun _ => P (t n)) (fun _ => (hn n).1.1) (fun _ => (hn n).1.2) (R := max R₁ R₂)
        fun _ => ⟨fun s => ((hn n).2.1 s).trans_le (le_max_left _ _),
          (hn n).2.2.trans_le (le_max_left _ _)⟩
    have h2 (q : {c // σ c = s}) := (hat n q ▸ (hG q.1).isFold (a n q)
      (Ioo_subset_Icc_self (ha n q)) : (G q.1 (a n q)).IsFold
        (conormalCone (F (t n)) ∪ fibreCone (P (t n))) _ _ _ _ _ _).eventually_strip (ha n q).1
      (hn n).1.1 (hJ' n) (hbq n q ▸ hsp q.1 n) (fun m => (hSr m ()).1.admissible) hS (hx n q)
      (hy n q) (O := O q.1) (fun y hy => (hG q.1).mem_region_of_unitCovector
        (Ioo_subset_Icc_self (ha n q)) hy.1 hy.2)
      (fun z hz hz0 => ⟨hz0, isClosed_cthickening.closure_subset
        ((continuousAt_unitCovector hz0).continuousWithinAt.mem_closure hz fun y hy => hy.2)⟩)
      fun z hz c hc => ⟨smul_ne_zero hc.ne' hz.1, (unitCovector_scaleFibre hc z).symm ▸ hz.2⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_all.2 fun q => (h2 q).2)
    obtain ⟨m, hm⟩ :=
      ((hS.comp (tendsto_add_atTop_nat M)).eventually_isStructureClose n).exists
    exact ⟨S (m + M), hm, ⟨(hSr _ ()).1, (hSr _ ()).2.1⟩, fun q =>
      ⟨(h2 q).1, hM _ (Nat.le_add_left _ _) q⟩⟩
  choose J hclose hr hst using h1
  have hlim := hlim'.of_isStructureClose hclose
  -- all strips of a pair are near its chords
  have h2 : ∀ᶠ n in atTop, ∀ q : {c // σ c = s}, ∀ D : LinkDisc (F (t n)) (P (t n)) (J n),
      D.IsStrip (e n (.inr (.inl q))) (e n (.inr (.inr q))) →
        ∀ z ∈ puncturedHalf D.puncture, D.toFun z ∈ O q.1 := by
    refine eventually_all.2 fun q => ?_
    filter_upwards [he.eventually_short (knotTendsto_of_family hF ht0)
      ((hP.continuous.tendsto t₀).comp ht0) h.notMem this (fun n => (hr n).1.admissible.1) hJ₀ hlim
      (half_pos (half_pos (hG q.1).pos))] with n hn D ⟨h3, h4, h5⟩ z hz
    refine ⟨D.fibre_ne_zero z hz, ?_⟩
    rcases hn D fun i => (h5 i).2 with h6 | ⟨-, b, h6, -, -, h7⟩
    · have h8 := h6 ⟨0, by omega⟩
      rw [h3, (h5 _).1, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h8
      exact absurd h8 (lt_irrefl _)
    · rw [h3, Equiv.symm_apply_apply] at h6
      obtain rfl : q.1.1 = b := h6
      have h8 := q.1.1.unitCovector_mem_cthickening (h7 z hz)
      rwa [mul_div_cancel₀ _ two_ne_zero] at h8
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  have hNt := tendsto_add_atTop_nat N
  exact ⟨fun n => t (n + N), fun n => e (n + N), fun n => J (n + N), ht.comp hNt,
    ⟨fun a => (he.start a).comp hNt, fun a => (he.length a).comp hNt, fun n => he.degree_eq _,
      fun n => he.isPure_iff _, fun n => he.isToKnot_iff _, fun n => he.isFromKnot_iff _⟩,
    hlim.comp hNt, fun n => ⟨(hr _).1, (hr _).2,
      fun q => (he.isPure_iff _ (.inr (.inl q))).trans (he.isPure_iff _ (.inr (.inr q))).symm,
      fun q => (hst _ q).1, fun q => (hst _ q).2.1, fun q D D' hD hD' => (hst _ q).2.2 D D' hD hD'
        (hN _ (Nat.le_add_left _ _) q D hD) (hN _ (Nat.le_add_left _ _) q D' hD')⟩⟩

end KnotContact

end
