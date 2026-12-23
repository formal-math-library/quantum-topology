/-
Straightening finitely many crosscuts of a convex cell at once.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.ConvexCrosscut
import Mathlib.Analysis.Convex.Topology

/-!
# Straightening finitely many crosscuts of a convex cell

Finitely many arcs across a compact convex set of the plane, with pairwise disjoint interiors and
pairwise different pairs of ends, are carried onto the chords between their ends by one
homeomorphism of the plane which moves no point off the interior of the set, provided that these
chords run through the interior.  The proof is by induction: one arc is straightened, its chord
cuts the set into two convex halves, and each other arc lies in one of them.

## Main results

* `Jordan.exists_homeomorph_straighten_chords`: the simultaneous straightening.
-/

open Set Topology ComplexConjugate

namespace Jordan

/-- The signed side of the line through `a` and `b` on which a point lies. -/
noncomputable def chordSide (a b z : ℂ) : ℝ :=
  ((z - a) * conj (b - a)).im

/-- The first end of a chord is on its line. -/
theorem chordSide_left (a b : ℂ) : chordSide a b a = 0 := by simp [chordSide]

/-- The second end of a chord is on its line. -/
theorem chordSide_right (a b : ℂ) : chordSide a b b = 0 := by
  simp [chordSide]
  ring

/-- Turning a chord round exchanges its two sides. -/
theorem chordSide_swap (a b z : ℂ) : chordSide b a z = -chordSide a b z := by
  simp only [chordSide, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The side of a line is an affine function. -/
theorem chordSide_combination (a b x y : ℂ) {u v : ℝ} (huv : u + v = 1) :
    chordSide a b (u • x + v • y) = u * chordSide a b x + v * chordSide a b y := by
  obtain rfl : v = 1 - u := eq_sub_iff_add_eq'.2 huv
  simp only [chordSide, Complex.real_smul, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The side of a line depends continuously on the point. -/
theorem continuous_chordSide (a b : ℂ) : Continuous (chordSide a b) := by
  unfold chordSide
  fun_prop

/-- A point of the line through two different points is an affine combination of them. -/
theorem exists_combination_of_chordSide_eq_zero {a b z : ℂ} (hab : a ≠ b)
    (h : chordSide a b z = 0) : ∃ t : ℝ, z = (1 - t) • a + t • b := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  refine ⟨((z - a) / (b - a)).re, ?_⟩
  have him : ((z - a) / (b - a)).im = 0 := by
    rw [Complex.div_im, ← sub_div]
    simp only [chordSide, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
    rw [show (z - a).im * (b - a).re - (z - a).re * (b - a).im = 0 by linarith, zero_div]
  have hre : ((((z - a) / (b - a)).re : ℝ) : ℂ) = (z - a) / (b - a) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, him])
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, hre]
  field_simp
  ring

/-- The interior of a part of the closed half plane of a chord lies in the open half plane. -/
theorem chordSide_pos_of_mem_interior {a b z : ℂ} (hab : a ≠ b) {A : Set ℂ}
    (hz : z ∈ interior (A ∩ {w | 0 ≤ chordSide a b w})) : 0 < chordSide a b z := by
  have hz' : z ∈ interior {w | 0 ≤ chordSide a b w} := interior_mono inter_subset_right hz
  have h0 : 0 ≤ chordSide a b z := interior_subset (s := {w | 0 ≤ chordSide a b w}) hz'
  refine h0.lt_of_ne fun heq => ?_
  have hcont : Continuous fun t : ℝ => z - (t : ℂ) * (Complex.I * (b - a)) := by fun_prop
  have hmem : (fun t : ℝ => z - (t : ℂ) * (Complex.I * (b - a))) ⁻¹'
      interior {w | 0 ≤ chordSide a b w} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by
      simpa using isOpen_interior.mem_nhds hz')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have h : 0 ≤ chordSide a b (z - ((ε / 2 : ℝ) : ℂ) * (Complex.I * (b - a))) :=
    interior_subset (s := {w | 0 ≤ chordSide a b w})
      (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith))
  have hd : 0 < Complex.normSq (b - a) := Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm)
  have hcalc : chordSide a b (z - ((ε / 2 : ℝ) : ℂ) * (Complex.I * (b - a))) =
      chordSide a b z - ε / 2 * Complex.normSq (b - a) := by
    simp only [chordSide, Complex.normSq_apply, Complex.mul_im, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcalc, ← heq] at h
  exact h.not_gt (sub_neg.2 (mul_pos (div_pos hε zero_lt_two) hd))

/-- A homeomorphism which fixes the complement of a set carries the set into itself. -/
theorem mapsTo_of_fix_compl {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) {U : Set X}
    (hg : ∀ z, z ∉ U → g z = z) : MapsTo g U U := fun z hz => by
  by_contra h
  exact h ((g.injective (hg _ h)).symm ▸ hz)

/-- Two points of the frontier of a convex set whose open segment runs through the interior are
the only points of the frontier on their line. -/
theorem mem_pair_of_chordSide_eq_zero {A : Set ℂ} (hA : Convex ℝ A) {a b z : ℂ} (hab : a ≠ b)
    (hai : a ∉ interior A) (hbi : b ∉ interior A)
    (hseg : openSegment ℝ a b ⊆ interior A) (hz : z ∈ A) (h : chordSide a b z = 0) :
    z ∈ openSegment ℝ a b ∨ z ∈ ({a, b} : Set ℂ) := by
  obtain ⟨t, rfl⟩ := exists_combination_of_chordSide_eq_zero hab h
  have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ interior A :=
    hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine absurd (hA.openSegment_interior_self_subset_interior hm hz ?_) hai
    have h1 : 0 < 1 / 2 - t := by linarith
    refine ⟨-t / (1 / 2 - t), (1 / 2) / (1 / 2 - t), div_pos (by linarith) h1,
      div_pos (by norm_num) h1, by rw [← add_div, div_eq_one_iff_eq h1.ne']; ring, ?_⟩
    have h1' : ((1 / 2 : ℂ) - t) ≠ 0 := by
      intro hc
      exact h1.ne' (by exact_mod_cast (show ((1 / 2 - t : ℝ) : ℂ) = 0 by push_cast; exact hc))
    apply mul_left_cancel₀ h1'
    simp only [Complex.real_smul, mul_add, ← mul_assoc]
    push_cast
    rw [mul_div_cancel₀ _ h1', mul_div_cancel₀ _ h1']
    ring
  · exact Or.inr (Or.inl (by simp))
  · rcases lt_trichotomy t 1 with ht' | rfl | ht'
    · exact Or.inl ⟨1 - t, t, by linarith, ht, by ring, rfl⟩
    · exact Or.inr (Or.inr (by simp))
    · refine absurd (hA.openSegment_interior_self_subset_interior hm hz ?_) hbi
      have h1 : 0 < t - 1 / 2 := by linarith
      refine ⟨(t - 1) / (t - 1 / 2), (1 / 2) / (t - 1 / 2), div_pos (by linarith) h1,
        div_pos (by norm_num) h1, by rw [← add_div, div_eq_one_iff_eq h1.ne']; ring, ?_⟩
      have h1' : ((t : ℂ) - 1 / 2) ≠ 0 := by
        intro hc
        exact h1.ne' (by exact_mod_cast (show ((t - 1 / 2 : ℝ) : ℂ) = 0 by push_cast; exact hc))
      apply mul_left_cancel₀ h1'
      simp only [Complex.real_smul, mul_add, ← mul_assoc]
      push_cast
      rw [mul_div_cancel₀ _ h1', mul_div_cancel₀ _ h1']
      ring

/-- The data of one arc across a convex cell whose chord runs through the interior. -/
structure IsChordArc (A L : Set ℂ) (p q : ℂ) : Prop where
  /-- The set is an arc between the two ends. -/
  isArc : IsArc L p q
  /-- The first end lies in the cell. -/
  left_mem : p ∈ A
  /-- The second end lies in the cell. -/
  right_mem : q ∈ A
  /-- The first end is not an interior point. -/
  left_notMem : p ∉ interior A
  /-- The second end is not an interior point. -/
  right_notMem : q ∉ interior A
  /-- Apart from its ends the arc runs through the interior. -/
  subset : L ⊆ interior A ∪ {p, q}
  /-- The open chord between the ends runs through the interior. -/
  chord : openSegment ℝ p q ⊆ interior A

/-- An arc across a convex cell that avoids a chord lies on one side of it. -/
theorem IsChordArc.side {A L : Set ℂ} {p q a b : ℂ} (h : IsChordArc A L p q) (hA : Convex ℝ A)
    (hab : a ≠ b) (hai : a ∉ interior A) (hbi : b ∉ interior A)
    (hseg : openSegment ℝ a b ⊆ interior A) (hmiss : ∀ z ∈ L, z ∉ openSegment ℝ a b) :
    (∀ z ∈ L, 0 ≤ chordSide a b z) ∧ (∀ z ∈ L, z ∉ ({p, q} : Set ℂ) → 0 < chordSide a b z) ∨
      (∀ z ∈ L, 0 ≤ chordSide b a z) ∧
        (∀ z ∈ L, z ∉ ({p, q} : Set ℂ) → 0 < chordSide b a z) := by
  obtain ⟨γ, hγ, hinj, himg, h0, h1⟩ := h.isArc
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, chordSide a b (γ t) ≠ 0 := by
    intro t ht hzero
    have hmem : γ t ∈ L := himg ▸ mem_image_of_mem γ (Ioo_subset_Icc_self ht)
    have hpq : γ t ∉ ({p, q} : Set ℂ) := by
      rintro (he | he)
      · exact ht.1.ne' (hinj (Ioo_subset_Icc_self ht) (left_mem_Icc.2 zero_le_one)
          (he.trans h0.symm))
      · exact ht.2.ne (hinj (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one)
          (he.trans h1.symm))
    have hint : γ t ∈ interior A := (h.subset hmem).resolve_right hpq
    rcases mem_pair_of_chordSide_eq_zero hA hab hai hbi hseg (interior_subset hint)
      hzero with hz | rfl | rfl
    · exact hmiss _ hmem hz
    · exact hai hint
    · exact hbi hint
  have hc : ContinuousOn (fun t => chordSide a b (γ t)) (Icc 0 1) :=
    (continuous_chordSide a b).comp_continuousOn hγ
  have key : ∀ (c d : ℂ), ContinuousOn (fun t => chordSide c d (γ t)) (Icc 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < chordSide c d (γ t)) →
      (∀ z ∈ L, 0 ≤ chordSide c d z) ∧
        (∀ z ∈ L, z ∉ ({p, q} : Set ℂ) → 0 < chordSide c d z) := by
    intro c d hcd hpos
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [← himg] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rw [← closure_Ioo (zero_ne_one' ℝ)] at ht hcd
      exact le_on_closure (fun x hx => (hpos x hx).le) continuousOn_const hcd ht
    · intro z hz hz'
      rw [← himg] at hz
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
      refine hpos t ⟨ht0.lt_of_ne ?_, ht1.lt_of_ne ?_⟩
      · rintro rfl
        exact hz' (Or.inl h0)
      · rintro rfl
        exact hz' (Or.inr h1)
  by_cases hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < chordSide a b (γ t)
  · exact Or.inl (key a b hc hpos)
  · refine Or.inr (key b a ?_ fun t ht => ?_)
    · simp only [chordSide_swap a b]
      exact hc.neg
    · push Not at hpos
      obtain ⟨t₀, ht₀, hle⟩ := hpos
      rw [chordSide_swap a b, neg_pos]
      by_contra hge
      push Not at hge
      obtain ⟨u, hu, hu0⟩ := isPreconnected_Ioo.intermediate_value ht₀ ht
        (hc.mono Ioo_subset_Icc_self) ⟨hle, hge⟩
      exact hne u hu hu0

/-- An arc across a convex cell on one side of a chord, with other ends, is such an arc of that
half of the cell. -/
theorem IsChordArc.half {A L : Set ℂ} {p q a b : ℂ} (h : IsChordArc A L p q) (hA : Convex ℝ A)
    (hab : a ≠ b) (hai : a ∉ interior A) (hbi : b ∉ interior A)
    (hseg : openSegment ℝ a b ⊆ interior A) (hne : ({p, q} : Set ℂ) ≠ {a, b})
    (hle : ∀ z ∈ L, 0 ≤ chordSide a b z)
    (hlt : ∀ z ∈ L, z ∉ ({p, q} : Set ℂ) → 0 < chordSide a b z) :
    IsChordArc (A ∩ {w | 0 ≤ chordSide a b w}) L p q := by
  have hpos : ∀ z ∈ interior A, 0 < chordSide a b z →
      z ∈ interior (A ∩ {w | 0 ≤ chordSide a b w}) := fun z hz hz' =>
    interior_maximal
      (inter_subset_inter interior_subset
        (fun w hw => (show (0 : ℝ) < chordSide a b w from hw).le))
      (isOpen_interior.inter (isOpen_lt continuous_const (continuous_chordSide a b))) ⟨hz, hz'⟩
  have hsub : interior (A ∩ {w | 0 ≤ chordSide a b w}) ⊆ interior A :=
    interior_mono inter_subset_left
  refine ⟨h.isArc, ⟨h.left_mem, hle _ h.isArc.left_mem⟩, ⟨h.right_mem, hle _ h.isArc.right_mem⟩,
    fun hm => h.left_notMem (hsub hm), fun hm => h.right_notMem (hsub hm), fun z hz => ?_, ?_⟩
  · by_cases hz' : z ∈ ({p, q} : Set ℂ)
    · exact Or.inr hz'
    · exact Or.inl (hpos z ((h.subset hz).resolve_right hz') (hlt z hz hz'))
  · intro z hz
    refine hpos z (h.chord hz) ?_
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
    rw [chordSide_combination a b p q huv]
    have hp0 := hle _ h.isArc.left_mem
    have hq0 := hle _ h.isArc.right_mem
    rcases hp0.lt_or_eq with hp | hp
    · exact add_pos_of_pos_of_nonneg (mul_pos hu hp) (mul_nonneg hv.le hq0)
    rcases hq0.lt_or_eq with hq | hq
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le hp0) (mul_pos hv hq)
    exfalso
    have key : ∀ w ∈ A, w ∉ interior A → chordSide a b w = 0 → w ∈ ({a, b} : Set ℂ) :=
      fun w hw hwi hw0 => (mem_pair_of_chordSide_eq_zero hA hab hai hbi hseg hw
        hw0).resolve_left fun hs => hwi (hseg hs)
    have hpab := key p h.left_mem h.left_notMem hp.symm
    have hqab := key q h.right_mem h.right_notMem hq.symm
    refine hne ?_
    have hpq := h.isArc.ne
    rcases hpab with rfl | rfl <;> rcases hqab with rfl | rfl
    · exact absurd rfl hpq
    · rfl
    · exact pair_comm _ _
    · exact absurd rfl hpq

/-- **Simultaneous straightening.**  Finitely many arcs across a compact convex set of the plane,
meeting only outside the interior, with pairwise different pairs of ends and with chords through
the interior, are the images of their chords under one homeomorphism of the plane that fixes
every point off the interior. -/
theorem exists_homeomorph_straighten_chords {ι : Type*} (s : Finset ι) (p q : ι → ℂ) :
    ∀ {A : Set ℂ} (L : ι → Set ℂ), Convex ℝ A → IsCompact A →
      (∀ i ∈ s, IsChordArc A (L i) (p i) (q i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z ∈ interior A, z ∈ L i → z ∉ L j) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ({p i, q i} : Set ℂ) ≠ {p j, q j}) →
      ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ interior A → g z = z) ∧
        ∀ i ∈ s, g '' segment ℝ (p i) (q i) = L i := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro A L hA hAc hL hdisj hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
    · exact ⟨Homeomorph.refl ℂ, fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    obtain hn' := hL n hn
    set a := p n with ha
    set b := q n with hb
    have hab : a ≠ b := hn'.isArc.ne
    have hsegA : segment ℝ a b ⊆ interior A ∪ {a, b} := by
      rw [← insert_endpoints_openSegment]
      rintro z (rfl | rfl | hz)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hn'.chord hz)
    have hfr : ∀ z ∈ A, z ∉ interior A → z ∈ frontier A := fun z hz hzi =>
      ⟨subset_closure hz, hzi⟩
    obtain ⟨Φ, hΦ, hΦn⟩ := exists_homeomorph_crosscut_of_convex hA hAc (isArc_segment hab)
      hn'.isArc (hfr _ hn'.left_mem hn'.left_notMem) (hfr _ hn'.right_mem hn'.right_notMem)
      hsegA hn'.subset
    have hΦs : ∀ z, z ∉ interior A → Φ.symm z = z := fun z hz =>
      Φ.injective (by rw [Φ.apply_symm_apply, hΦ z hz])
    let L' : ι → Set ℂ := fun i => Φ.symm '' L i
    have hL' : ∀ i ∈ s, IsChordArc A (L' i) (p i) (q i) := by
      intro i hi
      have h := hL i hi
      refine ⟨?_, h.left_mem, h.right_mem, h.left_notMem, h.right_notMem, ?_, h.chord⟩
      · have := h.isArc.image Φ.symm.continuous.continuousOn Φ.symm.injective.injOn
        rwa [hΦs _ h.left_notMem, hΦs _ h.right_notMem] at this
      · rintro _ ⟨z, hz, rfl⟩
        rcases h.subset hz with hz' | rfl | rfl
        · exact Or.inl (mapsTo_of_fix_compl Φ.symm hΦs hz')
        · exact Or.inr (Or.inl (hΦs _ h.left_notMem))
        · exact Or.inr (Or.inr (hΦs _ h.right_notMem))
    have hmiss : ∀ i ∈ s, i ≠ n → ∀ z ∈ L' i, z ∉ openSegment ℝ a b := by
      rintro i hi hin _ ⟨w, hw, rfl⟩ hmem
      have hwi : Φ (Φ.symm w) ∈ interior A := mapsTo_of_fix_compl Φ hΦ (hn'.chord hmem)
      rw [Φ.apply_symm_apply] at hwi
      refine hdisj i hi n hn hin w hwi hw ?_
      rw [← hΦn]
      exact ⟨_, openSegment_subset_segment _ _ _ hmem, Φ.apply_symm_apply w⟩
    -- the arcs on one side of the chord, straightened inside that half
    have step : ∀ c d : ℂ, c ≠ d → c ∉ interior A → d ∉ interior A →
        openSegment ℝ c d ⊆ interior A → ({c, d} : Set ℂ) = {a, b} → ∀ t : Finset ι,
        t ⊆ s.erase n →
        (∀ i ∈ t, (∀ z ∈ L' i, 0 ≤ chordSide c d z) ∧
          (∀ z ∈ L' i, z ∉ ({p i, q i} : Set ℂ) → 0 < chordSide c d z)) →
        ∃ g : ℂ ≃ₜ ℂ, (∀ z, chordSide c d z ≤ 0 ∨ z ∉ interior A → g z = z) ∧
          ∀ i ∈ t, g '' segment ℝ (p i) (q i) = L' i ∧
            ∀ z ∈ segment ℝ (p i) (q i), 0 ≤ chordSide c d z := by
      intro c d hcd hci hdi hcdA hpair t ht hside
      have hts : ∀ i ∈ t, i ∈ s ∧ i ≠ n := fun i hi =>
        ⟨Finset.mem_of_mem_erase (ht hi), Finset.ne_of_mem_erase (ht hi)⟩
      have hss : t ⊂ s := lt_of_le_of_lt ht (Finset.erase_ssubset hn)
      have hhalf : ∀ i ∈ t, IsChordArc (A ∩ {w | 0 ≤ chordSide c d w}) (L' i) (p i) (q i) :=
        fun i hi => (hL' i (hts i hi).1).half hA hcd hci hdi hcdA
          (hpair.symm ▸ hne i (hts i hi).1 n hn (hts i hi).2) (hside i hi).1 (hside i hi).2
      have hconv : Convex ℝ {w : ℂ | 0 ≤ chordSide c d w} := by
        intro x hx y hy u v hu hv huv
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [chordSide_combination c d x y huv]
        exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
      obtain ⟨g, hg, hgL⟩ := ih t hss L' (hA.inter hconv)
        (hAc.inter_right (isClosed_le continuous_const (continuous_chordSide c d))) hhalf
        (fun i hi j hj hij z hz hzi hzj => by
          obtain ⟨w, hw, rfl⟩ := hzi
          obtain ⟨w', hw', he⟩ := hzj
          obtain rfl : w' = w := Φ.symm.injective he
          have hwA : Φ (Φ.symm w') ∈ interior A :=
            mapsTo_of_fix_compl Φ hΦ (interior_mono inter_subset_left hz)
          rw [Φ.apply_symm_apply] at hwA
          exact hdisj i (hts i hi).1 j (hts j hj).1 hij w' hwA hw hw')
        (fun i hi j hj hij => hne i (hts i hi).1 j (hts j hj).1 hij)
      refine ⟨g, fun z hz => hg z fun hzm => ?_, fun i hi => ⟨hgL i hi, fun z hz => ?_⟩⟩
      · rcases hz with hz | hz
        · exact (chordSide_pos_of_mem_interior hcd hzm).not_ge hz
        · exact hz (interior_mono inter_subset_left hzm)
      · obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
        rw [chordSide_combination c d _ _ huv]
        exact add_nonneg (mul_nonneg hu ((hside i hi).1 _ (hhalf i hi).isArc.left_mem))
          (mul_nonneg hv ((hside i hi).1 _ (hhalf i hi).isArc.right_mem))
    let P : ι → Prop := fun i => (∀ z ∈ L' i, 0 ≤ chordSide a b z) ∧
      ∀ z ∈ L' i, z ∉ ({p i, q i} : Set ℂ) → 0 < chordSide a b z
    obtain ⟨g₁, hg₁, hg₁L⟩ := step a b hab hn'.left_notMem
      hn'.right_notMem hn'.chord rfl ((s.erase n).filter P) (Finset.filter_subset _ _)
      fun i hi => (Finset.mem_filter.1 hi).2
    obtain ⟨g₂, hg₂, hg₂L⟩ := step b a hab.symm hn'.right_notMem
      hn'.left_notMem (openSegment_symm ℝ b a ▸ hn'.chord) (pair_comm b a)
      ((s.erase n).filter fun i => ¬P i) (Finset.filter_subset _ _) fun i hi => by
        obtain ⟨hi, hP⟩ := Finset.mem_filter.1 hi
        exact ((hL' i (Finset.mem_of_mem_erase hi)).side hA hab
          hn'.left_notMem hn'.right_notMem hn'.chord
          (hmiss i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))).resolve_left hP
    refine ⟨(g₁.trans g₂).trans Φ, fun z hz => ?_, fun i hi => ?_⟩
    · simp only [Homeomorph.trans_apply]
      rw [hg₁ z (Or.inr hz), hg₂ z (Or.inr hz), hΦ z hz]
    have hfix₂ : ∀ z, 0 ≤ chordSide a b z → g₂ z = z := fun z hz =>
      hg₂ z (Or.inl (by rw [chordSide_swap a b]; exact neg_nonpos.2 hz))
    have hfix₁ : ∀ z, 0 ≤ chordSide b a z → g₁ z = z := fun z hz =>
      hg₁ z (Or.inl (by rw [chordSide_swap b a]; exact neg_nonpos.2 hz))
    have hcomp : ∀ S : Set ℂ, ((g₁.trans g₂).trans Φ) '' S = Φ '' (g₂ '' (g₁ '' S)) := fun S => by
      simp only [image_image, Homeomorph.trans_apply]
      rfl
    rw [hcomp]
    by_cases hin : i = n
    · subst hin
      have h0 : ∀ z ∈ segment ℝ a b, chordSide a b z = 0 := by
        rintro _ ⟨u, v, -, -, huv, rfl⟩
        rw [chordSide_combination a b a b huv, chordSide_left, chordSide_right]
        ring
      rw [image_congr (g := id) (fun z hz => hfix₁ z (by rw [chordSide_swap a b, h0 z hz]; simp)),
        image_id, image_congr (g := id) (fun z hz => hfix₂ z (h0 z hz).ge), image_id, hΦn]
    have hback : Φ '' L' i = L i := by
      simp only [L', image_image, Homeomorph.apply_symm_apply, image_id']
    have hmem : i ∈ s.erase n := Finset.mem_erase.2 ⟨hin, hi⟩
    by_cases hP : P i
    · rw [(hg₁L i (Finset.mem_filter.2 ⟨hmem, hP⟩)).1,
        image_congr (g := id) (fun z hz => hfix₂ z (hP.1 z hz)), image_id, hback]
    · obtain ⟨h₂, h₂'⟩ := hg₂L i (Finset.mem_filter.2 ⟨hmem, hP⟩)
      rw [image_congr (g := id) (fun z hz => hfix₁ z (h₂' z hz)), image_id, h₂, hback]

end Jordan
