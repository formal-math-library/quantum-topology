/-
Graph-like elements of the forked stick with two coloured points.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.ForkBand
import Canon.Lemmas.FurtherTheory.GraphLike.Link
import Canon.Lemmas.FurtherTheory.GraphLike.RingAction

/-!
# Graph-like elements with two coloured points

On the loop of the annulus with a forked stick, the trunk coloured zero and the two prongs one,
the coloured graph is the flat band through the fork, and the circle round the hole acts from
above.  So there are graph-like elements for every colour of the loop.

## Main results

* `FurtherTheory.ForkBand.band_isColouredRelSkein`: the band is the element of the coloured graph.
* `FurtherTheory.ForkBand.exists_isRelGraphLikeElement`: the graph-like elements exist.
-/

open scoped Manifold
open Set Skein Skein.RingGraph Skein.ForkGraph WRT

noncomputable section

namespace FurtherTheory.ForkBand

/-- The colours of the prongs one and the others zero. -/
abbrev prongColour : Fin 4 → ℕ := ![0, 0, 1, 1]

/-- A vertex is univalent exactly when it is a tip. -/
theorem card_halfEdges_eq_one_iff (v : Fin 4) :
    (graph.halfEdges v).card = 1 ↔ v = 2 ∨ v = 3 := by
  simp only [StripGraph.halfEdges, graph, ends]
  revert v
  decide

/-- The angle at which the middle line enters a prong, as a parameter of the line. -/
def threshold : ℝ := Real.arcsin (3 / 5) / Real.pi

/-- The sine and cosine there, and its place in `[0, 1/2]`. -/
theorem threshold_spec :
    Real.sin (Real.pi * threshold) = 3 / 5 ∧ Real.cos (Real.pi * threshold) = 4 / 5 ∧
      threshold ∈ Icc (0 : ℝ) (1 / 2) := by
  have hπ := Real.pi_pos
  have h : Real.pi * threshold = Real.arcsin (3 / 5) := mul_div_cancel₀ _ hπ.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h, Real.sin_arcsin (by norm_num) (by norm_num)]
  · rw [h, Real.cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · exact div_nonneg (Real.arcsin_nonneg.2 (by norm_num)) hπ.le
  · rw [threshold, div_le_iff₀ hπ]
    linarith [Real.arcsin_le_pi_div_two (3 / 5)]

/-- On the first half of the line the height falls strictly. -/
theorem sin_lt {s s' : ℝ} (h0 : 0 ≤ s) (h : s < s') (h1 : s' ≤ 1 / 2) :
    Real.sin (Real.pi * s) < Real.sin (Real.pi * s') := by
  have hπ := Real.pi_pos
  have hmem : ∀ u ∈ Icc (0 : ℝ) (1 / 2), Real.pi * u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun u hu => ⟨by linarith [mul_nonneg hπ.le hu.1],
      by linarith [mul_le_mul_of_nonneg_left hu.2 hπ.le]⟩
  exact Real.strictMonoOn_sin (hmem s ⟨h0, by linarith⟩) (hmem s' ⟨by linarith, h1⟩)
    (mul_lt_mul_of_pos_left h hπ)

/-- On the first half of the line, being below `3/5` is being before the threshold. -/
theorem sin_le_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.sin (Real.pi * s) ≤ 3 / 5 ↔ s ≤ threshold := by
  obtain ⟨h35, -, ht0, ht1⟩ := threshold_spec
  rw [← h35]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hlt
    exact absurd h (not_le.2 (sin_lt ht0 hlt hs.2))
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (sin_lt hs.1 h ht1).le

/-- The height of the middle line. -/
theorem line_height (s : ℝ) : (bandParam (s, 0)).2 = 4 - 5 / 3 * Real.sin (Real.pi * s) := by
  simp [bandParam]

/-- Where the middle line is above the trapezoid. -/
theorem three_le_height_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    3 ≤ (bandParam (s, 0)).2 ↔ s ≤ threshold ∨ 1 - threshold ≤ s := by
  rw [line_height]
  obtain ⟨-, -, ht0, ht1⟩ := threshold_spec
  rcases le_total s (1 / 2) with h | h
  · rw [show (3 : ℝ) ≤ 4 - 5 / 3 * Real.sin (Real.pi * s) ↔ Real.sin (Real.pi * s) ≤ 3 / 5 by
      constructor <;> intro <;> linarith, sin_le_iff ⟨hs.1, h⟩]
    exact ⟨Or.inl, fun h' => h'.elim id fun h'' => by linarith⟩
  · have e : Real.sin (Real.pi * s) = Real.sin (Real.pi * (1 - s)) := by
      rw [← Real.sin_pi_sub]; ring_nf
    rw [e, show (3 : ℝ) ≤ 4 - 5 / 3 * Real.sin (Real.pi * (1 - s)) ↔
      Real.sin (Real.pi * (1 - s)) ≤ 3 / 5 by constructor <;> intro <;> linarith,
      sin_le_iff ⟨by linarith [hs.2], by linarith⟩]
    exact ⟨fun h' => Or.inr (by linarith), fun h' => h'.elim (fun h'' => by linarith)
      fun h'' => by linarith⟩

/-- The parameter at which the middle line enters the trapezoid from a prong, and its end. -/
def mark (c b : Bool) : ℝ :=
  if c then (if b then 1 else 1 - threshold) else (if b then 0 else threshold)

/-- The marks lie in `[0, 1]`. -/
theorem mark_mem (c b : Bool) : mark c b ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, ht0, ht1⟩ := threshold_spec
  cases c <;> cases b <;> simp [mark] <;> first | positivity | (constructor <;> linarith)

/-- The part of the line in a prong. -/
def piece (c : Bool) : Set ℝ :=
  if c then Icc (1 - threshold) 1 else Icc 0 threshold

/-- The line at a mark is the middle of an end of the prong. -/
theorem line_mark (c b : Bool) :
    line (mark c b) = strip (if c then 3 else 2) ((if b then 1 else 0 : ℝ), 0) := by
  obtain ⟨hsin, hcos, -, -⟩ := threshold_spec
  have hsin' : Real.sin (Real.pi * (1 - threshold)) = 3 / 5 := by
    rw [mul_sub, mul_one, Real.sin_pi_sub, hsin]
  have hcos' : Real.cos (Real.pi * (1 - threshold)) = -(4 / 5) := by
    rw [mul_sub, mul_one, Real.cos_pi_sub, hcos]
  rw [strip_eq (by cases c <;> decide), line]
  congr 1
  cases c <;> cases b <;> refine Prod.ext ?_ ?_ <;>
    simp [mark, bandParam, shape, param, prongParam, radialParam, prong, sign, hsin, hcos, hsin',
      hcos'] <;> norm_num

/-- A prong meets the middle line in its piece. -/
theorem line_inter_prong (c : Bool) :
    line '' Icc 0 1 ∩ strip (if c then 3 else 2) '' ForkGraph.rect = line '' piece c := by
  obtain ⟨-, -, ht0, ht1⟩ := threshold_spec
  have hn : (if c then 3 else 2 : Fin 4) ≠ 0 := by cases c <;> decide
  have hsub : piece c ⊆ Icc (0 : ℝ) 1 := by
    cases c <;> intro s hs <;> simp [piece] at hs <;> constructor <;> linarith [hs.1, hs.2]
  ext x
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, q, hq, he⟩
    have h0 : (s, (0 : ℝ)) ∈ ForkGraph.rect := ⟨hs, by norm_num⟩
    have hu := param_unit hn hq
    rw [strip_eq hn] at he
    obtain ⟨hp, -⟩ :=
      half_eq_half ⟨by linarith [hu.1], by linarith [hu.2]⟩ (bandParam_unit h0) he
    obtain ⟨hσ, -, hb, -⟩ := bandParam_mem h0
    rcases (param_mem hn hq).2 with ⟨h1, -⟩ | ⟨c', hc', h3, h5⟩
    · cases c <;> exact absurd h1 (by decide)
    obtain rfl : c = c' := by cases c <;> cases c' <;> simp at hc' <;> rfl
    have h3' : 3 ≤ (bandParam (s, 0)).2 := by rw [← hp, h3]; linarith [hq.1.1]
    obtain ⟨b, hb, hbs⟩ := hb h3'
    rw [hp] at h5
    obtain rfl : b = c := by
      by_contra hne
      exact prong_disjoint (u := (bandParam (s, 0)).1 - 1 / 2) (by linarith) (by linarith) hne
    refine ⟨s, ?_, rfl⟩
    have hpiece := (three_le_height_iff hs).1 h3'
    cases b
    · have : s ≤ 1 / 2 := hbs.1 rfl
      exact ⟨hs.1, hpiece.elim id fun h => by linarith⟩
    · have : 1 / 2 < s := not_le.1 fun h => absurd (hbs.2 h) (by simp)
      exact ⟨hpiece.elim (fun h => by linarith) id, hs.2⟩
  · rintro ⟨s, hs, rfl⟩
    have h01 := hsub hs
    have h0 : (s, (0 : ℝ)) ∈ ForkGraph.rect := ⟨h01, by norm_num⟩
    refine ⟨⟨s, h01, rfl⟩, ?_⟩
    obtain ⟨hσ, -, hb, -⟩ := bandParam_mem h0
    have h3 : 3 ≤ (bandParam (s, 0)).2 := (three_le_height_iff h01).2 (by
      cases c
      · exact Or.inl hs.2
      · exact Or.inr hs.1)
    obtain ⟨b, hb, hbs⟩ := hb h3
    obtain rfl : b = c := by
      have h45 : threshold < 1 / 2 := by
        refine lt_of_le_of_ne ht1 fun h => ?_
        have := threshold_spec.1
        rw [h, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at this
        norm_num at this
      cases c
      · exact hbs.2 (by linarith [hs.2])
      · by_contra hne
        have := hbs.1 (by simpa using hne)
        linarith [hs.1]
    have hd : 0 < 5 - (bandParam (s, 0)).2 := by linarith [hσ.2]
    refine ⟨((bandParam (s, 0)).2 - 3,
      64 * ((bandParam (s, 0)).1 - 1 / 2 - prong b) / (5 - (bandParam (s, 0)).2)),
      ⟨⟨by linarith, by linarith [hσ.2]⟩, ?_⟩, ?_⟩
    · rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_of_pos hd, div_le_one hd]
      norm_num at hb ⊢
      linarith
    · rw [strip_eq hn, line]
      congr 1
      have key : prongParam b ((bandParam (s, 0)).2 - 3,
          64 * ((bandParam (s, 0)).1 - 1 / 2 - prong b) / (5 - (bandParam (s, 0)).2)) =
            bandParam (s, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [prongParam, radialParam]; field_simp; ring
        · simp [prongParam, radialParam]
      cases b <;> exact key

/-- The trapezoid meets the middle line in its middle piece. -/
theorem line_inter_crotch :
    line '' Icc 0 1 ∩ disc 1 = line '' Icc threshold (1 - threshold) := by
  obtain ⟨hsin, -, ht0, ht1⟩ := threshold_spec
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, (bandParam (s, 0)).2 ≤ 3 →
      s ∈ Icc threshold (1 - threshold) := by
    intro s hs h3
    rw [line_height] at h3
    constructor
    · by_contra! hlt
      linarith [sin_lt hs.1 hlt ht1]
    · by_contra! hlt
      have := sin_lt (s := 1 - s) (by linarith [hs.2]) (by linarith : 1 - s < threshold) ht1
      rw [mul_sub, mul_one, Real.sin_pi_sub] at this
      linarith
  ext x
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, y, hy, he⟩
    have h0 : (s, (0 : ℝ)) ∈ ForkGraph.rect := ⟨hs, by norm_num⟩
    obtain ⟨hy0, hyv⟩ := paramDisc_mem hy
    obtain ⟨hp, -⟩ := half_eq_half hy0 (bandParam_unit h0) he
    refine ⟨s, hmid s hs ?_, rfl⟩
    rcases hyv with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨b, h, -⟩
    · exact absurd h (by decide)
    · rw [← hp]; exact h.2
    · cases b <;> exact absurd h (by decide)
  · rintro ⟨s, hs, rfl⟩
    have h01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h0 : (s, (0 : ℝ)) ∈ ForkGraph.rect := ⟨h01, by norm_num⟩
    obtain ⟨hσ, hu, -, -⟩ := bandParam_mem h0
    refine ⟨⟨s, h01, rfl⟩, !₂[(bandParam (s, 0)).1, (bandParam (s, 0)).2],
      ⟨⟨by simp; linarith [hσ.1], ?_⟩, ?_⟩, by simp [line]⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [line_height]
      suffices 3 / 5 ≤ Real.sin (Real.pi * s) by linarith
      rcases le_total s (1 / 2) with h | h
      · rw [← hsin]
        rcases hs.1.eq_or_lt with rfl | h'
        · exact le_rfl
        · exact (sin_lt ht0 h' h).le
      · rw [← hsin, ← Real.sin_pi_sub (Real.pi * s), ← mul_one_sub]
        rcases (show threshold ≤ 1 - s by linarith [hs.2]).eq_or_lt with h' | h'
        · rw [← h']
        · exact (sin_lt ht0 h' (by linarith)).le
    · simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hh : (bandParam (s, 0)).2 ≤ 3 := by
        by_contra! hlt
        rcases (three_le_height_iff h01).1 hlt.le with h | h
        · obtain rfl : s = threshold := le_antisymm h hs.1
          rw [line_height, hsin] at hlt
          linarith
        · obtain rfl : s = 1 - threshold := le_antisymm hs.2 h
          rw [line_height, mul_sub, mul_one, Real.sin_pi_sub, hsin] at hlt
          linarith
      linarith

/-- The middle line is the tangle state of the coloured fork. -/
theorem isTangleState_line
    (D : ∀ e, TemperleyLiebB.Diagram (prongColour e) (prongColour e)) :
    graph.IsTangleState prongColour D (line '' Icc 0 1) := by
  obtain ⟨-, -, ht0, ht1⟩ := threshold_spec
  have hc : cableCentre 1 0 = 0 := by norm_num [cableCentre]
  have hpt : ∀ (c b : Bool) (k : Fin (prongColour (if c then 3 else 2))),
      graph.endPoint prongColour (if c then 3 else 2) b k = line (mark c b) := by
    intro c b k
    rw [line_mark]
    cases c
    · exact congrArg (fun u : ℝ => strip 2 ((if b then 1 else 0 : ℝ), u))
        ((congrArg (cableCentre 1) (Subsingleton.elim (α := Fin 1) k 0)).trans hc)
    · exact congrArg (fun u : ℝ => strip 3 ((if b then 1 else 0 : ℝ), u))
        ((congrArg (cableCentre 1) (Subsingleton.elim (α := Fin 1) k 0)).trans hc)
  have hlow : ∀ x ∈ line '' Icc 0 1, ∀ (b : Bool) (q : ℝ × ℝ), q.1 ∈ Icc (0 : ℝ) 1 →
      q.2 ≤ 2 → half b q ≠ x := by
    rintro _ ⟨s, hs, rfl⟩ b q hq hq2 he
    have h0 : (s, (0 : ℝ)) ∈ ForkGraph.rect := ⟨hs, by norm_num⟩
    rw [(half_eq_half hq (bandParam_unit h0) he).1] at hq2
    linarith [(bandParam_mem h0).1.1]
  have hstrip : ∀ e : Fin 4, e = 0 ∨ e = 1 → ∀ x ∈ line '' Icc 0 1,
      x ∉ strip e '' ForkGraph.rect := by
    rintro e (rfl | rfl) x hx ⟨q, hq, rfl⟩
    · exact hlow _ hx false q hq.1 (by linarith [hq.2.2]) rfl
    · have hu := param_unit (e := 1) (by decide) hq
      exact hlow _ hx true (param 1 q) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        (by simp [param, trunkParam, radialParam]; linarith [hq.1.2]) (strip_eq (by decide) q).symm
  have hrect : ∀ (b : Bool) {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 →
      ((if b then 1 else 0 : ℝ), u) ∈ ForkGraph.rect := fun b u hu => ⟨by cases b <;> simp, hu⟩
  refine ⟨?_, fun e b => ?_, fun e x hx => ?_, fun v hv x hx => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (band_mem (q := (s, 0)) ⟨hs, by norm_num⟩).1.1
  · have key : ∀ c : Bool, line '' Icc 0 1 ∩
        (fun u => strip (if c then 3 else 2) ((if b then 1 else 0 : ℝ), u)) '' Icc (-1) 1 =
          range (graph.endPoint prongColour (if c then 3 else 2) b) := by
      intro c
      ext y
      constructor
      · rintro ⟨hy, u, hu, rfl⟩
        obtain ⟨s, hs, he⟩ := (line_inter_prong c).subset
          ⟨hy, mem_image_of_mem _ (hrect b hu)⟩
        have hs01 : s ∈ Icc (0 : ℝ) 1 := by
          cases c <;> simp [piece] at hs <;> constructor <;> linarith [hs.1, hs.2]
        have h0 : (s, (0 : ℝ)) ∈ ForkGraph.rect := ⟨hs01, by norm_num⟩
        have hn : (if c then 3 else 2 : Fin 4) ≠ 0 := by cases c <;> decide
        have hpu := param_unit hn (hrect b hu)
        beta_reduce at he
        rw [strip_eq hn, line] at he
        have hh := congrArg Prod.snd (half_eq_half (bandParam_unit h0)
          ⟨by linarith [hpu.1], by linarith [hpu.2]⟩ he).1
        refine ⟨⟨0, by cases c <;> decide⟩, ?_⟩
        rw [hpt]
        show _ = ForkGraph.strip _ _
        rw [strip_eq hn, ← he]
        suffices s = mark c b by rw [this]; rfl
        cases b
        · have h3 : (bandParam (s, 0)).2 = 3 := by
            rw [hh]; cases c <;> simp [param, prongParam, radialParam]
          rw [line_height] at h3
          have h35 : Real.sin (Real.pi * s) = 3 / 5 := by linarith
          cases c <;> simp [piece] at hs <;> simp only [mark, Bool.false_eq_true, if_false, if_true]
          · refine le_antisymm hs.2 ?_
            by_contra! hlt
            linarith [threshold_spec.1, sin_lt hs.1 hlt ht1]
          · refine le_antisymm ?_ (by linarith [hs.1])
            by_contra! hlt
            have := sin_lt (s := 1 - s) (by linarith [hs.2]) (by linarith : 1 - s < threshold) ht1
            rw [mul_sub, mul_one, Real.sin_pi_sub] at this
            linarith [threshold_spec.1]
        · have h4 : (bandParam (s, 0)).2 = 4 := by
            rw [hh]; cases c <;> simp [param, prongParam, radialParam] <;> norm_num
          rcases (bandParam_mem h0).2.2.2.1 h4 with h | h <;>
            cases c <;> simp [piece, mark] at hs ⊢ <;> linarith [hs.1, hs.2]
      · rintro ⟨k, rfl⟩
        rw [hpt]
        refine ⟨⟨_, mark_mem c b, rfl⟩, 0, by norm_num, ?_⟩
        exact (line_mark c b).symm
    have hempty : ∀ e : Fin 4, e = 0 ∨ e = 1 → line '' Icc 0 1 ∩
        (fun u => strip e ((if b then 1 else 0 : ℝ), u)) '' Icc (-1) 1 =
          range (graph.endPoint prongColour e b) := by
      intro e he
      have : IsEmpty (Fin (prongColour e)) := by
        rcases he with rfl | rfl <;> exact Fin.isEmpty
      rw [range_eq_empty]
      refine eq_empty_of_forall_notMem ?_
      rintro y ⟨hy, u, hu, rfl⟩
      exact hstrip e he _ hy (mem_image_of_mem _ (hrect b hu))
    fin_cases e
    · exact hempty 0 (Or.inl rfl)
    · exact hempty 1 (Or.inr rfl)
    · exact key false
    · exact key true
  · have key : ∀ c : Bool, x ∈ line '' Icc 0 1 ∩ strip (if c then 3 else 2) '' ForkGraph.rect →
        ∃ a, connectedComponentIn
          (line '' Icc 0 1 ∩ strip (if c then 3 else 2) '' ForkGraph.rect) x ∩
            range (graph.diagramPoint prongColour (if c then 3 else 2)) =
          {graph.diagramPoint prongColour (if c then 3 else 2) a,
            graph.diagramPoint prongColour (if c then 3 else 2)
              ((D (if c then 3 else 2)).1 a)} := by
      intro c hx
      have hpre : IsPreconnected (line '' piece c) := by
        cases c <;> exact isPreconnected_Icc.image _ continuous_line.continuousOn
      rw [line_inter_prong] at hx ⊢
      have hmem : ∀ b, line (mark c b) ∈ line '' piece c := fun b => mem_image_of_mem _ (by
        cases c <;> cases b <;> simp [mark, piece] <;> linarith)
      have hle : prongColour (if c then 3 else 2) ≤ 1 := by cases c <;> simp
      have := subsingleton_diagram hle
      rw [hpre.connectedComponentIn hx, Subsingleton.elim (D _) (TemperleyLiebB.Diagram.id _)]
      let k : Fin (prongColour (if c then 3 else 2)) := ⟨0, by cases c <;> decide⟩
      have hk : ∀ k' : Fin (prongColour (if c then 3 else 2)), k' = k := fun k' => Fin.ext (by
        have := k'.2
        have : (k : ℕ) = 0 := rfl
        omega)
      refine ⟨Sum.inl k, ?_⟩
      ext y
      constructor
      · rintro ⟨-, (k' | k'), rfl⟩ <;> rw [hk k']
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(congrArg (· ∈ line '' piece c) (hpt c false k)).mpr (hmem false),
            mem_range_self _⟩
        · exact ⟨(congrArg (· ∈ line '' piece c) (hpt c true k)).mpr (hmem true),
            mem_range_self _⟩
    fin_cases e
    · exact absurd hx.2 (hstrip 0 (Or.inl rfl) x hx.1)
    · exact absurd hx.2 (hstrip 1 (Or.inr rfl) x hx.1)
    · exact key false hx
    · exact key true hx
  · have h1 : v = 1 := by
      rw [ne_eq, card_halfEdges_eq_one_iff] at hv
      obtain ⟨y, hy, rfl⟩ := hx.2
      obtain ⟨hy0, ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨b, rfl, -⟩⟩ := paramDisc_mem hy
      · exact absurd rfl (hlow _ hx.1 true (y 0, y 1) hy0 (by linarith [h.2]))
      · rfl
      · exact absurd (by cases b <;> simp) hv
    subst h1
    have hh : graph.halfEdges 1 = {(1, true), (2, false), (3, false)} := by
      simp only [StripGraph.halfEdges, graph, ends]; decide
    refine ⟨(2, false), by rw [hh]; simp, (3, false), by rw [hh]; simp, by decide,
      ⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    change connectedComponentIn (line '' Icc 0 1 ∩ disc 1) x ∩ _ = _
    have hx' : x ∈ line '' Icc 0 1 ∩ disc 1 := hx
    rw [line_inter_crotch] at hx' ⊢
    rw [(isPreconnected_Icc.image _ continuous_line.continuousOn).connectedComponentIn hx']
    have hmem : ∀ c, line (mark c false) ∈ line '' Icc threshold (1 - threshold) := fun c =>
      mem_image_of_mem _ (by cases c <;> simp [mark] <;> linarith)
    ext y
    constructor
    · rintro ⟨-, h, hmem', k, rfl⟩
      rw [hh] at hmem'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
      rcases hmem' with rfl | rfl | rfl
      · exact k.elim0
      · exact Or.inl ((hpt false false k).trans (hpt false false _).symm)
      · exact Or.inr ((hpt true false k).trans (hpt true false _).symm)
    · rintro (rfl | rfl)
      · exact ⟨(hpt false false _).symm ▸ hmem false, (2, false), by rw [hh]; simp, _, rfl⟩
      · exact ⟨(hpt true false _).symm ▸ hmem true, (3, false), by rw [hh]; simp, _, rfl⟩

/-- The two points are the cables of the tips coloured one. -/
theorem isPointCable_points : graph.IsPointCable prongColour points := by
  have hends : graph.pointEnds = {(2, true), (3, true)} := by
    simp only [StripGraph.pointEnds, StripGraph.halfEdges, graph, ends]; decide
  have hpos : ∀ i : Fin 2, 0 < prongColour (if i = 0 then 2 else 3) := by decide
  refine ⟨{
    toFun := fun i => ⟨⟨(if i = 0 then 2 else 3, true), by rw [hends]; fin_cases i <;> simp⟩,
      ⟨0, hpos i⟩⟩
    invFun := fun s => if s.1.1.1 = 2 then 0 else 1
    left_inv := fun i => by fin_cases i <;> simp
    right_inv := ?_ }, fun i => ⟨1, Or.inl rfl, fun t _ => ?_⟩⟩
  · rintro ⟨⟨h, hm⟩, k⟩
    have hm' := hm
    simp only [hends, Finset.mem_insert, Finset.mem_singleton] at hm'
    rcases hm' with rfl | rfl <;>
      exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Fin.ext (by
        show 0 = (k : ℕ)
        exact (Nat.lt_one_iff.1 k.2).symm)))
  · fin_cases i <;>
      simp [points, cableStrand, cableCentre]

/-- **The flat band through the fork is the element of the coloured graph.** -/
theorem band_isColouredRelSkein (o : Manifold.Orientation (𝓡 2) region) (A : ℂˣ) :
    graph.IsColouredRelSkein o A prongColour points
      (RelSkeinModule.mk (thickenedOrientation o) (graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) points
        ℂ A (band '' ForkGraph.rect)) := by
  have hle : ∀ e, prongColour e ≤ 1 := by decide
  have := fun e => subsingleton_diagram (hle e)
  refine ⟨isPointCable_points, fun _ => band '' ForkGraph.rect,
    fun D => ⟨?_, _, isTangleState_line D, isRelFramingOf_band⟩, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨mem_univ _, rfl⟩
  · rw [Fintype.sum_subsingleton _ (fun _ => TemperleyLiebB.Diagram.id _),
      Finset.prod_eq_one fun e _ => repr_jonesWenzl_le_one _ (hle e) _, one_smul]

/-- The circle round the hole acts from above on the tangles ending in the two points. -/
theorem exists_isLoopAction_fork (o : Manifold.Orientation (𝓡 2) region) (A : ℂˣ) (i : Fin 1) :
    ∃ T, IsLoopAction graph (![0] : Fin 1 → Fin 4) o A points i T := by
  have hsingle : (Pi.single ((![0] : Fin 1 → Fin 4) i) 1 : Fin 4 → ℕ) = ![1, 0, 0, 0] := by
    rw [Subsingleton.elim i 0]
    funext e
    fin_cases e <;> simp
  have hring : StripGraphExamples.ring.pointSurface ⊆ graph.pointSurface := by
    rintro x (h | h)
    · obtain ⟨v, -, hx⟩ := mem_iUnion₂.1 h
      refine Or.inl (mem_iUnion₂.2 ⟨0, fun hc => ?_, ?_⟩)
      · rcases (card_halfEdges_eq_one_iff 0).1 hc with hc | hc <;> exact absurd hc (by decide)
      · show x ∈ disc 0
        rw [disc_zero]
        exact hx
    · obtain ⟨e, hx⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨0, hx⟩)
  have hcore : ∀ (b : Bool) (q : ℝ × ℝ), half b q ∈ core ↔ q.2 = 0 := fun b q => by
    show ‖halfPlane b q‖ = 2 ↔ _
    rw [norm_halfPlane, ← radius_zero]
    exact radius_strictMono.injective.eq_iff
  have hline : ∀ b, core ∩ half b '' ForkGraph.rect = half b '' (Icc 0 1 ×ˢ {0}) := fun b => by
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      exact ⟨q, ⟨hq.1, (hcore b q).1 hx⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hcore b q).2 hq.2, q, ⟨hq.1, by rw [show q.2 = 0 from hq.2]; norm_num⟩, rfl⟩
  have hcomp : ∀ b, ∀ x ∈ half b '' (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}),
      connectedComponentIn (half b '' (Icc 0 1 ×ˢ {0})) x = half b '' (Icc 0 1 ×ˢ {0}) :=
    fun b x hx => ((isPreconnected_Icc.prod isPreconnected_singleton).image _
      (contMDiff_half b).continuous.continuousOn).connectedComponentIn hx
  let c : Fin 4 → ℕ := ![1, 0, 0, 0]
  have hpt : ∀ (b e : Bool) (k : Fin (c 0)),
      graph.endPoint c 0 e k = half b (if e then 1 else 0, 0) := fun b e k => by
    rw [half_end b false e 0]
    exact congrArg (fun u : ℝ => half false ((if e then 1 else 0 : ℝ), u))
      (by rw [Subsingleton.elim (α := Fin 1) k 0]; norm_num [c, cableCentre])
  have hmem : ∀ (b e : Bool) (k : Fin (c 0)),
      graph.endPoint c 0 e k ∈ half b '' (Icc 0 1 ×ˢ {0}) := fun b e k =>
    ⟨(if e then 1 else 0, 0), ⟨by cases e <;> simp, rfl⟩, (hpt b e k).symm⟩
  have houter : ∀ e : Fin 4, e ≠ 0 → ∀ x ∈ core, x ∉ strip e '' ForkGraph.rect := by
    rintro e he x hx ⟨q, hq, rfl⟩
    rw [strip_eq he] at hx
    have h0 := (hcore true _).1 hx
    rcases (param_mem he hq).2 with ⟨-, h, -⟩ | ⟨b, -, h, -⟩ <;> linarith [hq.1.1]
  obtain ⟨D, hD⟩ : ∃ D, graph.IsTangleState (Pi.single ((![0] : Fin 1 → Fin 4) i) 1) D core := by
    rw [hsingle]
    refine ⟨fun _ => TemperleyLiebB.Diagram.id _, fun x hx => hring ?_, fun e b => ?_,
      fun e x hx => ?_, fun v hv x hx => ?_⟩
    · rw [GraphPoints.pointSurface_eq_support (fun v => by
        rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring]; omega),
        StripGraphExamples.support_ring]
      show ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)
      rw [show ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 2 from hx]
      norm_num
    · rcases eq_or_ne e 0 with rfl | he
      · ext x
        constructor
        · rintro ⟨hx, u, -, rfl⟩
          refine ⟨⟨0, by decide⟩, ?_⟩
          rw [hpt false b]
          show _ = half false _
          rw [show u = 0 from (hcore false _).1 hx]
        · rintro ⟨k, rfl⟩
          rw [hpt false b k]
          exact ⟨(hcore false _).2 rfl, 0, by norm_num, rfl⟩
      · have : IsEmpty (Fin (c e)) := by
          fin_cases e <;> first | exact absurd rfl he | exact Fin.isEmpty
        rw [range_eq_empty]
        refine eq_empty_of_forall_notMem ?_
        rintro y ⟨hy, u, hu, rfl⟩
        exact houter e he _ hy ⟨_, ⟨by cases b <;> simp, hu⟩, rfl⟩
    · rcases eq_or_ne e 0 with rfl | he
      · change ∃ a, connectedComponentIn (core ∩ half false '' ForkGraph.rect) x ∩ _ = _
        have hx' : x ∈ core ∩ half false '' ForkGraph.rect := hx
        rw [hline] at hx' ⊢
        rw [hcomp false x hx']
        refine ⟨Sum.inl ⟨0, by decide⟩, ?_⟩
        ext y
        constructor
        · rintro ⟨-, (k | k), rfl⟩
          · exact Or.inl ((hpt false false k).trans (hpt false false _).symm)
          · exact Or.inr ((hpt false true k).trans (hpt false true _).symm)
        · rintro (rfl | rfl)
          · exact ⟨hmem false false _, mem_range_self _⟩
          · exact ⟨hmem false true _, mem_range_self _⟩
      · exact absurd hx.2 (houter e he x hx.1)
    · have h0 : v = 0 := by
        rw [ne_eq, card_halfEdges_eq_one_iff] at hv
        obtain ⟨y, hy, rfl⟩ := hx.2
        have hy0 := (hcore true (y 0, y 1)).1 hx.1
        obtain ⟨-, ⟨rfl, -⟩ | ⟨rfl, h, -⟩ | ⟨b, rfl, -⟩⟩ := paramDisc_mem hy
        · rfl
        · exact absurd hy0 (by linarith [h.1] : (y 1 : ℝ) ≠ 0)
        · exact absurd (by cases b <;> simp) hv
      subst h0
      have hh : graph.halfEdges 0 = {(0, false), (0, true), (1, false)} := by
        simp only [StripGraph.halfEdges, graph, ends]; decide
      refine ⟨(0, false), by rw [hh]; simp, (0, true), by rw [hh]; simp, by decide,
        ⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
      change connectedComponentIn (core ∩ disc 0) x ∩ _ = _
      have hx' : x ∈ core ∩ disc 0 := hx
      rw [disc_zero, hline] at hx' ⊢
      rw [hcomp true x hx']
      ext y
      constructor
      · rintro ⟨-, h, hm, k, rfl⟩
        rw [hh] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inl ((hpt true false k).trans (hpt true false _).symm)
        · exact Or.inr ((hpt true true k).trans (hpt true true _).symm)
        · exact k.elim0
      · rintro (rfl | rfl)
        · exact ⟨hmem true false _, (0, false), by rw [hh]; simp, _, rfl⟩
        · exact ⟨hmem true true _, (0, true), by rw [hh]; simp, _, rfl⟩
  have hr := isRelLinkParam_ringBand
  have hp : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (graph.pointSurface ×ˢ Icc (-1 : ℝ) 1)
      (Fin.elim0 : Fin 0 → ℝ → region × ℝ) ringBand (Fin.elim0 : Fin 0 → ℝ × ℝ → region × ℝ) :=
    ⟨hr.1, fun j s t ht => interior_mono (prod_mono hring subset_rfl) (hr.2.1 j s t ht),
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  refine exists_isLoopAction o A (fun j t ht => ?_) hD
    (Z := bandSet ringBand) (fun x ⟨_, _, _, _, he⟩ => he ▸ ⟨mem_univ _, rfl⟩) ?_
  · obtain ⟨-, -, -, -, -, -, hN, hend, -⟩ := isRelLinkParam_band
    obtain ⟨i₀, i₁, he⟩ := hend 0
    have hneg : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨rfl, ?_⟩
    have h := band_mem (q := ((if j = 0 then 0 else 1 : ℝ), if j = 0 then -t else t))
      ⟨by fin_cases j <;> simp, by
        fin_cases j
        · simpa using hneg
        · simpa using ht⟩
    have hj : points j t = band ((if j = 0 then 0 else 1 : ℝ), if j = 0 then -t else t) := by
      fin_cases j
      · simpa using (band_ends (-t)).1.symm
      · simpa using (band_ends t).2.symm
    rw [hj]
    exact ⟨h.1, h.2.2 (by fin_cases j <;> simp)⟩
  have harc : bandSet ringBand =
      bandSet ringBand ∪ arcSet (Fin.elim0 : Fin 0 → ℝ × ℝ → region × ℝ) :=
    (union_arcSet_eq hp).symm
  refine ⟨⟨_, _, _, _, isRelBandSystem_fin_zero_iff.2 hp, harc⟩, _, _, _, _, hp, harc, ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨s, rfl⟩ := range_core.symm.subset hx
    exact Or.inl ⟨0, s, Prod.ext (by simp [ringBand]) hy.symm⟩
  · rintro (⟨_, s, he⟩ | ⟨j, -⟩)
    · cases he
      exact ⟨range_core.subset ⟨s, by simp⟩, rfl⟩
    · exact j.elim0

/-- **The graph-like elements of the fork with two points of colour one exist**, for every colour
`a` of the loop; the one of the loop coloured zero is the band through the fork. -/
theorem exists_isRelGraphLikeElement (hlol : IsLollipopTree graph (![0] : Fin 1 → Fin 4))
    (o : Manifold.Orientation (𝓡 2) region) (A : ℂˣ) (a : ℕ) :
    ∃ x, IsRelGraphLikeElement graph (![0] : Fin 1 → Fin 4) o A ![a, 0, 1, 1] points x ∧
      (a = 0 → x = RelSkeinModule.mk (thickenedOrientation o)
        (graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) points ℂ A (band '' ForkGraph.rect)) := by
  have hh : graph.halfEdges 0 = {(0, false), (0, true), (1, false)} := by
    simp only [StripGraph.halfEdges, graph, ends]; decide
  have hstick : ∀ i, stickColour graph (![0] : Fin 1 → Fin 4) ![a, 0, 1, 1] i = 0 := fun i => by
    refine Finset.sum_eq_zero fun h hm => ?_
    obtain ⟨hm, hne⟩ := Finset.mem_filter.1 hm
    rw [Subsingleton.elim i 0] at hm hne
    change h ∈ graph.halfEdges 0 at hm
    rw [hh] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp at hne ⊢
  have hhalf : halfStickColouring graph (![0] : Fin 1 → Fin 4) ![a, 0, 1, 1] = prongColour := by
    funext e
    unfold halfStickColouring
    split_ifs with h
    · rw [hstick]
      obtain ⟨i, hi⟩ := h
      rw [← hi, Subsingleton.elim i 0]
      rfl
    · fin_cases e
      · exact absurd ⟨0, rfl⟩ h
      all_goals rfl
  choose T hT using exists_isLoopAction_fork o A
  refine ⟨_, ⟨hlol, T, _, hT, hhalf ▸ band_isColouredRelSkein o A, rfl⟩, fun ha => ?_⟩
  subst ha
  simp [relLollipopFactor, loopExponent, hstick]

end FurtherTheory.ForkBand

end
