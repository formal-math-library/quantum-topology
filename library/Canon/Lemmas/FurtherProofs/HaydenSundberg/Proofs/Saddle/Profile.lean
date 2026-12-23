/-
The profile of a saddle gives a curve with an opening gap.
-/
import Canon.Bridge.Proofs.Knot.Movie.SaddleZeros
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Strip

/-!
# The profile of a saddle

The curve `p ^ 2 = γ q t` of a saddle runs through its square on one side of the time of the change
and is cut on the other side.  The two ends of the gap and the half width of the curve move
continuously, although `γ` need not be continuous where it is negative.  So the curve is one with an
opening gap, if the time runs in the right direction.

## Main definitions

* `OpensAt τ γ`: the profiles for which the curve is cut after the time `τ`.
* `orient σ`: the time, reversed for `σ = -1`.

## Main results

* `OpensAt.exists_opening`: the curve with an opening gap.
* `opensAt_of_isSaddleShape`: the profile of a saddle.
-/

noncomputable section

open Set Filter Topology Canon Canon.LinkCobordism

namespace FurtherProofs.HaydenSundberg

/-- The curves `p ^ 2 = γ q t` run through the square until the time `τ`, and then they are cut. -/
structure OpensAt (τ : ℝ) (γ : ℝ → ℝ → ℝ) : Prop where
  time_mem : τ ∈ Ioo (0 : ℝ) 1
  isClosed : IsClosed (profileDomain γ)
  continuousOn : ContinuousOn (fun x : ℝ × ℝ => γ x.1 x.2) (profileDomain γ)
  lt_one : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1, γ q t < 1
  through : ∀ t ∈ Icc (0 : ℝ) 1, t < τ → ∀ q ∈ Icc (-1 : ℝ) 1, 0 < γ q t
  gap : ∀ t ∈ Icc τ 1, ∃ a b, -1 < a ∧ a ≤ b ∧ b < 1 ∧ (τ < t → a < b) ∧
    ∀ q ∈ Icc (-1 : ℝ) 1, (γ q t < 0 ↔ τ < t ∧ a < q ∧ q < b) ∧ (γ q t ≤ 0 ↔ a ≤ q ∧ q ≤ b)
  early : ∃ ε > 0, ∀ t ∈ Ioo τ (τ + ε), ∃ z ∈ Icc (-1 : ℝ) 1, ∃ z' ∈ Icc (-1 : ℝ) 1,
    γ z t ≤ 0 ∧ γ z' t ≤ 0 ∧ ∀ q ∈ Icc (-1 : ℝ) 1, γ q τ ≤ 0 → z ≤ q ∧ q ≤ z'
  edge : ∀ t ∈ Icc (0 : ℝ) 1, γ 1 t = γ 1 0 ∧ γ (-1) t = γ (-1) 0

/-- The lower end of the gap at the time `t`. -/
def lowEnd (γ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := sInf {q ∈ Icc (-1 : ℝ) 1 | γ q t ≤ 0}

/-- The upper end of the gap at the time `t`. -/
def highEnd (γ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := sSup {q ∈ Icc (-1 : ℝ) 1 | γ q t ≤ 0}

namespace OpensAt

variable {τ : ℝ} {γ : ℝ → ℝ → ℝ} (h : OpensAt τ γ)

include h

/-- The gap lies between its two ends. -/
theorem gap_eq {t : ℝ} (ht : t ∈ Icc τ 1) : -1 < lowEnd γ t ∧ lowEnd γ t ≤ highEnd γ t ∧
    highEnd γ t < 1 ∧ (τ < t → lowEnd γ t < highEnd γ t) ∧
    ∀ q ∈ Icc (-1 : ℝ) 1, (γ q t < 0 ↔ τ < t ∧ lowEnd γ t < q ∧ q < highEnd γ t) ∧
      (γ q t ≤ 0 ↔ lowEnd γ t ≤ q ∧ q ≤ highEnd γ t) := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.gap t ht
  have h6 : {q ∈ Icc (-1 : ℝ) 1 | γ q t ≤ 0} = Icc a b := by
    ext q
    exact ⟨fun hq => (h5 q hq.1).2.1 hq.2, fun hq => ⟨⟨h1.le.trans hq.1, hq.2.trans h3.le⟩,
      (h5 q ⟨h1.le.trans hq.1, hq.2.trans h3.le⟩).2.2 hq⟩⟩
  rw [lowEnd, highEnd, h6, csInf_Icc h2, csSup_Icc h2]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The curves with the second coordinate reversed. -/
theorem reverse : OpensAt τ fun q t => γ (-q) t := by
  have hI : ∀ {q : ℝ}, q ∈ Icc (-1 : ℝ) 1 → -q ∈ Icc (-1 : ℝ) 1 := fun hq =>
    ⟨neg_le_neg hq.2, neg_le.1 hq.1⟩
  have hI' : ∀ {q : ℝ}, -q ∈ Icc (-1 : ℝ) 1 ↔ q ∈ Icc (-1 : ℝ) 1 := fun {q} =>
    ⟨fun hq => by simpa using hI hq, hI⟩
  have hD : profileDomain (fun q t => γ (-q) t) =
      (fun x : ℝ × ℝ => (-x.1, x.2)) ⁻¹' profileDomain γ := by
    ext x
    exact and_congr hI'.symm Iff.rfl
  have hc : Continuous fun x : ℝ × ℝ => (-x.1, x.2) := by fun_prop
  refine ⟨h.time_mem, hD ▸ h.isClosed.preimage hc, hD ▸ h.continuousOn.comp hc.continuousOn
    fun x hx => hx, fun t ht q hq => h.lt_one t ht _ (hI hq),
    fun t ht h' q hq => h.through t ht h' _ (hI hq), fun t ht => ?_, ?_,
    fun t ht => ⟨(h.edge t ht).2, by simpa using (h.edge t ht).1⟩⟩
  · obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.gap t ht
    refine ⟨-b, -a, by linarith, by linarith, by linarith, fun h' => neg_lt_neg (h4 h'),
      fun q hq => ?_⟩
    obtain ⟨h6, h7⟩ := h5 (-q) (hI hq)
    rw [h6, h7]
    exact ⟨⟨fun h' => ⟨h'.1, by linarith [h'.2.2], by linarith [h'.2.1]⟩,
      fun h' => ⟨h'.1, by linarith [h'.2.2], by linarith [h'.2.1]⟩⟩,
      fun h' => ⟨by linarith [h'.2], by linarith [h'.1]⟩,
      fun h' => ⟨by linarith [h'.2], by linarith [h'.1]⟩⟩
  · obtain ⟨ε, hε, hev⟩ := h.early
    refine ⟨ε, hε, fun t ht => ?_⟩
    obtain ⟨z, hz, z', hz', h1, h2, h3⟩ := hev t ht
    refine ⟨-z', hI hz', -z, hI hz, by simpa, by simpa, fun q hq h4 => ?_⟩
    have := h3 (-q) (hI hq) h4
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

omit h in
theorem highEnd_eq (γ : ℝ → ℝ → ℝ) (t : ℝ) : highEnd γ t = -lowEnd (fun q t => γ (-q) t) t := by
  rw [lowEnd, Real.sInf_def, neg_neg, highEnd]
  congr 1
  ext q
  simp only [mem_ofPred_eq, Set.mem_neg, neg_neg, mem_Icc]
  exact and_congr_left fun _ => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The lower end of the gap moves continuously. -/
theorem continuousOn_lowEnd : ContinuousOn (lowEnd γ) (Icc τ 1) := by
  have hτ := h.time_mem
  have h01 : ∀ {t}, t ∈ Icc τ 1 → t ∈ Icc (0 : ℝ) 1 := fun ht => ⟨hτ.1.le.trans ht.1, ht.2⟩
  intro t₀ ht₀
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.gap_eq ht₀
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · -- the zeros on the left stay away
    set K := profileDomain γ ∩ (fun x : ℝ × ℝ => γ x.1 x.2) ⁻¹' {0} ∩ {x | x.1 ≤ l} with hK
    have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((h.continuousOn.preimage_isClosed_of_isClosed h.isClosed isClosed_singleton).inter
        (isClosed_le continuous_fst continuous_const)) fun x hx => ⟨hx.1.1.1, hx.1.1.2.1⟩
    have hKt : t₀ ∉ Prod.snd '' K := by
      rintro ⟨⟨q, t⟩, ⟨⟨h6, h7⟩, h8⟩, rfl⟩
      exact (((h5 q h6.1).2.1 (le_of_eq h7)).1.trans h8).not_gt hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hKc.image continuous_snd).isClosed.isOpen_compl.mem_nhds hKt)] with t ht hn
    obtain ⟨h1', h2', h3', h4', h5'⟩ := h.gap_eq ht
    by_contra! hle
    have h6 : lowEnd γ t ∈ Icc (-1 : ℝ) 1 := ⟨h1'.le, h2'.trans h3'.le⟩
    have h7 : γ (lowEnd γ t) t = 0 := ((h5' _ h6).2.2 ⟨le_rfl, h2'⟩).antisymm (not_lt.1 fun h8 =>
      ((h5' _ h6).1.1 h8).2.1.false)
    exact hn ⟨(lowEnd γ t, t), ⟨⟨⟨h6, h01 ht, h7.ge⟩, h7⟩, hle⟩, rfl⟩
  · rcases ht₀.1.eq_or_lt with rfl | ht
    · obtain ⟨ε, hε, hev⟩ := h.early
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show τ < τ + ε by linarith))] with t ht htε
      rcases ht.1.eq_or_lt with rfl | ht'
      · exact hu
      obtain ⟨z, hz, z', -, h6, -, h7⟩ := hev t ⟨ht', htε⟩
      have h8 := (h.gap_eq ht).2.2.2.2 z hz
      have h9 : lowEnd γ τ ∈ Icc (-1 : ℝ) 1 := ⟨h1.le, h2.trans h3.le⟩
      exact ((h8.2.1 h6).1.trans (h7 _ h9 ((h5 _ h9).2.2 ⟨le_rfl, h2⟩)).1).trans_lt hu
    · obtain ⟨q, hq, hq'⟩ := exists_between (lt_min hu (h4 ht))
      have hqI : q ∈ Icc (-1 : ℝ) 1 :=
        ⟨(h1.trans hq).le, ((hq'.trans_le (min_le_right _ _)).trans h3).le⟩
      have h6 : (q, t₀) ∉ profileDomain γ := fun h6 => h6.2.2.not_gt
        ((h5 q hqI).1.2 ⟨ht, hq, hq'.trans_le (min_le_right _ _)⟩)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((Continuous.prodMk_right q).continuousAt.preimage_mem_nhds
          (h.isClosed.isOpen_compl.mem_nhds h6))] with t ht hn
      have h7 : γ q t ≤ 0 := le_of_not_ge fun h7 => hn ⟨hqI, h01 ht, h7⟩
      exact (((h.gap_eq ht).2.2.2.2 q hqI).2.1 h7).1.trans_lt (hq'.trans_le (min_le_left _ _))

theorem continuousOn_highEnd : ContinuousOn (highEnd γ) (Icc τ 1) := by
  rw [funext (highEnd_eq γ)]
  exact h.reverse.continuousOn_lowEnd.neg

/-- The square root of the profile, nought in the gap, is continuous. -/
theorem continuousOn_max : ContinuousOn (fun x : ℝ × ℝ => max (γ x.1 x.2) 0)
    (Icc (-1) 1 ×ˢ Icc 0 1) := by
  have hτ := h.time_mem
  set E : Set (ℝ × ℝ) := {x | x.1 ∈ Icc (-1 : ℝ) 1 ∧ x.2 ∈ Icc τ 1 ∧
    lowEnd γ x.2 ≤ x.1 ∧ x.1 ≤ highEnd γ x.2} with hE
  have hEc : IsClosed E := by
    have h1 : IsClosed (Icc (-1 : ℝ) 1 ×ˢ Icc τ 1) := isClosed_Icc.prod isClosed_Icc
    have h2 : ContinuousOn (fun x : ℝ × ℝ => x.1 - lowEnd γ x.2) (Icc (-1 : ℝ) 1 ×ˢ Icc τ 1) :=
      continuousOn_fst.sub (h.continuousOn_lowEnd.comp continuousOn_snd fun x hx => hx.2)
    have h3 : ContinuousOn (fun x : ℝ × ℝ => highEnd γ x.2 - x.1) (Icc (-1 : ℝ) 1 ×ˢ Icc τ 1) :=
      (h.continuousOn_highEnd.comp continuousOn_snd fun x hx => hx.2).sub continuousOn_fst
    have h4 := (h2.preimage_isClosed_of_isClosed h1 isClosed_Ici (t := Ici 0)).inter
      (h3.preimage_isClosed_of_isClosed h1 isClosed_Ici (t := Ici 0))
    convert h4 using 1
    ext x
    constructor
    · rintro ⟨a, b, c, d⟩
      exact ⟨⟨⟨a, b⟩, sub_nonneg.2 c⟩, ⟨a, b⟩, sub_nonneg.2 d⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, -, d⟩
      exact ⟨a, b, sub_nonneg.1 c, sub_nonneg.1 d⟩
  have h1 : ContinuousOn (fun x : ℝ × ℝ => max (γ x.1 x.2) 0) (profileDomain γ) :=
    h.continuousOn.congr fun x hx => max_eq_left hx.2.2
  have h2 : ContinuousOn (fun x : ℝ × ℝ => max (γ x.1 x.2) 0) E :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx => max_eq_right
      (((h.gap_eq hx.2.1).2.2.2.2 x.1 hx.1).2.2 hx.2.2)
  refine (h1.union_of_isClosed h2 h.isClosed hEc).mono fun x hx => ?_
  rcases le_or_gt 0 (γ x.1 x.2) with h3 | h3
  · exact .inl ⟨hx.1, hx.2, h3⟩
  · have h4 : x.2 ∈ Icc τ 1 :=
      ⟨le_of_not_gt fun h4 => h3.not_gt (h.through _ hx.2 h4 _ hx.1), hx.2.2⟩
    exact .inr ⟨hx.1, h4, ((h.gap_eq h4).2.2.2.2 x.1 hx.1).2.1 h3.le⟩

/-- Profiles that open at a time give curves with an opening gap. -/
theorem exists_opening {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo τ 1) : ∃ O : Opening, O.τ = τ ∧ O.t₁ = t₁ ∧
    ∀ q ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, O.α q t = Real.sqrt (max (γ q t) 0) ∧
      ((τ < t ∧ O.q₁ t < q ∧ q < O.q₂ t) ↔ γ q t < 0) := by
  have hτ := h.time_mem
  have hc := h.continuousOn_max
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_isMaxOn ⟨(0, 0), by norm_num⟩ hc
  have hq : ∀ q : ℝ, max (-1) (min 1 q) ∈ Icc (-1 : ℝ) 1 := fun q =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have ht : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hs : ∀ t : ℝ, max τ (min 1 t) ∈ Icc τ 1 := fun t =>
    ⟨le_max_left _ _, max_le hτ.2.le (min_le_left _ _)⟩
  have hq' : ∀ q ∈ Icc (-1 : ℝ) 1, max (-1) (min 1 q) = q := fun q hq => by
    rw [min_eq_right hq.2, max_eq_right hq.1]
  have ht' : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hs' : ∀ t ∈ Icc τ 1, max τ (min 1 t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hlow : Continuous fun t => lowEnd γ (max τ (min 1 t)) :=
    h.continuousOn_lowEnd.comp_continuous (by fun_prop) hs
  have hhigh : Continuous fun t => highEnd γ (max τ (min 1 t)) :=
    h.continuousOn_highEnd.comp_continuous (by fun_prop) hs
  refine ⟨⟨τ, t₁, Real.sqrt (max (γ x₀.1 x₀.2) 0),
    fun q t => Real.sqrt (max (γ (max (-1) (min 1 q)) (max 0 (min 1 t))) 0),
    fun t => lowEnd γ (max τ (min 1 t)), fun t => highEnd γ (max τ (min 1 t)), hτ.1, ht₁.1, ht₁.2,
    ?_, ?_, hlow, hhigh, fun q t => Real.sqrt_nonneg _, fun q t => ?_, fun q t h1 => ?_,
    fun q h1 t h2 => ?_, fun t => (h.gap_eq (hs t)).1, fun t => (h.gap_eq (hs t)).2.1,
    fun t => (h.gap_eq (hs t)).2.2.1, fun t h1 => (h.gap_eq (hs t)).2.2.2.1 ?_, fun t h1 => ?_⟩,
    rfl, rfl, fun q h1 t h2 => ⟨?_, ?_⟩⟩
  · exact (Real.sqrt_lt' one_pos).2 (by simpa using h.lt_one _ hx₀.2 _ hx₀.1)
  · exact Real.continuous_sqrt.comp (hc.comp_continuous (f := fun x : ℝ × ℝ =>
      (max (-1) (min 1 x.1), max 0 (min 1 x.2))) (by fun_prop) fun x => ⟨hq _, ht _⟩)
  · exact Real.sqrt_le_sqrt (isMaxOn_iff.1 hmax (_, _) ⟨hq q, ht t⟩)
  · rw [Real.sqrt_eq_zero', max_le_iff, and_iff_left le_rfl, ht' t ⟨h1.1, h1.2.trans ht₁.2.le⟩]
    rcases lt_or_ge t τ with h2 | h2
    · exact iff_of_false (h.through t ⟨h1.1, h1.2.trans ht₁.2.le⟩ h2 _ (hq q)).not_ge
        fun h3 => h3.1.not_gt h2
    · have h3 : t ∈ Icc τ 1 := ⟨h2, h1.2.trans ht₁.2.le⟩
      obtain ⟨h4, h5, h6, -, h7⟩ := h.gap_eq h3
      rw [(h7 _ (hq q)).2, and_iff_right h2, hs' t h3]
      grind
  · have h3 : max (-1) (min 1 q) = 1 ∨ max (-1) (min 1 q) = -1 := by
      rcases le_abs'.1 h1 with h3 | h3
      · exact .inr (max_eq_left ((min_le_right _ _).trans h3))
      · exact .inl (by rw [min_eq_left h3, max_eq_right (by norm_num)])
    have h4 : t ∈ Icc (0 : ℝ) 1 := ⟨h2.1, h2.2.trans ht₁.2.le⟩
    have h5 := h.edge t h4
    simp only [ht' t h4, ht' 0 ⟨le_rfl, zero_le_one⟩]
    rcases h3 with h3 | h3 <;> rw [h3]
    exacts [by rw [h5.1], by rw [h5.2]]
  · exact lt_max_of_lt_right (lt_min hτ.2 h1)
  · have h2 : max τ (min 1 t) = max τ (min 1 τ) := by
      rw [min_eq_right hτ.2.le, max_self, max_eq_left ((min_le_right _ _).trans h1)]
    simp only [h2, and_self]
  · simp only [hq' q h1, ht' t h2]
  · simp only
    rcases le_or_gt t τ with h3 | h3
    · refine iff_of_false (fun h4 => h4.1.not_ge h3) fun h4 => ?_
      rcases h3.eq_or_lt with rfl | h3
      · exact (((h.gap_eq ⟨le_rfl, h2.2⟩).2.2.2.2 q h1).1.1 h4).1.false
      · exact h4.not_gt (h.through t h2 h3 q h1)
    · have h4 : t ∈ Icc τ 1 := ⟨h3.le, h2.2⟩
      rw [hs' t h4, ((h.gap_eq h4).2.2.2.2 q h1).1]

end OpensAt

variable {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ} {h₀ τ σ : ℝ} {L₀ L₁ : Canon.Link} {S : Canon.LinkCobordism L₀ L₁}
  {γ : ℝ → ℝ → ℝ}

/-- The time, reversed for `σ = -1`. -/
def orient (σ t : ℝ) : ℝ := (1 - σ) / 2 + σ * t

theorem orient_mem_iff {σ : ℝ} (h : σ = 1 ∨ σ = -1) (t : ℝ) :
    orient σ t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  unfold orient
  rcases h with rfl | rfl <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem orient_orient {σ : ℝ} (h : σ = 1 ∨ σ = -1) (t : ℝ) : orient σ (orient σ t) = t := by
  unfold orient
  rcases h with rfl | rfl <;> ring

/-- The profile of a saddle opens, if the time runs in the right direction. -/
theorem opensAt_of_isSaddleShape (hS : S.IsSaddleShape e h₀ τ σ γ) :
    OpensAt (orient σ τ) fun q t => γ q (orient σ t) := by
  obtain ⟨a, b, hab, ha, hb, hz⟩ := hS.exists_zero_interval
  have hI := orient_mem_iff hS.sign
  have hτ := hS.time_mem
  have hside : ∀ t, σ * (orient σ t - τ) = t - orient σ τ := fun t => by
    unfold orient
    rcases hS.sign with rfl | rfl <;> ring
  have hc : Continuous fun x : ℝ × ℝ => (x.1, orient σ x.2) := by
    unfold orient
    fun_prop
  obtain ⟨hD, hγ⟩ := hS.continuousOn_profile
  have hD' : profileDomain (fun q t => γ q (orient σ t)) =
      (fun x : ℝ × ℝ => (x.1, orient σ x.2)) ⁻¹' profileDomain γ := by
    ext x
    exact and_congr_right fun _ => and_congr_left fun _ => (hI _).symm
  have h0 : ∀ q ∈ Icc (-1 : ℝ) 1, γ q τ ≤ 0 ↔ a ≤ q ∧ q ≤ b := fun q hq =>
    ((hS.mem_profileDomain_time hq).2.2.ge_iff_eq').trans (hz q hq)
  refine ⟨?_, hD' ▸ hD.preimage hc, hD' ▸ hγ.comp hc.continuousOn fun x hx => hx,
    fun t ht q hq => hS.lt_one _ ((hI t).2 ht) q hq,
    fun t ht h q hq => hS.through _ ((hI t).2 ht) (by rw [hside]; linarith) q hq,
    fun t ht => ?_, ?_, fun t ht => ?_⟩
  · unfold orient
    rcases hS.sign with rfl | rfl <;> constructor <;> linarith [hτ.1, hτ.2]
  · have ht0 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨((hI τ).2 (Ioo_subset_Icc_self hτ)).1.trans ht.1, ht.2⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · refine ⟨a, b, ha, hab, hb, fun h => absurd h (lt_irrefl _), fun q hq => ?_⟩
      rw [orient_orient hS.sign]
      exact ⟨iff_of_false (hS.mem_profileDomain_time hq).2.2.not_gt fun h => h.1.false, h0 q hq⟩
    · obtain ⟨q₁, q₂, h2, h3, h4, h5⟩ := hS.cut (orient σ t) ((hI t).2 ht0)
        (by rw [hside]; linarith)
      refine ⟨q₁, q₂, h2, h3.le, h4, fun _ => h3, fun q hq => ?_⟩
      obtain ⟨h6, h7⟩ := h5 q hq
      rw [le_iff_lt_or_eq, h6, h7, and_iff_right h1]
      grind
  · have haI : a ∈ Icc (-1 : ℝ) 1 := ⟨ha.le, hab.trans hb.le⟩
    have hbI : b ∈ Icc (-1 : ℝ) 1 := ⟨ha.le.trans hab, hb.le⟩
    obtain ⟨ε₁, hε₁, hev₁⟩ := hS.exists_zero_left haI ((hz a haI).2 ⟨le_rfl, hab⟩) (fun ζ hζ => by
      refine ⟨max (a - ζ / 2) ((a - 1) / 2), ⟨?_, ?_⟩, fun h => ?_⟩
      · exact lt_max_of_lt_left (by linarith)
      · exact max_lt (by linarith) (by linarith)
      · have h1 := ((hz _ ⟨?_, ?_⟩).1 h).1
        · linarith [max_lt (show a - ζ / 2 < a by linarith) (show (a - 1) / 2 < a by linarith)]
        · exact le_max_of_le_right (by linarith)
        · exact max_le (by linarith) (by linarith)) one_pos
    obtain ⟨ε₂, hε₂, hev₂⟩ := hS.exists_zero_right hbI ((hz b hbI).2 ⟨hab, le_rfl⟩) (fun ζ hζ => by
      refine ⟨min (b + ζ / 2) ((b + 1) / 2), ⟨?_, ?_⟩, fun h => ?_⟩
      · exact lt_min (by linarith) (by linarith)
      · exact min_lt_of_left_lt (by linarith)
      · have h1 := ((hz _ ⟨?_, ?_⟩).1 h).2
        · linarith [lt_min (show b < b + ζ / 2 by linarith) (show b < (b + 1) / 2 by linarith)]
        · exact le_min (by linarith) (by linarith)
        · exact min_le_of_right_le (by linarith)) one_pos
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ?_⟩
    have h1 : 0 < σ * (orient σ t - τ) := by rw [hside]; linarith [ht.1]
    have h2 : σ * (orient σ t - τ) < min ε₁ ε₂ := by rw [hside]; linarith [ht.2]
    obtain ⟨z, hz1, hz2, hz3⟩ := hev₁ _ h1 (h2.trans_le (min_le_left _ _))
    obtain ⟨z', hz1', hz2', hz3'⟩ := hev₂ _ h1 (h2.trans_le (min_le_right _ _))
    refine ⟨z, hz2, z', hz2', hz3.le, hz3'.le, fun q hq h3 => ?_⟩
    rw [orient_orient hS.sign, h0 q hq] at h3
    exact ⟨hz1.2.le.trans h3.1, h3.2.trans hz1'.1.le⟩
  · have h1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact ⟨(hS.profile_edge (.inl rfl) ((hI t).2 ht)).trans
      (hS.profile_edge (.inl rfl) ((hI 0).2 h1)).symm,
      (hS.profile_edge (.inr rfl) ((hI t).2 ht)).trans
      (hS.profile_edge (.inr rfl) ((hI 0).2 h1)).symm⟩

end FurtherProofs.HaydenSundberg

end
