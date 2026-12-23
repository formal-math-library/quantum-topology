/-
Charts of the edges of a string picture on one side of a level, and their limit positions.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZ

/-!
# Side charts of the edges of a string picture

Let `E` be a height in the closed interval of heights of an edge `e` of the picture of a Morse
string link.  On each side of `E` on which the edge lives, its position is a smooth function of
the square root `v` of the distance to `E`: the position at the height `E + v ^ 2`, respectively
`E - v ^ 2`, is `ψ v` for a function `ψ` that is smooth near `0`.  Inside the interval this is a
composition; at an end of the interval `ψ` is the chart of the critical point, or the chart of
the end of the string at a face of the box.  The value `ψ 0` is the limit of the position of the
edge at the height `E`, `StringPicture.endPos`: the position itself inside the interval, the
critical point at a critical level, and the end point of the string at a face.

For a solution of the Wirtinger–KZ system the two edges at a critical point carry the same
series, with opposite signs, and have the same limit position.  So the terms of the edges that
begin at a level, and the terms of the edges that end at a level, cancel in the sums over the
edges that define the connection form on a slice.

## Main definitions and results

* `StringPicture.endPos`: the limit position of an edge at a height.
* `StringPicture.IsMorseLike.exists_side_chart`: the chart of an edge on one side of a level.
* `StringPicture.IsMorseLike.endPos_of_alive`, `StringPicture.IsMorseLike.endPos_next`,
  `StringPicture.IsMorseLike.endPos_of_isFirst`, `StringPicture.IsMorseLike.endPos_of_not_isTip`:
  the values of the limit position.
* `StringPicture.IsMorseLike.endPos_mem_closure`: the limit point lies in the closure of the
  edges.
* `StringPicture.IsWirtingerKZ.sum_lo_eq_zero`, `StringPicture.IsWirtingerKZ.sum_hi_eq_zero`:
  the cancellation at a level.
* `StringPicture.exists_side_alive`: the edges that live just above and just below a level.
-/

open scoped ContDiff Topology

open Set Filter

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

namespace StringPicture

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

/-- The limit position of the edge `e` at the height `E`: the limit of the positions of the edge
at its heights that tend to `E`.  It is meant for the heights `E` of the closed interval of
heights of the edge; elsewhere, or if there is no limit, it is an arbitrary point. -/
def endPos (M : StringPicture m) (e : Fin M.c) (E : ℝ) : ℂ :=
  limUnder (𝓝[{t | M.Alive e t}] E) (M.pos e)

namespace IsMorseLike

/-- A height of the closed interval of heights of an edge is a limit of heights of the edge. -/
theorem nhdsWithin_alive_neBot (hM : M.IsMorseLike h p) {e : Fin M.c} {E : ℝ}
    (hE : M.lo e ≤ E ∧ E ≤ M.hi e) : NeBot (𝓝[{t | M.Alive e t}] E) := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : {t | M.Alive e t} = Ioo (M.lo e) (M.hi e) := rfl
  rw [h1, closure_Ioo (hM.lo_lt_hi e).ne]
  exact hE

/-- At a height of an edge the limit position is the position. -/
theorem endPos_of_alive (hM : M.IsMorseLike h p) {e : Fin M.c} {E : ℝ} (ha : M.Alive e E) :
    M.endPos e E = M.pos e E := by
  have hmem : {t | M.Alive e t} ∈ 𝓝 E := isOpen_Ioo.mem_nhds ha
  have hc : ContinuousAt (M.pos e) E := (hM.smooth e).continuousOn.continuousAt hmem
  rw [endPos, nhdsWithin_eq_nhds.2 hmem]
  exact hc.tendsto.limUnder_eq

/-- At an end of its interval of heights at which a smooth chart presents the position of an
edge in the square root of the distance to the end, the edge lives at the heights of the chart,
and its limit position is the value of the chart at zero. -/
theorem alive_and_eq_endPos_of_chart (hM : M.IsMorseLike h p) (e : Fin M.c) {ψ : ℝ → ℂ}
    {E s δ : ℝ} (hE : (s = 1 ∧ E = M.lo e) ∨ (s = -1 ∧ E = M.hi e)) (hψ : ContDiff ℝ ∞ ψ)
    (hδ : 0 < δ) (hδ2 : δ ^ 2 < M.hi e - M.lo e)
    (hch : ∀ v ∈ Ioo (0 : ℝ) δ, M.pos e (E + s * v ^ 2) = ψ v) :
    (∀ v ∈ Ioo (0 : ℝ) δ, M.Alive e (E + s * v ^ 2)) ∧ ψ 0 = M.endPos e E := by
  have hlt := hM.lo_lt_hi e
  constructor
  · intro v hv
    have h1 : v ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hv.2 hv.1.le two_ne_zero
    have h2 : 0 < v ^ 2 := pow_pos hv.1 2
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · have hlim := (M.exists_end_data e hE hψ hδ hch).1
    have : NeBot (𝓝[{t | M.Alive e t}] E) := hM.nhdsWithin_alive_neBot (by
      rcases hE with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨le_rfl, hlt.le⟩
      · exact ⟨hlt.le, le_rfl⟩)
    exact hlim.limUnder_eq.symm

/-- **The side chart of an edge.**  Let `E` be a height of the closed interval of heights of an
edge `e` of the picture of a Morse string link, and let `s = 1` if the edge has heights above
`E`, or `s = -1` if it has heights below `E`.  Then the position of the edge at the height
`E + s * v ^ 2` is `ψ v`, for small positive `v`, for a function `ψ` that is smooth near `0`, and
`ψ 0` is the limit position of the edge at `E`. -/
theorem exists_side_chart (hM : M.IsMorseLike h p) (e : Fin M.c) {E s : ℝ}
    (hs : (s = 1 ∧ M.lo e ≤ E ∧ E < M.hi e) ∨ (s = -1 ∧ M.lo e < E ∧ E ≤ M.hi e)) :
    ∃ (ψ : ℝ → ℂ) (δ : ℝ), 0 < δ ∧ ContDiffOn ℝ ∞ ψ (Ioo (-δ) δ) ∧
      (∀ v ∈ Ioo (0 : ℝ) δ, M.Alive e (E + s * v ^ 2) ∧ M.pos e (E + s * v ^ 2) = ψ v) ∧
      ψ 0 = M.endPos e E := by
  obtain ⟨f, δt, hδt, hf, -, -⟩ := hM.tips
  obtain ⟨g₀, g₁, δe, hδe, hg₀, hg₁⟩ := hM.ends
  -- a chart at an end of the interval of heights
  have hend : ∀ (ψ : ℝ → ℂ) (δ : ℝ), ContDiff ℝ ∞ ψ → 0 < δ → δ ^ 2 < M.hi e - M.lo e →
      ((s = 1 ∧ E = M.lo e) ∨ (s = -1 ∧ E = M.hi e)) →
      (∀ v ∈ Ioo (0 : ℝ) δ, M.pos e (E + s * v ^ 2) = ψ v) →
      ∃ (ψ : ℝ → ℂ) (δ : ℝ), 0 < δ ∧ ContDiffOn ℝ ∞ ψ (Ioo (-δ) δ) ∧
        (∀ v ∈ Ioo (0 : ℝ) δ, M.Alive e (E + s * v ^ 2) ∧ M.pos e (E + s * v ^ 2) = ψ v) ∧
        ψ 0 = M.endPos e E := by
    intro ψ δ hψ hδ hδ2 hE hch
    obtain ⟨h1, h2⟩ := hM.alive_and_eq_endPos_of_chart e hE hψ hδ hδ2 hch
    exact ⟨ψ, δ, hδ, hψ.contDiffOn, fun v hv => ⟨h1 v hv, hch v hv⟩, h2⟩
  -- the chart of a critical point, on each of its two edges
  have htip : ∀ q, M.IsTip q → (e = q ∨ e = M.next q) → M.tipLevel q = E →
      s = (if M.up q then (-1 : ℝ) else 1) →
      ∃ (ψ : ℝ → ℂ) (δ : ℝ), 0 < δ ∧ ContDiffOn ℝ ∞ ψ (Ioo (-δ) δ) ∧
        (∀ v ∈ Ioo (0 : ℝ) δ, M.Alive e (E + s * v ^ 2) ∧ M.pos e (E + s * v ^ 2) = ψ v) ∧
        ψ 0 = M.endPos e E := by
    intro q hq heq hlev hs'
    have hE : (s = 1 ∧ E = M.lo e) ∨ (s = -1 ∧ E = M.hi e) := by
      rw [hs', ← hlev, hM.tipLevel_eq hq heq]
      cases hup : M.up q
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
    rcases heq with rfl | rfl
    · exact hend (fun v => f e (-v)) δt ((hf e hq).1.comp contDiff_neg) hδt (hf e hq).2.2.1 hE
        (fun v hv => by
          rw [hs', ← hlev, ← M.tipHeight_eq]
          exact ((hf e hq).2.2.2.2 v hv).1)
    · exact hend (f q) δt (hf q hq).1 hδt (hf q hq).2.2.2.1 hE
        (fun v hv => by
          rw [hs', ← hlev, ← M.tipHeight_eq]
          exact ((hf q hq).2.2.2.2 v hv).2)
  -- a height inside the interval of heights
  have hint : M.Alive e E → (s = 1 ∨ s = -1) →
      ∃ (ψ : ℝ → ℂ) (δ : ℝ), 0 < δ ∧ ContDiffOn ℝ ∞ ψ (Ioo (-δ) δ) ∧
        (∀ v ∈ Ioo (0 : ℝ) δ, M.Alive e (E + s * v ^ 2) ∧ M.pos e (E + s * v ^ 2) = ψ v) ∧
        ψ 0 = M.endPos e E := by
    intro ha hs'
    have h1 : M.lo e < E := ha.1
    have h2 : E < M.hi e := ha.2
    set r : ℝ := min (E - M.lo e) (M.hi e - E) with hr
    have hrpos : 0 < r := lt_min (by linarith) (by linarith)
    have hmaps : ∀ v ∈ Ioo (-√r) (√r), E + s * v ^ 2 ∈ Ioo (M.lo e) (M.hi e) := by
      intro v hv
      have h3 : v ^ 2 < r := by
        have h4 : |v| < √r := abs_lt.2 hv
        have h5 := pow_lt_pow_left₀ h4 (abs_nonneg v) two_ne_zero
        rwa [sq_abs, Real.sq_sqrt hrpos.le] at h5
      have h4 : 0 ≤ v ^ 2 := sq_nonneg v
      have h5 : r ≤ E - M.lo e := min_le_left _ _
      have h6 : r ≤ M.hi e - E := min_le_right _ _
      rcases hs' with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    refine ⟨fun v => M.pos e (E + s * v ^ 2), √r, Real.sqrt_pos.2 hrpos, ?_, fun v hv => ?_, ?_⟩
    · exact (hM.smooth e).comp (by fun_prop : ContDiff ℝ ∞ fun v : ℝ => E + s * v ^ 2).contDiffOn
        hmaps
    · exact ⟨hmaps v ⟨by linarith [hv.1, Real.sqrt_pos.2 hrpos], hv.2⟩, rfl⟩
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact (hM.endPos_of_alive ha).symm
  rcases hs with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases hlo.eq_or_lt with hlo | hlo
    · -- the lower end
      cases hup : M.up e
      · by_cases hq : M.IsTip e
        · refine htip e hq (Or.inl rfl) ?_ (by simp [hup])
          rw [hM.tipLevel_eq hq (Or.inl rfl), hup, if_neg Bool.false_ne_true, hlo]
        · exact hend (g₁ e) δe (hg₁ e hq).1 hδe (hg₁ e hq).2.2.1 (Or.inl ⟨rfl, hlo.symm⟩)
            (fun v hv => by
              rw [one_mul, ← hlo]
              exact (hg₁ e hq).2.2.2 v hv)
      · obtain ⟨q, hq, rfl⟩ := exists_isTip_of_not_isFirst (hM.not_isFirst_of_up hup)
        have hupq : M.up q = false := by
          have h1 := hM.up_next q hq
          rw [hup] at h1
          cases hq' : M.up q
          · rfl
          · rw [hq'] at h1
            exact Bool.noConfusion h1
        refine htip q hq (Or.inr rfl) ?_ (by simp [hupq])
        rw [hM.tipLevel_eq hq (Or.inr rfl), hupq, if_neg Bool.false_ne_true, hlo]
    · exact hint ⟨hlo, hhi⟩ (Or.inl rfl)
  · rcases hhi.eq_or_lt with hhi | hhi
    · -- the upper end
      cases hup : M.up e
      · by_cases hfi : M.IsFirst e
        · exact hend (g₀ e) δe (hg₀ e hfi).1 hδe (hg₀ e hfi).2.2.1 (Or.inr ⟨rfl, hhi⟩)
            (fun v hv => by
              rw [hhi, neg_one_mul, ← sub_eq_add_neg]
              exact (hg₀ e hfi).2.2.2 v hv)
        · obtain ⟨q, hq, rfl⟩ := exists_isTip_of_not_isFirst hfi
          have hupq : M.up q = true := by
            have h1 := hM.up_next q hq
            rw [hup] at h1
            cases hq' : M.up q
            · rw [hq'] at h1
              exact Bool.noConfusion h1
            · rfl
          refine htip q hq (Or.inr rfl) ?_ (by simp [hupq])
          rw [hM.tipLevel_eq hq (Or.inr rfl), hupq, if_pos rfl, hhi]
      · have hq : M.IsTip e := hM.isTip_of_up hup
        refine htip e hq (Or.inl rfl) ?_ (by simp [hup])
        rw [hM.tipLevel_eq hq (Or.inl rfl), hup, if_pos rfl, hhi]
    · exact hint ⟨hlo, hhi⟩ (Or.inr rfl)

/-- The two edges at a critical point have the same limit position at its level. -/
theorem endPos_next (hM : M.IsMorseLike h p) {q : Fin M.c} (hq : M.IsTip q) :
    M.endPos (M.next q) (M.tipLevel q) = M.endPos q (M.tipLevel q) := by
  obtain ⟨f, δ, hδ, hf, -, -⟩ := hM.tips
  have hE : ∀ e, (e = q ∨ e = M.next q) →
      ((if M.up q then (-1 : ℝ) else 1) = 1 ∧ M.tipLevel q = M.lo e) ∨
        ((if M.up q then (-1 : ℝ) else 1) = -1 ∧ M.tipLevel q = M.hi e) := by
    intro e he
    rw [hM.tipLevel_eq hq he]
    cases hup : M.up q
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩
  have h1 := (hM.alive_and_eq_endPos_of_chart q (ψ := fun v => f q (-v)) (hE q (Or.inl rfl))
    ((hf q hq).1.comp contDiff_neg) hδ (hf q hq).2.2.1
    (fun v hv => by
      rw [← M.tipHeight_eq]
      exact ((hf q hq).2.2.2.2 v hv).1)).2
  have h2 := (hM.alive_and_eq_endPos_of_chart (M.next q) (ψ := f q) (hE _ (Or.inr rfl))
    (hf q hq).1 hδ (hf q hq).2.2.2.1
    (fun v hv => by
      rw [← M.tipHeight_eq]
      exact ((hf q hq).2.2.2.2 v hv).2)).2
  rw [← h2, ← h1, neg_zero]

/-- The limit position of the first edge of a string at the top of the box is the end point of
the string. -/
theorem endPos_of_isFirst (hM : M.IsMorseLike h p) {e : Fin M.c} (he : M.IsFirst e) :
    M.endPos e h = p (M.strand e) := by
  obtain ⟨g₀, g₁, δ, hδ, hg₀, -⟩ := hM.ends
  have h1 := (hM.alive_and_eq_endPos_of_chart e (ψ := g₀ e) (E := M.hi e) (s := -1)
    (Or.inr ⟨rfl, rfl⟩) (hg₀ e he).1 hδ (hg₀ e he).2.2.1
    (fun v hv => by
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact (hg₀ e he).2.2.2 v hv)).2
  rw [← (hM.first e he).2, ← h1, (hg₀ e he).2.1]

/-- The limit position of the last edge of a string at the bottom of the box is the end point
of the string. -/
theorem endPos_of_not_isTip (hM : M.IsMorseLike h p) {e : Fin M.c} (he : ¬ M.IsTip e) :
    M.endPos e 0 = p (M.strand e) := by
  obtain ⟨g₀, g₁, δ, hδ, -, hg₁⟩ := hM.ends
  have h1 := (hM.alive_and_eq_endPos_of_chart e (ψ := g₁ e) (E := M.lo e) (s := 1)
    (Or.inl ⟨rfl, rfl⟩) (hg₁ e he).1 hδ (hg₁ e he).2.2.1
    (fun v hv => by
      rw [one_mul]
      exact (hg₁ e he).2.2.2 v hv)).2
  rw [← (hM.last e he).2, ← h1, (hg₁ e he).2.1]

/-- The limit point of an edge at a height of its closed interval of heights lies in the closure
of the union of the edges. -/
theorem endPos_mem_closure (hM : M.IsMorseLike h p) {e : Fin M.c} {E : ℝ}
    (hE : M.lo e ≤ E ∧ E ≤ M.hi e) :
    (M.endPos e E, E) ∈ closure {x : ℂ × ℝ | ∃ f, M.Alive f x.2 ∧ x.1 = M.pos f x.2} := by
  have hs : ∃ s : ℝ, (s = 1 ∧ M.lo e ≤ E ∧ E < M.hi e) ∨ (s = -1 ∧ M.lo e < E ∧ E ≤ M.hi e) := by
    rcases hE.2.eq_or_lt with hhi | hhi
    · exact ⟨-1, Or.inr ⟨rfl, hhi ▸ hM.lo_lt_hi e, hE.2⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, hE.1, hhi⟩⟩
  obtain ⟨s, hs⟩ := hs
  obtain ⟨ψ, δ, hδ, hψ, hch, h0⟩ := hM.exists_side_chart e hs
  have hc : ContinuousAt ψ 0 :=
    hψ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)
  have hlim : Tendsto (fun v : ℝ => (ψ v, E + s * v ^ 2)) (𝓝[>] 0) (𝓝 (M.endPos e E, E)) := by
    have h1 : Tendsto (fun v : ℝ => (ψ v, E + s * v ^ 2)) (𝓝 0) (𝓝 (ψ 0, E + s * 0 ^ 2)) :=
      hc.tendsto.prodMk_nhds (by fun_prop : Continuous fun v : ℝ => E + s * v ^ 2).continuousAt
    rw [h0] at h1
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with v hv
  exact ⟨e, (hch v hv).1, (hch v hv).2.symm⟩

end IsMorseLike

/-- Just above and just below a level, the edges that live at a height are the edges whose
interval of heights begins at or contains the level, respectively ends at or contains it, and
the height is not an end of the interval of heights of any edge. -/
theorem exists_side_alive (M : StringPicture m) (E : ℝ) :
    ∃ δ > 0, ∀ v ∈ Ioo (0 : ℝ) δ,
      (∀ e, (M.Alive e (E + v ^ 2) ↔ M.lo e ≤ E ∧ E < M.hi e) ∧
        (M.Alive e (E - v ^ 2) ↔ M.lo e < E ∧ E ≤ M.hi e)) ∧
      (∀ f, E + v ^ 2 ≠ M.lo f ∧ E + v ^ 2 ≠ M.hi f) ∧
      ∀ f, E - v ^ 2 ≠ M.lo f ∧ E - v ^ 2 ≠ M.hi f := by
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ f : Fin M.c,
      (M.lo f ≠ E → r < |M.lo f - E|) ∧ (M.hi f ≠ E → r < |M.hi f - E|) := by
    rw [eventually_all]
    intro f
    have h1 : ∀ x : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), x ≠ E → r < |x - E| := by
      intro x
      by_cases hx : x = E
      · exact Eventually.of_forall fun r hne => absurd hx hne
      · exact (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hx))).mono fun r hr _ => hr
    exact (h1 (M.lo f)).and (h1 (M.hi f))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hsmall : ∀ v ∈ Ioo (0 : ℝ) (√ε), ∀ f : Fin M.c,
      (M.lo f ≠ E → v ^ 2 < |M.lo f - E|) ∧ (M.hi f ≠ E → v ^ 2 < |M.hi f - E|) := by
    intro v hv
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg v)]
    exact (Real.lt_sqrt hv.1.le).1 hv.2
  have key : ∀ v ∈ Ioo (0 : ℝ) (√ε), ∀ x : ℝ, (x ≠ E → v ^ 2 < |x - E|) →
      (x < E + v ^ 2 ↔ x ≤ E) ∧ (E - v ^ 2 < x ↔ E ≤ x) ∧ E + v ^ 2 ≠ x ∧ E - v ^ 2 ≠ x := by
    intro v hv x hx
    have hv2 : 0 < v ^ 2 := pow_pos hv.1 2
    by_cases hxE : x = E
    · subst hxE
      exact ⟨⟨fun _ => le_rfl, fun _ => by linarith⟩, ⟨fun _ => le_rfl, fun _ => by linarith⟩,
        by linarith, by linarith⟩
    · have h1 := hx hxE
      rcases lt_or_gt_of_ne hxE with hlt | hgt
      · rw [abs_of_neg (by linarith)] at h1
        exact ⟨⟨fun _ => hlt.le, fun _ => by linarith⟩,
          ⟨fun h2 => by linarith, fun h2 => by linarith⟩, by linarith, by linarith⟩
      · rw [abs_of_pos (by linarith)] at h1
        exact ⟨⟨fun h2 => by linarith, fun h2 => by linarith⟩,
          ⟨fun _ => hgt.le, fun _ => by linarith⟩, by linarith, by linarith⟩
  refine ⟨√ε, Real.sqrt_pos.2 hε, fun v hv => ⟨fun e => ?_, fun f => ?_, fun f => ?_⟩⟩
  · obtain ⟨hl1, hl2, -, -⟩ := key v hv (M.lo e) (hsmall v hv e).1
    obtain ⟨hh1, hh2, -, -⟩ := key v hv (M.hi e) (hsmall v hv e).2
    have hv2 : 0 < v ^ 2 := pow_pos hv.1 2
    constructor
    · change M.lo e < E + v ^ 2 ∧ E + v ^ 2 < M.hi e ↔ _
      rw [hl1]
      exact and_congr_right fun _ => ⟨fun h2 => by linarith, fun h2 => by
        by_contra hcon
        exact absurd (hh1.1 (lt_of_le_of_ne (not_lt.1 hcon) (key v hv (M.hi e)
          (hsmall v hv e).2).2.2.1.symm)) (not_le.2 h2)⟩
    · change M.lo e < E - v ^ 2 ∧ E - v ^ 2 < M.hi e ↔ _
      rw [hh2]
      exact and_congr_left fun _ => ⟨fun h2 => by linarith, fun h2 => by
        by_contra hcon
        exact absurd (hl2.1 (lt_of_le_of_ne (not_lt.1 hcon) (key v hv (M.lo e)
          (hsmall v hv e).1).2.2.2)) (not_le.2 h2)⟩
  · exact ⟨(key v hv (M.lo f) (hsmall v hv f).1).2.2.1, (key v hv (M.hi f) (hsmall v hv f).2).2.2.1⟩
  · exact ⟨(key v hv (M.lo f) (hsmall v hv f).1).2.2.2, (key v hv (M.hi f) (hsmall v hv f).2).2.2.2⟩

namespace IsWirtingerKZ

open Classical in
/-- For a solution of the Wirtinger–KZ system, the terms of the edges whose interval of heights
begins at a level above the bottom of the box cancel: these edges come in pairs at the minima,
with opposite signs, the same series and the same limit position. -/
theorem sum_lo_eq_zero {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} (hΘ : M.IsWirtingerKZ Θ)
    (hM : M.IsMorseLike h p) {E : ℝ} (hE : 0 < E) (w : List (Fin m)) (z : ℂ) :
    ∑ e, (if M.lo e = E then M.dir e * Θ e E w / (z - M.endPos e E) else 0) = 0 := by
  rw [hM.sum_eq_sum_isTip_down, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro e _
    by_cases he : M.IsTip e
    · rw [if_pos he]
    · rw [if_neg he, if_neg]
      rw [(hM.last e he).2]
      exact hE.ne
  · intro e _
    by_cases he : M.IsTip e ∧ M.up e = false
    · rw [if_pos he, hM.lo_next e he.1 he.2]
      by_cases hlo : M.lo e = E
      · have hlev : M.tipLevel e = E := by rw [tipLevel_eq_lo M he.2, hlo]
        rw [if_pos hlo, if_pos hlo, ← hlev, hM.dir_next he.1, hΘ.tip e he.1, hM.endPos_next he.1]
        ring
      · rw [if_neg hlo, if_neg hlo, add_zero]
    · rw [if_neg he]

open Classical in
/-- For a solution of the Wirtinger–KZ system, the terms of the edges whose interval of heights
ends at a level below the top of the box cancel: these edges come in pairs at the maxima, with
opposite signs, the same series and the same limit position. -/
theorem sum_hi_eq_zero {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} (hΘ : M.IsWirtingerKZ Θ)
    (hM : M.IsMorseLike h p) {E : ℝ} (hE : E < h) (w : List (Fin m)) (z : ℂ) :
    ∑ e, (if M.hi e = E then M.dir e * Θ e E w / (z - M.endPos e E) else 0) = 0 := by
  rw [hM.sum_eq_sum_isTip_up, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro e _
    by_cases he : M.IsFirst e
    · rw [if_pos he, if_neg]
      rw [(hM.first e he).2]
      exact hE.ne'
    · rw [if_neg he]
  · intro e _
    by_cases he : M.IsTip e ∧ M.up e = true
    · rw [if_pos he, hM.hi_next e he.1 he.2]
      by_cases hhi : M.hi e = E
      · have hlev : M.tipLevel e = E := by rw [tipLevel_eq_hi M he.2, hhi]
        rw [if_pos hhi, if_pos hhi, ← hlev, hM.dir_next he.1, hΘ.tip e he.1, hM.endPos_next he.1]
        ring
      · rw [if_neg hhi, if_neg hhi, add_zero]
    · rw [if_neg he]

end IsWirtingerKZ

end StringPicture

end Milnor

end Kontsevich

end
