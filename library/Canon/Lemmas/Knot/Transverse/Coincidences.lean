/-
The horizontal radial chords between two edges of a flat transverse polygon.
-/
import Canon.Lemmas.Knot.Transverse.Staircase

/-!
# Coincidences of two edges of a flat polygon

If a flat transverse polygon has horizontal radial chords between a clockwise edge and another
edge, there is only one, by the identity `Knot.sub_mul_cross2_eq`.  So finitely many new break
points move all such chords to ends of edges.

* `Knot.IsTransPath.coincidence_unique`: uniqueness for a pair of edges.
* `Knot.IsTransPath.exists_breaks_at_coincidences`: the new break points.
-/

open PolyLink

noncomputable section

namespace Knot

variable {n : ℕ}

/-- **The sign that makes coincidences unique.**  Here `cU < 0` and `cX` are the cross products
of two edges, `dU` and `dX` their rises; the second is counterclockwise, or clockwise and flat
at a chord with factor `σ₀`. -/
theorem coincidence_bracket_ne {cU cX dU dX σ σ₀ : ℝ} (hcU : cU < 0) (hdU : -cU < dU)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hσ₀ : σ₀ ∈ Set.Icc (0 : ℝ) 1) (hX : -cX < dX) (hcX : cX ≠ 0)
    (hflat : cX < 0 → σ₀ * dX < -cX) :
    (0 < cX → 0 < dU * cX - σ * σ₀ * cU * dX) ∧ (cX < 0 → σ * σ₀ * -cU * dX < dU * -cX) ∧
      dU * cX - σ * σ₀ * cU * dX ≠ 0 := by
  have hs : 0 ≤ σ * σ₀ * -cU := mul_nonneg (mul_nonneg hσ.1 hσ₀.1) (by linarith)
  have hs1 : σ * σ₀ ≤ 1 := mul_le_one₀ hσ.2 hσ₀.1 hσ₀.2
  have hpos : 0 < cX → 0 < dU * cX - σ * σ₀ * cU * dX := fun h => by
    have h1 := mul_le_mul_of_nonneg_left hX.le hs
    have h2 := mul_le_mul_of_nonneg_right hs1 (mul_nonneg (neg_nonneg.2 hcU.le) h.le)
    have h3 := mul_lt_mul_of_pos_right hdU h
    linarith
  have hneg : cX < 0 → σ * σ₀ * -cU * dX < dU * -cX := fun h => by
    have hdX : 0 < dX := by linarith
    have h1 : σ * (σ₀ * dX) ≤ σ₀ * dX := mul_le_of_le_one_left (mul_nonneg hσ₀.1 hdX.le) hσ.2
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (hflat h).le) (neg_nonneg.2 hcU.le)
    have h3 := mul_lt_mul_of_pos_right hdU (neg_pos.2 h)
    linarith
  refine ⟨hpos, hneg, ?_⟩
  rcases lt_or_gt_of_ne hcX with h | h
  · have := hneg h
    intro h0
    linarith
  · exact (hpos h).ne'

namespace IsTransPath

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- The rise of an edge exceeds minus its cross product. -/
theorem neg_cross2_lt (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ} (hg : IsGap (B i) a b) :
    -cross2 (q i a) (q i b) < q i b 2 - q i a 2 := by
  have h1 := h.rate i a b hg
  have h2 := mul_pos h.rate_pos (sub_pos.2 hg.2.2.1)
  unfold contactIncrement at h1
  linarith

/-- **Uniqueness of coincidences.**  In a flat family a clockwise edge and another edge have at
most one horizontal radial chord from the first towards the axis to the second. -/
theorem coincidence_unique (h : IsTransPath B γ μ C q)
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) (hflat : IsFlat B q)
    {i j : Fin n} {a b c d : ℝ} (hg : IsGap (B i) a b) (hbad : cross2 (q i a) (q i b) < 0)
    (hg' : IsGap (B j) c d) {s s₀ t t₀ σ σ₀ : ℝ} (hs : s ∈ Set.Icc a b) (hs₀ : s₀ ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc c d) (ht₀ : t₀ ∈ Set.Icc c d) (hσ : σ ∈ Set.Ico (0 : ℝ) 1)
    (hσ₀ : σ₀ ∈ Set.Ico (0 : ℝ) 1) (hco : Coincides (q i s) (q j t) σ)
    (hco₀ : Coincides (q i s₀) (q j t₀) σ₀) : s = s₀ ∧ t = t₀ := by
  obtain ⟨hz, hx, hy⟩ := hco
  have hco₀' := hco₀
  obtain ⟨hz₀, hx₀, hy₀⟩ := hco₀'
  simp only [h.apply_of_gap' hg hs, h.apply_of_gap' hg' ht] at hz hx hy
  simp only [h.apply_of_gap' hg hs₀, h.apply_of_gap' hg' ht₀] at hz₀ hx₀ hy₀
  have hid := sub_mul_cross2_eq hx hy hx₀ hy₀
  obtain ⟨-, -, hne'⟩ := coincidence_bracket_ne (dU := q i b 2 - q i a 2)
    (dX := q j d 2 - q j c 2) hbad (h.neg_cross2_lt hg) ⟨hσ.1, hσ.2.le⟩ ⟨hσ₀.1, hσ₀.2.le⟩
    (h.neg_cross2_lt hg') (hne j c d hg')
    fun hc => hflat i a b hg hbad s₀ hs₀ j c d hg' hc t₀ ht₀ σ₀ hσ₀ hco₀
  have hzero : ((s - a) / (b - a) - (s₀ - a) / (b - a)) *
      ((q i b 2 - q i a 2) * cross2 (q j c) (q j d) -
        σ * σ₀ * cross2 (q i a) (q i b) * (q j d 2 - q j c 2)) = 0 := by
    linear_combination (q j d 2 - q j c 2) * hid - cross2 (q j c) (q j d) * hz +
      cross2 (q j c) (q j d) * hz₀
  have hd := sub_pos.2 hg.2.2.1
  have hd' := sub_pos.2 hg'.2.2.1
  rcases mul_eq_zero.1 hzero with h0 | h0
  · refine ⟨?_, ?_⟩
    · rw [← sub_div, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0 <;> linarith
    · rw [h0, mul_zero, zero_mul] at hid
      rcases mul_eq_zero.1 hid with h1 | h1
      · rw [← sub_div, div_eq_zero_iff] at h1
        rcases h1 with h1 | h1 <;> linarith
      · exact absurd h1 (hne j c d hg')
  · exact absurd h0 hne'

/-- **Break points at all coincidences.**  A flat family without radial edges has more break
points after which both ends of every horizontal radial chord from a clockwise edge towards the
axis are break points. -/
theorem exists_breaks_at_coincidences (h : IsTransPath B γ μ C q)
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) (hflat : IsFlat B q) :
    ∃ (B' : Fin n → Set ℝ) (γ' : ℝ), 0 < γ' ∧ (∀ i, B i ⊆ B' i) ∧ IsTransPath B' γ' μ C q ∧
      (∀ i a b, IsGap (B' i) a b → cross2 (q i a) (q i b) ≠ 0) ∧ IsFlat B' q ∧
      ∀ i a b, IsGap (B' i) a b → cross2 (q i a) (q i b) < 0 → ∀ s ∈ Set.Icc a b, ∀ j t,
        ∀ σ ∈ Set.Ico (0 : ℝ) 1, Coincides (q i s) (q j t) σ → s ∈ B' i ∧ t ∈ B' j := by
  classical
  -- the gaps that begin in the first period
  set G : Set (Fin n × ℝ × ℝ) :=
    {x | IsGap (B x.1) x.2.1 x.2.2 ∧ x.2.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi)} with hG
  have hGfin : G.Finite := by
    refine ((Set.finite_univ (α := Fin n)).biUnion fun i _ =>
      ((h.breaks i).finite_gaps).image fun p => (i, p.1, p.2)).subset ?_
    rintro ⟨i, a, b⟩ hx
    exact Set.mem_biUnion (Set.mem_univ i) ⟨(a, b), hx, rfl⟩
  -- the ends of the chord of a pair of gaps
  let ends : (Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ) → Set (ℝ × ℝ) := fun x =>
    {p | cross2 (q x.1.1 x.1.2.1) (q x.1.1 x.1.2.2) < 0 ∧ p.1 ∈ Set.Icc x.1.2.1 x.1.2.2 ∧
      p.2 ∈ Set.Icc x.2.2.1 x.2.2.2 ∧
      ∃ σ ∈ Set.Ico (0 : ℝ) 1, Coincides (q x.1.1 p.1) (q x.2.1 p.2) σ}
  have hends : ∀ x ∈ G ×ˢ G, (ends x).Finite := fun x hx => by
    refine Set.Subsingleton.finite ?_
    rintro p ⟨hb, hs, ht, σ, hσ, hco⟩ p' ⟨-, hs', ht', σ', hσ', hco'⟩
    obtain ⟨h1, h2⟩ :=
      h.coincidence_unique hne hflat hx.1.1 hb hx.2.1 hs hs' ht ht' hσ hσ' hco hco'
    exact Prod.ext h1 h2
  let K : Fin n → Set ℝ := fun i => ⋃ x ∈ G ×ˢ G,
    (fun p : ℝ × ℝ => p.1) '' {p | p ∈ ends x ∧ x.1.1 = i} ∪
      (fun p : ℝ × ℝ => p.2) '' {p | p ∈ ends x ∧ x.2.1 = i}
  have hK : ∀ i, (K i).Finite := fun i => (hGfin.prod hGfin).biUnion fun x hx =>
    (((hends x hx).subset fun p hp => hp.1).image _).union
      (((hends x hx).subset fun p hp => hp.1).image _)
  have hB : ∀ i, ∃ B' γ', IsBreakSet B' γ' ∧ B i ⊆ B' ∧ K i ⊆ B' := fun i => by
    obtain ⟨B', γ', h1, h2, h3, -⟩ := (h.breaks i).exists_insert (hK i)
    exact ⟨B', γ', h1, h2, h3⟩
  choose B' γ' hB' hsub hKsub using hB
  obtain ⟨γ₀, hγ₀, hγ₀le⟩ := exists_pos_forall_le_of_finite γ' fun i => (hB' i).pos
  have hB'' : ∀ i, IsBreakSet (B' i) γ₀ := fun i => (hB' i).mono hγ₀ (hγ₀le i)
  obtain ⟨h', hcr⟩ := h.subdivide hB'' hsub
  have hbad' : ∀ i x y, IsGap (B' i) x y → cross2 (q i x) (q i y) < 0 → ∃ a b, IsGap (B i) a b ∧
      a ≤ x ∧ y ≤ b ∧ cross2 (q i a) (q i b) < 0 := by
    intro i x y hxy hneg
    obtain ⟨a, b, hg, hax, hyb, he⟩ := hcr i x y hxy
    refine ⟨a, b, hg, hax, hyb, neg_of_mul_neg_right ?_ (div_nonneg (sub_nonneg.2 hxy.2.2.1.le)
      (sub_nonneg.2 hg.2.2.1.le))⟩
    rwa [← he]
  refine ⟨B', γ₀, hγ₀, hsub, h', fun i x y hxy => ?_, fun i x y hxy hneg s hs j c d hcd hneg' t ht σ hσ
    hco => ?_, fun i x y hxy hneg s hs j t σ hσ hco => ?_⟩
  · obtain ⟨a, b, hg, -, -, he⟩ := hcr i x y hxy
    rw [he]
    exact mul_ne_zero (div_pos (sub_pos.2 hxy.2.2.1) (sub_pos.2 hg.2.2.1)).ne' (hne i a b hg)
  · obtain ⟨a, b, hg, hax, hyb, hab⟩ := hbad' i x y hxy hneg
    obtain ⟨a', b', hg', hac, hdb, hab'⟩ := hbad' j c d hcd hneg'
    have h1 := hflat i a b hg hab s ⟨hax.trans hs.1, hs.2.trans hyb⟩ j a' b' hg' hab' t
      ⟨hac.trans ht.1, ht.2.trans hdb⟩ σ hσ hco
    have hlt := hcd.2.2.1
    have hd' := sub_pos.2 hg'.2.2.1
    have hcm : c ∈ Set.Icc a' b' := ⟨hac, by linarith⟩
    have hdm : d ∈ Set.Icc a' b' := ⟨by linarith, hdb⟩
    rw [h.cross2_of_gap hg' hcm hdm, h.apply_of_gap' hg' hcm, h.apply_of_gap' hg' hdm]
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos (sub_pos.2 hlt) hd')
    have e : (d - c) / (b' - a') = (d - a') / (b' - a') - (c - a') / (b' - a') := by
      rw [← sub_div]
      ring
    rw [e] at h2 ⊢
    linarith
  · obtain ⟨a, b, hg, hax, hyb, hab⟩ := hbad' i x y hxy hneg
    obtain ⟨c, d, hg', hct, htd⟩ := (h.breaks j).exists_gap t
    obtain ⟨k, hk, hk'⟩ := (h.breaks i).exists_shift_mem hg
    obtain ⟨m, hm, hm'⟩ := (h.breaks j).exists_shift_mem hg'
    have hperi : ∀ v, q i (v + k * (2 * Real.pi)) = q i v := fun v => (h.periodic i).int_mul k v
    have hperj : ∀ v, q j (v + m * (2 * Real.pi)) = q j v := fun v => (h.periodic j).int_mul m v
    set X : (Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ) :=
      ((i, a + k * (2 * Real.pi), b + k * (2 * Real.pi)),
        (j, c + m * (2 * Real.pi), d + m * (2 * Real.pi))) with hX
    have hXG : X ∈ G ×ˢ G := ⟨⟨hk, hk'⟩, hm, hm'⟩
    have hp : (s + k * (2 * Real.pi), t + m * (2 * Real.pi)) ∈ ends X := by
      refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, σ, hσ, ?_⟩ <;> simp only [hX, hperi, hperj]
      · exact hab
      · linarith [hs.1]
      · linarith [hs.2]
      · linarith
      · linarith
      · exact hco
    constructor
    · have h1 : s + k * (2 * Real.pi) ∈ B' i :=
        hKsub i (Set.mem_biUnion hXG (Or.inl ⟨_, ⟨hp, rfl⟩, rfl⟩))
      have h2 := (hB' i).add_int_mul_mem h1 (-k)
      rwa [Int.cast_neg, neg_mul, add_neg_cancel_right] at h2
    · have h1 : t + m * (2 * Real.pi) ∈ B' j :=
        hKsub j (Set.mem_biUnion hXG (Or.inr ⟨_, ⟨hp, rfl⟩, rfl⟩))
      have h2 := (hB' j).add_int_mul_mem h1 (-m)
      rwa [Int.cast_neg, neg_mul, add_neg_cancel_right] at h2

end IsTransPath

end Knot
