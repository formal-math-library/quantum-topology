/-
The two sides of the middle hole of the standard surface of genus three.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.OppositeDiagram

/-!
# Curves on opposite sides of a hole bound no annulus

The part of the standard surface over an interval that contains an end of the axis is connected.
So the two curves on opposite sides of the middle hole cut the surface in exactly two parts, and an
annulus between them would be one of these and contain the curves at another hole.

## Main results

* `HandleCalculus.DiagramModels.isPreconnected_over`.
* `HandleCalculus.DiagramModels.not_disjoint_oppositeBand`: an annulus between the two curves meets
  a curve at another hole.
-/

open Set Metric Function Topology Surface Surface.StandardModel
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The part of the surface over an interval of the axis that contains an end of it is connected:
a vertical arc leads from each point to the unit circle. -/
theorem isPreconnected_over {g : ℕ} {I : Set ℝ} (hI : I.OrdConnected) {e : ℝ} (he : e ^ 2 = 1)
    (heI : e ∈ I) : IsPreconnected {q : carrier g | (q : E3) 0 ∈ I} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  refine isPreconnected_of_forall !₂[e, 0, 0] ?_
  rintro _ ⟨⟨q, hq⟩, hqI, rfl⟩
  have hmem : ∀ p : E3, p ∈ carrier g → p 0 ∈ I →
      p ∈ ((↑) : carrier g → E3) '' {q : carrier g | (q : E3) 0 ∈ I} := fun p hp hpI =>
    ⟨⟨p, hp⟩, hpI, rfl⟩
  obtain ⟨σ, w, hσ, hw, hwq⟩ : ∃ (σ : ℝ) (w : ℂ), σ ^ 2 = 1 ∧ 0 ≤ profile g w.re w.im ∧
      sheet g σ w = q := by
    rw [carrier_eq_union] at hq
    rcases hq with ⟨w, hw, h⟩ | ⟨w, hw, h⟩
    exacts [⟨1, w, by norm_num, hw, h⟩, ⟨-1, w, by norm_num, hw, h⟩]
  have hx : q 0 = w.re := by rw [← hwq]; simp [sheet]
  obtain ⟨ε, hε, hy⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * |w.im| = w.im := by
    rcases le_total 0 w.im with h | h
    exacts [⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩,
      ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩]
  obtain ⟨hdisc, hhole⟩ := profile_nonneg_iff.1 hw
  have hsq : √(1 - w.re ^ 2) ^ 2 = 1 - w.re ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg w.im])
  -- the rim
  have hrim : ∀ x : ℝ, x ^ 2 ≤ 1 → profile g x (ε * √(1 - x ^ 2)) = 0 := fun x h =>
    profile_eq_zero_iff.2 (.inl (by rw [mul_pow, hε, Real.sq_sqrt (by linarith)]; ring))
  let V : ℝ → E3 := fun τ => sheet g σ ⟨w.re, ε * τ⟩
  let U : ℝ → E3 := fun x => !₂[x, ε * √(1 - x ^ 2), 0]
  have hV : Continuous V := by
    refine (continuous_sheet g σ).comp ?_
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hU : Continuous U := by fun_prop
  have hle : |w.im| ≤ √(1 - w.re ^ 2) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have hmeet : V √(1 - w.re ^ 2) = U w.re := by
    simp [V, U, sheet, hrim w.re (by nlinarith [sq_nonneg w.im])]
  refine ⟨V '' Icc |w.im| √(1 - w.re ^ 2) ∪ U '' uIcc e w.re, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨τ, ⟨hτ, hτ'⟩, rfl⟩ | ⟨x, hxm, rfl⟩)
    · refine hmem _ (sheet_mem_carrier hσ (profile_nonneg_iff.2 ⟨?_, fun i => ?_⟩)) ?_
      · have := pow_le_pow_left₀ ((abs_nonneg _).trans hτ) hτ' 2
        rw [hsq] at this
        show 0 ≤ 1 - w.re ^ 2 - (ε * τ) ^ 2
        rw [mul_pow, hε]
        linarith
      · have h1 := hhole i
        have h2 := pow_le_pow_left₀ (abs_nonneg _) hτ 2
        rw [sq_abs] at h2
        unfold hole at h1 ⊢
        show 0 ≤ _ + (ε * τ) ^ 2 - _
        rw [mul_pow, hε]
        linarith
      · simpa [V, sheet, ← hx] using hqI
    · have hI1 : ∀ a : ℝ, a ^ 2 ≤ 1 → a ∈ Icc (-1 : ℝ) 1 := fun a h =>
        abs_le.1 ((sq_le_one_iff_abs_le_one a).1 h)
      have hx1 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (abs_le.2 (uIcc_subset_Icc
        (hI1 e he.le) (hI1 w.re (by nlinarith [sq_nonneg w.im])) hxm))
      refine hmem _ ?_ ?_
      · show (0 : ℝ) ^ 2 = profile g x (ε * √(1 - x ^ 2))
        rw [hrim x hx1]
        norm_num
      · exact hI.uIcc_subset heI (hx ▸ hqI) hxm
  · exact .inr ⟨e, left_mem_uIcc, by simp [U, he]⟩
  · refine .inl ⟨|w.im|, left_mem_Icc.2 hle, ?_⟩
    simp only [V, hy]
    exact hwq
  · exact IsPreconnected.union (U w.re) ⟨_, right_mem_Icc.2 hle, hmeet⟩ ⟨_, right_mem_uIcc, rfl⟩
      (isPreconnected_Icc.image _ hV.continuousOn) (isPreconnected_uIcc.image _ hU.continuousOn)

/-- The two curves on opposite sides of the middle hole are the part of the surface over one place
of the axis. -/
theorem mem_opposite_iff {q : carrier 3} :
    q ∈ (range (oppositeCurve 2 1) ∪ range (oppositeCurve 0 1) : Set (standard 3)) ↔
      (q : E3) 0 = chordX 1 (-1) := by
  have h2 : (range (oppositeCurve 2 1) : Set (carrier 3)) = riseCircle 3 1 (chordOffset (-1)) :=
    range_curve_succ 1
  have h0 : (range (oppositeCurve 0 1) : Set (carrier 3)) = _ := range_fallLoop
  have hX : chordX 1 (-1) = Surface.holeCentre 3 1 + chordOffset (-1) := by
    simp [chordX, chordOffset]
  show q ∈ (range (oppositeCurve 2 1) : Set (carrier 3)) ∨
    q ∈ (range (oppositeCurve 0 1) : Set (carrier 3)) ↔ _
  rw [h2, h0, hX]
  constructor
  · rintro (h | ⟨x, h, rfl⟩)
    · exact h.1
    · rw [holeTurn_val]
      simpa using h.1
  · intro h
    rcases le_total 0 ((q : E3) 1) with h1 | h1
    · exact .inl ⟨h, h1⟩
    · refine .inr ⟨holeTurn q, ⟨?_, ?_⟩, holeTurn_holeTurn q⟩ <;> rw [holeTurn_val] <;> simpa

/-- **The two curves on opposite sides of the middle hole bound no annulus away from the other
holes.** -/
theorem not_disjoint_oppositeBand {A : Circle × ℝ → standard 3}
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1))
    (h0 : range (fun u => A (u, 0)) = range (oppositeCurve 2 1))
    (h1 : range (fun u => A (u, 1)) = range (oppositeCurve 0 1)) :
    ∃ b c, b ≠ 1 ∧ ¬ Disjoint (A '' (univ ×ˢ Icc (0 : ℝ) 1)) (range (oppositeCurve c b)) := by
  set P : Set (Circle × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  set Q : Set (Circle × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1
  have hQP : Q ⊆ P := prod_mono subset_rfl Ioo_subset_Icc_self
  have hQ : IsOpen Q := isOpen_univ.prod isOpen_Ioo
  have hQc : IsPreconnected Q := isPreconnected_univ.prod isPreconnected_Ioo
  have hloc := hA.isLocalHomeomorphOn
  have hcont : ContinuousOn A P := hloc.continuousOn
  have hW : IsOpen (A '' Q) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hloc.map_nhds_eq (hQP hp)]
    exact Filter.image_mem_map (hQ.mem_nhds hp))
  have hK : IsClosed (A '' P) :=
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn hcont).isClosed
  have hlevel : ∀ p ∈ P, p ∉ Q → (A p : E3) 0 = chordX 1 (-1) := by
    rintro ⟨u, t⟩ ⟨-, ht⟩ hp
    refine mem_opposite_iff.1 ?_
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [.inl (h0 ▸ ⟨u, rfl⟩), .inr (h1 ▸ ⟨u, rfl⟩), absurd ⟨mem_univ u, h⟩ hp]
  have hopen : ∀ p ∈ Q, (A p : E3) 0 ≠ chordX 1 (-1) := fun p hp h => by
    have hp' := hp.2
    rcases mem_opposite_iff.2 h with h | h
    · obtain ⟨u, hu⟩ := h0.ge h
      exact hp'.1.ne (congrArg Prod.snd (hi ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩ (hQP hp) hu))
    · obtain ⟨u, hu⟩ := h1.ge h
      exact hp'.2.ne' (congrArg Prod.snd (hi ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩ (hQP hp) hu))
  have hside : ∀ D : Set (standard 3), IsPreconnected D →
      (∀ q ∈ D, (q : E3) 0 ≠ chordX 1 (-1)) → A '' Q ⊆ D → D ⊆ A '' P := fun D hD hD' h => by
    have hne : (A '' Q).Nonempty := ⟨_, (1, 1 / 2), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
    refine (hD.subset_left_of_subset_union hW hK.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono hQP)) (fun q hq => ?_)
      (by rwa [inter_eq_right.2 h])).trans (image_mono hQP)
    by_contra hcon
    obtain ⟨hq1, hq2⟩ := not_or.1 hcon
    obtain ⟨p, hp, rfl⟩ := not_not.1 hq2
    exact hD' _ hq (hlevel p hp fun hpQ => hq1 ⟨p, hpQ, rfl⟩)
  have hc : Continuous fun q : standard 3 => (q : E3) 0 := by fun_prop
  have hX := abs_le.1 (abs_chordX_sub_le 1 (-1))
  have hleft := abs_le.1 (abs_oppositeCurve_sub_le 0 0 1)
  have hright := abs_le.1 (abs_oppositeCurve_sub_le 0 2 1)
  norm_num [Surface.holeCentre, holeRadius] at hX hleft hright
  have hfind : ∀ b c, b ≠ 1 → ∀ D : Set (standard 3), D ⊆ A '' P → oppositeCurve c b 1 ∈ D →
      ∃ b c, b ≠ 1 ∧ ¬ Disjoint (A '' P) (range (oppositeCurve c b)) := fun b c hb D h hD =>
    ⟨b, c, hb, not_disjoint_iff.2 ⟨_, h hD, mem_range_self _⟩⟩
  rcases (hQc.image A (hcont.mono hQP)).subset_or_subset (isOpen_Iio.preimage hc)
    (isOpen_Ioi.preimage hc) (disjoint_left.2 fun q h h' => lt_asymm h h') (by
      rintro _ ⟨p, hp, rfl⟩
      exact (hopen p hp).lt_or_gt) with h | h
  · refine hfind 0 0 (by decide) _ (hside _ (isPreconnected_over (g := 3) ordConnected_Iio
      (e := -1) (by norm_num) ?_) (fun q hq => ne_of_lt hq) h) ?_
    · show -1 < chordX 1 (-1)
      linarith
    · show (oppositeCurve 0 0 1 : E3) 0 < chordX 1 (-1)
      linarith
  · refine hfind 2 0 (by decide) _ (hside _ (isPreconnected_over (g := 3) ordConnected_Ioi
      (e := 1) (by norm_num) ?_) (fun q hq => ne_of_gt hq) h) ?_
    · show chordX 1 (-1) < 1
      linarith
    · show chordX 1 (-1) < (oppositeCurve 0 2 1 : E3) 0
      linarith

end HandleCalculus.DiagramModels

end
