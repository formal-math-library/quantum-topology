/-
Pushing the copies of a compressing disc to the edges of a band.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Exchange

/-!
# Compressions along the full width of a band

A compressing disc with its boundary on a band is pushed off along the band, to both sides.  If
nothing but the band and what is attached to its edges comes near, then the copies can be pushed on
until they have their boundaries on the edges.  The part of the band that is left between them and
the edges is first bent into the inside of the disc, and then straightened.

## Main results

* `FurtherProofs.HaydenSundberg.exists_radialPush`: pushes along the rays from the origin.
* `FurtherProofs.HaydenSundberg.exists_homeomorph_compress_edge`: the copies at the edges.
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg

/-- **Radial pushes.**  A homeomorphism that moves the points of the fibres `ℝ` of `T × ℝ`, but not
near the origin and below it, moves the points of the fibres `E` of `T × E` along the rays. -/
theorem exists_radialPush {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace T] (Q : T × ℝ ≃ₜ T × ℝ) (hQ : ∀ p, (Q p).1 = p.1) {a : ℝ} (ha : 0 < a)
    (hQa : ∀ p, p.2 ≤ a → Q p = p) : ∃ R : T × E ≃ₜ T × E, (∀ p, (R p).1 = p.1) ∧
      (∀ p, ‖(R p).2‖ = (Q (p.1, ‖p.2‖)).2) ∧
      ∀ p, Q (p.1, ‖p.2‖) = (p.1, ‖p.2‖) → R p = p := by
  -- the factors
  let m : (T × ℝ ≃ₜ T × ℝ) → T × ℝ → ℝ := fun Q p => 1 + ((Q p).2 - p.2) / max a p.2
  let F : (T × ℝ ≃ₜ T × ℝ) → T × E → T × E := fun Q p => (p.1, m Q (p.1, ‖p.2‖) • p.2)
  have hF : ∀ Q, Continuous (F Q) := fun Q => by
    have h : ∀ p : T × E, max a ‖p.2‖ ≠ 0 := fun p => (lt_max_of_lt_left ha).ne'
    have h1 : Continuous fun p : T × E => Q (p.1, ‖p.2‖) := by fun_prop
    exact continuous_fst.prodMk ((continuous_const.add ((h1.snd.sub (by fun_prop)).div
      (by fun_prop) h)).smul continuous_snd)
  have hmul : ∀ Q : T × ℝ ≃ₜ T × ℝ, (∀ p, p.2 ≤ a → Q p = p) → ∀ τ r,
      m Q (τ, r) * r = (Q (τ, r)).2 ∧ 0 ≤ m Q (τ, r) := fun Q hQ τ r => by
    rcases le_total r a with h | h
    · simp [m, hQ (τ, r) h]
    · have h0 : 0 < r := ha.trans_le h
      have h1 : 0 ≤ (Q (τ, r)).2 := by
        by_contra hn
        have h2 := hQ (Q (τ, r)) (by linarith)
        rw [Q.injective h2] at hn
        exact hn h0.le
      have h2 : m Q (τ, r) = (Q (τ, r)).2 / r := by
        simp only [m, max_eq_right h]
        field_simp
        ring
      rw [h2]
      exact ⟨div_mul_cancel₀ _ h0.ne', div_nonneg h1 h0.le⟩
  have hnorm : ∀ Q : T × ℝ ≃ₜ T × ℝ, (∀ p, p.2 ≤ a → Q p = p) → ∀ p, ‖(F Q p).2‖ =
      (Q (p.1, ‖p.2‖)).2 := fun Q hQ p => by
    obtain ⟨h1, h2⟩ := hmul Q hQ p.1 ‖p.2‖
    rw [← h1, norm_smul, Real.norm_of_nonneg h2]
  have hinv : ∀ Q : T × ℝ ≃ₜ T × ℝ, (∀ p, (Q p).1 = p.1) → (∀ p, p.2 ≤ a → Q p = p) → ∀ p,
      F Q.symm (F Q p) = p := fun Q hQ1 hQ p => by
    have hQ' : ∀ p, p.2 ≤ a → Q.symm p = p := fun p hp => Q.symm_apply_eq.2 (hQ p hp).symm
    have hp : (p.1, (Q (p.1, ‖p.2‖)).2) = Q (p.1, ‖p.2‖) := Prod.ext (hQ1 (p.1, ‖p.2‖)).symm rfl
    refine Prod.ext rfl ?_
    show m Q.symm (p.1, ‖(F Q p).2‖) • m Q (p.1, ‖p.2‖) • p.2 = p.2
    rw [hnorm Q hQ, smul_smul, hp]
    by_cases h0 : p.2 = 0
    · rw [h0, smul_zero]
    · have h1 := (hmul Q.symm hQ' p.1 (Q (p.1, ‖p.2‖)).2).1
      rw [hp, Q.symm_apply_apply, ← (hmul Q hQ p.1 ‖p.2‖).1, ← mul_assoc] at h1
      rw [mul_right_cancel₀ (norm_ne_zero_iff.2 h0) (h1.trans (one_mul ‖p.2‖).symm), one_smul]
  have hQ' : ∀ p, (Q.symm p).1 = p.1 := fun p => by rw [← hQ, Q.apply_symm_apply]
  refine ⟨⟨⟨F Q, F Q.symm, hinv Q hQ hQa, fun p => ?_⟩, hF Q, hF Q.symm⟩, fun _ => rfl,
    hnorm Q hQa, fun p hp => ?_⟩
  · have := hinv Q.symm hQ' (fun p hp => Q.symm_apply_eq.2 (hQa p hp).symm) p
    rwa [Q.symm_symm] at this
  · refine Prod.ext rfl ?_
    show m Q (p.1, ‖p.2‖) • p.2 = p.2
    simp [m, hp]

/-- Along the falling side the function `tent` is linear. -/
private theorem tent_of_mem {ε w t : ℝ} (hε : 0 < ε) (hw : ε < w) (h1 : ε ≤ t) (h2 : t ≤ w) :
    tent 0 ε w t = (w - t) / (w - ε) := by
  have h0 : 0 < w - ε := sub_pos.2 hw
  have h3 : (w - t) / (w - ε) ≤ 1 := (div_le_one h0).2 (by linarith)
  have h4 : 1 ≤ (t - 0) / (ε - 0) := by
    rw [sub_zero, sub_zero]
    exact (one_le_div hε).2 h1
  rw [tent, min_eq_right (h3.trans h4), max_eq_right (div_nonneg (by linarith) h0.le)]

/-- **The push to the edge** in the model.  The half planes `‖p.1‖ = 1`, `w ≤ |p.2.1|` rest, and the
disc of the width `ε` with the part of the band between it and the edge goes to the disc of the
width `w`. -/
private theorem exists_edgePush {ε w η : ℝ} (hε : 0 < ε) (hw : ε < w) (hη : 0 < η) :
    ∃ g : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ × ℝ,
      (∀ p, g p ≠ p → ‖p.1‖ < 1 + η ∧ |p.2.1| < w + η ∧ |p.2.2| < η) ∧
      (∀ p, ‖p.1‖ = 1 → w ≤ |p.2.1| → g p = p) ∧
      ∀ p, ‖(g p).1‖ ≤ 1 ∧ |(g p).2.1| = w ∧ (g p).2.2 = 0 ↔
        (‖p.1‖ = 1 ∧ ε ≤ |p.2.1| ∧ |p.2.1| ≤ w ∨ ‖p.1‖ ≤ 1 ∧ |p.2.1| = ε) ∧ p.2.2 = 0 := by
  have h0 : 0 < w - ε := sub_pos.2 hw
  have hw0 : 0 < w := hε.trans hw
  -- the motion fades out with the last coordinate
  let l : ℝ → ℝ := fun s => max 0 (1 - |s| / η)
  have hl0 : ∀ s, 0 ≤ l s := fun s => le_max_left _ _
  have hl1 : ∀ s, l s ≤ 1 := fun s => max_le zero_le_one (by
    have : 0 ≤ |s| / η := by positivity
    linarith)
  have hl : ∀ s, l s ≠ 0 → |s| < η := fun s hs => by
    by_contra hn
    exact hs (max_eq_left (by
      have := (one_le_div hη).2 (not_lt.1 hn)
      linarith))
  have hl' : l 0 = 1 := by simp [l]
  have hlc : Continuous l := by fun_prop
  -- the bend
  let d : ℝ × ℝ → ℝ := fun v => -(tent 0 ε w |v.1| * l v.2 / 2)
  have hd0 : ∀ v, -(1 / 2) ≤ d v ∧ d v ≤ 0 := fun v => by
    have h1 := tent_nonneg 0 ε w |v.1|
    have h2 := tent_le_one hε hw |v.1|
    have h3 := mul_le_one₀ h2 (hl0 v.2) (hl1 v.2)
    have h4 := mul_nonneg h1 (hl0 v.2)
    constructor <;> simp only [d] <;> linarith
  have hdc : Continuous d := by
    have h1 : Continuous fun v : ℝ × ℝ => tent 0 ε w |v.1| := by
      unfold tent
      fun_prop
    have h2 : Continuous fun v : ℝ × ℝ => l v.2 := hlc.comp continuous_snd
    fun_prop
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ := exists_push (a := fun _ : ℝ × ℝ => 1 / 4) (b := fun _ => 1)
    (c := fun _ => 1 + η) (d := d) continuous_const continuous_const continuous_const hdc
    (fun _ => by norm_num) (fun _ => by linarith) (fun v => by linarith [(hd0 v).1])
    (fun v => by linarith [(hd0 v).2])
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_radialPush (E := ℝ × ℝ) Q hQ1 (a := 1 / 4) (by norm_num)
    fun p hp => hQ4 p (.inr (.inl hp))
  -- the straightening
  let f : (ℝ × ℝ) × ℝ → ℝ := fun τ =>
    (max ε (w - 2 * (1 - min ‖τ.1‖ 1) * (w - ε)) - w) * l τ.2
  have hf0 : ∀ τ, ε - w ≤ f τ ∧ f τ ≤ 0 := fun τ => by
    have h1 : ε ≤ max ε (w - 2 * (1 - min ‖τ.1‖ 1) * (w - ε)) := le_max_left _ _
    have h2 : max ε (w - 2 * (1 - min ‖τ.1‖ 1) * (w - ε)) ≤ w := max_le hw.le (by
      have := mul_nonneg (sub_nonneg.2 (min_le_right ‖τ.1‖ 1)) h0.le
      linarith)
    have h3 := hl0 τ.2
    have h4 := hl1 τ.2
    constructor <;> simp only [f] <;> nlinarith
  have hfc : Continuous f := by
    have h2 : Continuous fun τ : (ℝ × ℝ) × ℝ => l τ.2 := hlc.comp continuous_snd
    fun_prop
  obtain ⟨P, hP1, hP2, -, hP4⟩ := exists_oddPush (ε := w) (η := w + η) (d := f) hfc hw0
    (by linarith) (fun τ => by linarith [(hf0 τ).1]) (fun τ => by linarith [(hf0 τ).2])
  let A : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ × ℝ :=
    ((Homeomorph.prodComm _ _).trans R).trans (Homeomorph.prodComm _ _)
  let B : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ × ℝ := (widthLast.trans P).trans widthLast.symm
  have hA2 : ∀ p, (A p).2 = p.2 := fun p => hR1 (p.2, p.1)
  have hA1 : ∀ p, ‖(A p).1‖ = (Q (p.2, ‖p.1‖)).2 := fun p => hR2 (p.2, p.1)
  have hA : ∀ p, d p.2 = 0 ∨ 1 + η ≤ ‖p.1‖ → A p = p := fun p hp => by
    have := hR3 (p.2, p.1) (hQ4 _ (hp.imp id .inr))
    exact congrArg Prod.swap this
  have hB1 : ∀ p, (B p).1 = p.1 ∧ (B p).2.2 = p.2.2 := fun p =>
    ⟨(congrArg Prod.fst (hP1 (widthLast p)) :), (congrArg Prod.snd (hP1 (widthLast p)) :)⟩
  have hB2 : ∀ p, |(B p).2.1| = w + f (p.1, p.2.2) ↔ |p.2.1| = w := fun p => hP2 (widthLast p)
  have hB : ∀ p, f (p.1, p.2.2) = 0 ∨ w + η ≤ |p.2.1| → B p = p := fun p hp =>
    congrArg widthLast.symm (hP4 (widthLast p) hp)
  have hfz : ∀ p : (ℝ × ℝ) × ℝ × ℝ, 1 ≤ ‖p.1‖ → f (p.1, p.2.2) = 0 := fun p hp => by
    simp only [f, min_eq_right hp, sub_self, mul_zero, zero_mul, sub_zero, max_eq_right hw.le]
  have hdz : ∀ v : ℝ × ℝ, w ≤ |v.1| → d v = 0 := fun v hv => by
    simp only [d, tent_eq_zero hε hw (.inr hv), zero_mul, zero_div, neg_zero]
  have hBs : ∀ p, f (p.1, p.2.2) = 0 ∨ w + η ≤ |p.2.1| → B.symm p = p := fun p hp =>
    B.symm_apply_eq.2 (hB p hp).symm
  refine ⟨A.trans B.symm, fun p hp => ?_, fun p h1 h2 => ?_, fun p => ?_⟩
  · by_cases h1 : A p = p
    · have h2 : ¬ (f (p.1, p.2.2) = 0 ∨ w + η ≤ |p.2.1|) := fun h => hp (by
        rw [Homeomorph.trans_apply, h1, hBs p h])
      rw [not_or, not_le] at h2
      refine ⟨?_, h2.2, hl _ fun h => h2.1 (by simp only [f, h, mul_zero])⟩
      by_contra hn
      exact h2.1 (hfz p (by linarith))
    · have h2 : ¬ (d p.2 = 0 ∨ 1 + η ≤ ‖p.1‖) := fun h => h1 (hA p h)
      rw [not_or, not_le] at h2
      refine ⟨h2.2, ?_, hl _ fun h => h2.1 (by simp only [d, h, mul_zero, zero_div, neg_zero])⟩
      by_contra hn
      exact h2.1 (hdz _ (by linarith))
  · rw [Homeomorph.trans_apply, hA p (.inl (hdz _ h2)), hBs p (.inl (hfz p h1.ge))]
  · obtain ⟨r, hr⟩ : ∃ r, r = B.symm (A p) := ⟨_, rfl⟩
    have hr' : B r = A p := by rw [hr, B.apply_symm_apply]
    have e1 : r.1 = (A p).1 := by rw [← (hB1 r).1, hr']
    have e2 : r.2.2 = p.2.2 := by rw [← (hB1 r).2, hr', hA2]
    have e3 := hB2 r
    rw [hr', hA2, e1, e2] at e3
    rw [Homeomorph.trans_apply, ← hr, e1, e2, ← e3, ← and_assoc]
    refine and_congr_left fun h => ?_
    have e4 := hQ2 (p.2, ‖p.1‖)
    have e5 := hQ3 (p.2, ‖p.1‖)
    rw [← hA1] at e4 e5
    simp only [f, d, h, hl', mul_one, add_sub_cancel] at e4 e5 ⊢
    generalize ‖(A p).1‖ = ρ at *
    generalize ‖p.1‖ = r at *
    generalize |p.2.1| = t at *
    constructor
    · rintro ⟨h1, h2⟩
      rw [min_eq_left h1] at h2
      have h3 : ε ≤ t := h2 ▸ le_max_left _ _
      have h4 : w - 2 * (1 - ρ) * (w - ε) ≤ t := h2 ▸ le_max_right _ _
      have h5 : t ≤ w := h2 ▸ max_le hw.le (by
        have := mul_nonneg (sub_nonneg.2 h1) h0.le
        linarith)
      rw [tent_of_mem hε hw h3 h5] at e4 e5
      have h6 : (w - t) / (w - ε) ≤ 2 * (1 - ρ) := (div_le_iff₀ h0).2 (by linarith)
      rcases h3.eq_or_lt with h7 | h7
      · refine .inr ⟨?_, h7.symm⟩
        by_contra hn
        have h8 := e5.2 (by linarith)
        exact hn (e4.1 (by linarith)).le
      · refine .inl ⟨e4.1 ?_, h3, h5⟩
        have h8 : t = w - 2 * (1 - ρ) * (w - ε) := h2.trans (max_eq_right (by
          by_contra hn
          rw [max_eq_left (by linarith)] at h2
          exact h7.ne' h2))
        have h9 : (w - t) / (w - ε) = 2 * (1 - ρ) := (div_eq_iff h0.ne').2 (by linarith)
        linarith
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, rfl⟩)
      · rw [tent_of_mem hε hw h2 h3] at e4
        have h4 := e4.2 h1
        have h5 : 0 ≤ (w - t) / (w - ε) := div_nonneg (by linarith) h0.le
        have h6 : 2 * (1 - ρ) * (w - ε) = w - t := by
          rw [h4]
          field_simp
          ring
        have h7 : ρ ≤ 1 := by linarith
        rw [min_eq_left h7, h6, sub_sub_cancel, max_eq_right h2]
        exact ⟨h7, rfl⟩
      · rw [tent_self hε hw] at e4 e5
        have h2 : ρ ≤ 1 / 2 := by
          by_contra hn
          have h3 := e4.2 (h1.antisymm (e5.1 (by linarith)))
          linarith
        have h3 : ρ ≤ 1 := by linarith
        rw [min_eq_left h3, max_eq_left (by nlinarith)]
        exact ⟨h3, rfl⟩

/-- The compressed set in the coordinates. -/
theorem mem_compress_iff {M : Type*} [TopologicalSpace M] (F : Set M)
    (c : (ℝ × ℝ) × ℝ × ℝ ≃ₜ M) (ε : ℝ) (p : (ℝ × ℝ) × ℝ × ℝ) :
    c p ∈ compress F c ε ↔ c p ∈ F ∧ ¬ (‖p.1‖ = 1 ∧ |p.2.1| < ε ∧ p.2.2 = 0) ∨
      ‖p.1‖ ≤ 1 ∧ |p.2.1| = ε ∧ p.2.2 = 0 := by
  rw [compress, mem_union, mem_sdiff, rimStrip, parallelDiscs, c.injective.mem_set_image,
    c.injective.mem_set_image]
  rfl

/-- **The copies at the edges.**  If the set `F` meets a neighbourhood of the disc only in the band
`‖p.1‖ = 1`, `|p.2.1| ≤ w`, `p.2.2 = 0` and in what is attached to its edges, over the boundary of
the disc, then the compressions with the widths `ε` and `w` are the same up to a homeomorphism. -/
theorem exists_homeomorph_compress_edge {M : Type*} [TopologicalSpace M] {F : Set M}
    (c : (ℝ × ℝ) × ℝ × ℝ ≃ₜ M) {ε w η : ℝ} (hε : 0 < ε) (hw : ε < w) (hη : 0 < η)
    (h1 : ∀ p, ‖p.1‖ < 1 + η → |p.2.1| < w + η → |p.2.2| < η → c p ∈ F →
      ‖p.1‖ = 1 ∧ (|p.2.1| < w → p.2.2 = 0))
    (h2 : ∀ p, ‖p.1‖ = 1 → |p.2.1| ≤ w → p.2.2 = 0 → c p ∈ F) :
    ∃ H : M ≃ₜ M, H '' compress F c ε = compress F c w ∧
      ∀ p, H (c p) ≠ c p → ‖p.1‖ < 1 + η ∧ |p.2.1| < w + η ∧ |p.2.2| < η := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_edgePush hε hw hη
  have key : ∀ p, c p ∈ compress F c ε ↔ c (g p) ∈ compress F c w := fun p => by
    rw [mem_compress_iff, mem_compress_iff, hg3]
    constructor
    · rintro (⟨h3, h4⟩ | ⟨h3, h4, h5⟩)
      · by_cases hp : ‖p.1‖ = 1 ∧ |p.2.1| < w ∧ p.2.2 = 0
        · refine .inr ⟨.inl ⟨hp.1, ?_, hp.2.1.le⟩, hp.2.2⟩
          by_contra hn
          exact h4 ⟨hp.1, not_le.1 hn, hp.2.2⟩
        · have hgp : g p = p := by
            by_contra hn
            obtain ⟨a1, a2, a3⟩ := hg1 p hn
            obtain ⟨b1, b2⟩ := h1 p a1 a2 a3 h3
            rcases lt_or_ge |p.2.1| w with h | h
            exacts [hp ⟨b1, h, b2 h⟩, hn (hg2 p b1 h)]
          rw [hgp]
          exact .inl ⟨h3, hp⟩
      · exact .inr ⟨.inr ⟨h3, h4⟩, h5⟩
    · rintro (⟨h3, h4⟩ | ⟨⟨h3, h4, h5⟩ | ⟨h3, h4⟩, h6⟩)
      · have hgp : g (g p) = g p := by
          by_contra hn
          obtain ⟨a1, a2, a3⟩ := hg1 _ hn
          obtain ⟨b1, b2⟩ := h1 _ a1 a2 a3 h3
          rcases lt_or_ge |(g p).2.1| w with h | h
          exacts [h4 ⟨b1, h, b2 h⟩, hn (hg2 _ b1 h)]
        rw [g.injective hgp] at h3 h4
        exact .inl ⟨h3, fun h => h4 ⟨h.1, h.2.1.trans hw, h.2.2⟩⟩
      · exact .inl ⟨h2 p h3 h5 h6, fun h => h.2.1.not_ge h4⟩
      · exact .inr ⟨h3, h4, h6⟩
  refine ⟨(c.symm.trans g).trans c, ?_, fun p hp => hg1 p fun h => hp ?_⟩
  · ext y
    obtain ⟨q, rfl⟩ := c.surjective y
    obtain ⟨p, rfl⟩ := g.surjective q
    rw [← key]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨p', rfl⟩ := c.surjective x
      have h' : c (g (c.symm (c p'))) = c (g p) := h
      rw [c.symm_apply_apply] at h'
      rwa [← g.injective (c.injective h')]
    · exact fun h => ⟨c p, h, congrArg (fun x => c (g x)) (c.symm_apply_apply p)⟩
  · show c (g (c.symm (c p))) = c p
    rw [c.symm_apply_apply, h]

end FurtherProofs.HaydenSundberg
