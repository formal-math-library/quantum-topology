/-
Values along a segment of cocore positions, given the crossing of one fold.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Box
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Separated
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Transport

/-!
# Values at the two ends of a segment of cocores

In general position over a segment, with separated folds, a filling is transverse to all discs
over the segment but finitely many, each met non-transversely in one fold.  Between them values
are transported, and at a fold they are carried across its box by the crossing of one fold.

## Main results

* `Lasagna.exists_diffeomorph_apply_zero`: diffeomorphisms of the plane moving `0` in the disc.
* `Lasagna.HandleChart.HasValue.across_segment`: values at the ends of a segment with balls off it.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- A diffeomorphism of the plane which fixes the points outside the open unit disc and carries
`0` to a given point of the disc. -/
theorem exists_diffeomorph_apply_zero {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ w, 1 ≤ ‖w‖ → φ w = w) ∧ φ 0 = c := by
  obtain ⟨B, γ, hB, -, hγ1, hγ⟩ := exists_planeMove (a := 0) (b := c) (by simp) hc
  obtain ⟨B', hB', hinv⟩ := hB.exists_inverse
  refine ⟨⟨⟨B 1, B' 1, fun w => (hinv 1 w).1, fun w => (hinv 1 w).2⟩,
    contMDiff_iff_contDiff.2 (hB.contDiff 1), contMDiff_iff_contDiff.2 (hB'.contDiff 1)⟩,
    fun w hw => hB.eq_of_notMem 1 fun h => not_lt.2 hw (mem_ball_zero_iff.1 h), ?_⟩
  show B 1 0 = c
  have h := (hγ 1).2.self_of_nhds
  rw [hγ1] at h
  simpa using h

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}

namespace HandleChart

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
  {F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m} {a b : ℂ}
  {A : Theory.{v} R N} {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)}
  {x : ⨁ α : Fin m → ℤ, CabledHomology A T α}
  {P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w}
  {hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w}

omit [Fintype ι] [LinearOrder ι] [T2Space W] in
/-- Transversality to moved cocores, when one cocore is moved further. -/
theorem isTransverse_shift_of_update {B : ι → Set W}
    {Q : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)}
    (h : (H.shift P hP).IsTransverse B Q) (hne : ∀ j ≠ i, P' j 0 = P j 0)
    (hb : H.TransverseAt i (P' i 0) Q) (hB : ∀ l z, ‖z‖ < 1 → H i (P' i 0, z) ∉ B l) :
    (H.shift P' hP').IsTransverse B Q := by
  obtain ⟨h1, h2⟩ := (isTransverse_shift_iff H P hP).1 h
  refine (isTransverse_shift_iff H P' hP').2 ⟨fun l j z hz => ?_, fun j => ?_⟩ <;>
    by_cases hj : j = i
  · subst hj; exact hB l z hz
  · rw [hne j hj]; exact h1 l j z hz
  · subst hj; exact hb
  · rw [hne j hj]; exact h2 j

/-- **Values at the two ends of a segment.**  Suppose values are carried across the box of one
fold, between the positions of two heights on the two sides of the tip.  If the balls of a
filling miss the discs over a segment in one handle and its surface is transverse to that at the
second end, a value for cocores at the first end is one for cocores at the second. -/
theorem HasValue.across_segment (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {c₀ c₁ r₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : c₀ < 13 / 5) (hc₁ : 13 / 5 < c₁) (hc₀r : |c₀| ≤ r₀)
    (hc₁r : |c₁| ≤ r₀)
    (hneck : ∀ (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (pos : ℝ → ℂ) (R' : ℝ)
      (K : FoldModel.Space → ℂ × ℂ) (P₀ P₁ : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
      (hP₀ : ∀ j w, 1 ≤ ‖w‖ → P₀ j w = w) (hP₁ : ∀ j w, 1 ≤ ‖w‖ → P₁ j w = w),
      H.IsFoldBox i F pos r₀ R' K → r₀ < R' → P₀ i 0 = pos c₀ → P₁ i 0 = pos c₁ →
      (∀ j ≠ i, P₁ j 0 = P₀ j 0) →
      (H.shift P₀ hP₀).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      (H.shift P₁ hP₁).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      ∀ x, (H.shift P₀ hP₀).HasValue A F d v x ↔ (H.shift P₁ hP₁).HasValue A F d v x)
    (hi : P i 0 = a) (hi' : P' i 0 = b) (hne : ∀ j ≠ i, P' j 0 = P j 0)
    (hball : ∀ j, ∀ y ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i y ∉ (F.ball j).image)
    (hb : H.TransverseAt i b F.surface.frames)
    (h : (H.shift P hP).HasValue A F d v x) : (H.shift P' hP').HasValue A F d v x := by
  classical
  have ha1 : ‖a‖ < 1 := hi ▸ norm_apply_lt_one (P i) (hP i) (by simp)
  have hb1 : ‖b‖ < 1 := hi' ▸ norm_apply_lt_one (P' i) (hP' i) (by simp)
  have hFP : (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames := by
    obtain ⟨k, r, D, G, hFG, -⟩ := h
    exact hFG.isTransverse.1
  have ha : H.TransverseAt i a F.surface.frames := hi ▸ ((isTransverse_shift_iff H P hP).1 hFP).2 i
  rcases eq_or_ne a b with hab | hab
  · refine h.transport hg hi hi' hne (fun w hw => ?_) hball
    rw [hab, segment_same] at hw
    rw [mem_singleton_iff.1 hw]
    exact hb
  -- general position with separated folds
  obtain ⟨F₁, hball₁, ha₁, hb₁, hiso₁, hgen₁⟩ := exists_generic hg hab ha1 hb1 hball ha hb
  have himg₁ : ∀ j, (F₁.ball j).image = (F.ball j).image := fun j =>
    image_congr fun p hp => hball₁ j hp
  have hball₁' : ∀ j, ∀ y ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i y ∉ (F₁.ball j).image :=
    fun j y hy => himg₁ j ▸ hball j y hy
  obtain ⟨F₂, hball₂, ha₂, hb₂, hiso₂, hgen₂, hsep⟩ :=
    exists_separated hg hab ha1 hb1 hball₁' ha₁ hb₁ hgen₁
  have himg₂ : ∀ j, (F₂.ball j).image = (F₁.ball j).image := fun j =>
    image_congr fun p hp => hball₂ j hp
  have hball₂' : ∀ j, ∀ y ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i y ∉ (F₂.ball j).image :=
    fun j y hy => himg₂ j ▸ hball₁' j y hy
  have hFP' : (H.shift P' hP').IsTransverse (fun j => (F.ball j).image) F.surface.frames :=
    isTransverse_shift_of_update hFP hne (hi' ▸ hb) fun l z hz => hball l _
      ⟨hi' ▸ right_mem_segment ℝ a b, mem_ball_zero_iff.2 hz⟩
  have hend : ∀ (Q : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hQ : ∀ j w, 1 ≤ ‖w‖ → Q j w = w),
      Q i 0 = a ∨ Q i 0 = b →
      (H.shift Q hQ).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      (H.shift Q hQ).TransverseIsotopic F F₂ := fun Q hQ hQi hT => by
    have h1 := hiso₁ Q hQ hQi hT
    exact h1.trans (hiso₂ Q hQ hQi h1.isTransverse.2)
  suffices key : (H.shift P' hP').HasValue A F₂ d v x from
    key.of_transverseIsotopic (hend P' hP' (Or.inr hi') hFP')
  have hF₂P := hend P hP (Or.inl hi) hFP
  have h₂ : (H.shift P hP).HasValue A F₂ d v x := h.of_transverseIsotopic hF₂P.symm
  -- positions on the segment
  let γ : ℝ → ℂ := fun t => a + (t : ℂ) * (b - a)
  have hγseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := fun t ht => by
    rw [segment_eq_image']
    exact ⟨t, ht, by simp [γ, Complex.real_smul]⟩
  have hγinj : Injective γ := fun s t e => by
    have := mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel e)
    exact_mod_cast this
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = b := by simp [γ]
  have hsub : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      segment ℝ (γ s) (γ t) ⊆ segment ℝ a b := fun hs ht =>
    (convex_segment a b).segment_subset (hγseg _ hs) (hγseg _ ht)
  have hsub' : ∀ {s t : ℝ}, s ≤ t → ∀ y ∈ segment ℝ (γ s) (γ t), ∃ u ∈ Icc s t, y = γ u := by
    intro s t hst y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    refine ⟨s + θ * (t - s), ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩, ?_⟩
    simp [γ, Complex.real_smul]
    ring
  set Bad : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ¬H.TransverseAt i (γ t) F₂.surface.frames}
  have hBad : Bad.Finite := ((finite_not_transverseAt hg hab ha1 hb1 hgen₂).preimage
    hγinj.injOn).subset fun t ht => ⟨hγseg t ht.1, ht.2⟩
  have hgood : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Bad → H.TransverseAt i (γ t) F₂.surface.frames :=
    fun t ht h => by_contra fun hn => h ⟨ht, hn⟩
  -- charts with the cocore at a position of the segment
  have hex : ∀ t : ℝ, ∃ φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ w, 1 ≤ ‖w‖ → φ w = w) ∧ (t ∈ Icc (0 : ℝ) 1 → φ 0 = γ t) := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨φ, h1, h2⟩ := exists_diffeomorph_apply_zero (c := γ t) (mem_ball_zero_iff.1
        ((convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 ha1)
          (mem_ball_zero_iff.2 hb1) (hγseg t ht)))
      exact ⟨φ, h1, fun _ => h2⟩
    · exact ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, fun h => absurd h ht⟩
  choose φ hφfix hφ0 using hex
  let Q : ℝ → Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := fun t => Function.update P i (φ t)
  have hQ : ∀ t j w, 1 ≤ ‖w‖ → Q t j w = w := fun t j w hw => by
    by_cases hj : j = i
    · subst hj; simpa [Q] using hφfix t w hw
    · simpa [Q, hj] using hP j w hw
  have hQi : ∀ t ∈ Icc (0 : ℝ) 1, Q t i 0 = γ t := fun t ht => by simpa [Q] using hφ0 t ht
  have hQne : ∀ t, ∀ j ≠ i, Q t j 0 = P j 0 := fun t j hj => by simp [Q, hj]
  let V : ℝ → Prop := fun t => (H.shift (Q t) (hQ t)).HasValue A F₂ d v x
  have htransverse : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Bad →
      (H.shift (Q t) (hQ t)).IsTransverse (fun j => (F₂.ball j).image) F₂.surface.frames :=
    fun t ht htB => isTransverse_shift_of_update hF₂P.isTransverse.2 (hQne t)
      (by rw [hQi t ht]; exact hgood t ht htB)
      fun l z hz => by rw [hQi t ht]; exact hball₂' l _ ⟨hγseg t ht, mem_ball_zero_iff.2 hz⟩
  have hmove : ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      (∀ u ∈ Icc s t, u ∉ Bad) → (V s ↔ V t) := by
    intro s t hs ht hst hno
    have htr : ∀ y ∈ segment ℝ (γ s) (γ t), H.TransverseAt i y F₂.surface.frames := fun y hy => by
      obtain ⟨u, hu, rfl⟩ := hsub' hst y hy
      exact hgood u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ (hno u hu)
    refine ⟨fun hV => hV.transport hg (hQi s hs) (hQi t ht) (fun j hj => ?_) htr
      (fun j y hy => hball₂' j y ⟨hsub hs ht hy.1, hy.2⟩),
      fun hV => hV.transport hg (hQi t ht) (hQi s hs) (fun j hj => ?_)
        (fun y hy => htr y (segment_symm ℝ (γ t) (γ s) ▸ hy))
        (fun j y hy => hball₂' j y ⟨hsub ht hs hy.1, hy.2⟩)⟩ <;>
      rw [hQne _ j hj, hQne _ j hj]
  -- the induction over the folds
  suffices hind : ∀ n s, s ∈ Icc (0 : ℝ) 1 → s ∉ Bad →
      (hBad.toFinset.filter (s < ·)).card = n → V s → V 1 by
    have h0 : (0 : ℝ) ∉ Bad := fun hh => hh.2 (by rw [hγ0]; exact ha₂)
    have hV0 : V 0 := h₂.transport hg hi (by rw [hQi 0 (left_mem_Icc.2 zero_le_one), hγ0])
      (hQne 0) (fun w hw => by rw [segment_same] at hw; rw [mem_singleton_iff.1 hw]; exact ha₂)
      fun j y hy => hball₂' j y ⟨by
        have := hy.1; rw [segment_same] at this
        rw [mem_singleton_iff.1 this]; exact left_mem_segment ℝ a b, hy.2⟩
    have hV1 := hind _ 0 (left_mem_Icc.2 zero_le_one) h0 rfl hV0
    exact hV1.transport hg (by rw [hQi 1 (right_mem_Icc.2 zero_le_one), hγ1]) hi'
      (fun j hj => by rw [hne j hj, hQne 1 j hj])
      (fun w hw => by rw [segment_same] at hw; rw [mem_singleton_iff.1 hw]; exact hb₂)
      fun j y hy => hball₂' j y ⟨by
        have := hy.1; rw [segment_same] at this
        rw [mem_singleton_iff.1 this]; exact right_mem_segment ℝ a b, hy.2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hsB hn hV
    set Bs := hBad.toFinset.filter (s < ·) with hBs
    rcases Bs.eq_empty_or_nonempty with he | hne'
    · refine (hmove s 1 hs (right_mem_Icc.2 zero_le_one) hs.2 fun u hu huB => ?_).1 hV
      rcases eq_or_lt_of_le hu.1 with e | e
      · exact hsB (e ▸ huB)
      · exact Finset.eq_empty_iff_forall_notMem.1 he u
          (Finset.mem_filter.2 ⟨hBad.mem_toFinset.2 huB, e⟩)
    -- the first fold
    obtain ⟨t₀, ht₀mem, ht₀min⟩ : ∃ t₀ ∈ Bs, ∀ y ∈ Bs, t₀ ≤ y :=
      ⟨Bs.min' hne', Bs.min'_mem hne', fun y hy => Bs.min'_le y hy⟩
    obtain ⟨ht₀B', hst₀⟩ := Finset.mem_filter.1 ht₀mem
    obtain ⟨ht₀, ht₀n⟩ := hBad.mem_toFinset.1 ht₀B'
    have ht₀1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun e => ht₀n (by rw [e, hγ1]; exact hb₂)
    have ht₀' : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt hst₀, ht₀1⟩
    obtain ⟨δ, hδ, hδB⟩ : ∃ δ > (0 : ℝ), (∀ u ∈ Bad, u ≠ t₀ → δ < |u - t₀|) ∧ δ < t₀ - s := by
      have h1 : ∀ u ∈ hBad.toFinset, ∀ᶠ δ in 𝓝[>] (0 : ℝ), u ≠ t₀ → δ < |u - t₀| := fun u _ => by
        by_cases e : u = t₀
        · exact Eventually.of_forall fun δ h => absurd e h
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 e)))]
            with δ hδ _ using hδ
      have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < t₀ - s :=
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hst₀))
      obtain ⟨δ, h0, h1, h2⟩ :=
        (h0.and (((Finset.finite_toSet _).eventually_all.2 h1).and h2)).exists
      exact ⟨δ, h0, fun u hu => h1 u (hBad.mem_toFinset.2 hu), h2⟩
    simp only [transverseAt_iff_transversePoint, not_forall] at ht₀n
    obtain ⟨z₀, hz₀, hz₀n⟩ := ht₀n
    obtain ⟨F₃, K, α, R', hrR, hα, hball₃, -, hfr₃, hiso₃, hsmall, hbox⟩ :=
      exists_foldBox hg hab ha1 hb1 hball₂' hgen₂ ht₀' hz₀ hz₀n
        (fun z hz hzne => by_contra fun hn => hzne
          (hsep (γ t₀) (hγseg t₀ ht₀) z z₀ hz hz₀ hn hz₀n))
        hr₀ hδ
    let τ : ℝ → ℝ := fun c => t₀ + α * (c - 13 / 5)
    have hτ : ∀ c, |c| ≤ r₀ → c ≠ 13 / 5 → τ c ∈ Icc (0 : ℝ) 1 ∧ τ c ∉ Bad ∧
        |τ c - t₀| ≤ δ := fun c hc hc' => by
      obtain ⟨h1, h2⟩ := hsmall c (hc.trans hrR.le)
      have e : τ c - t₀ = α * (c - 13 / 5) := by simp [τ]
      refine ⟨h2, fun hB => ?_, e ▸ h1⟩
      have := hδB.1 _ hB fun h0 => by
        rw [h0, sub_self] at e
        exact mul_ne_zero hα (sub_ne_zero.2 hc') e.symm
      rw [e] at this
      exact absurd h1 (not_le.2 this)
    obtain ⟨hl, hlB, hld⟩ := hτ c₀ hc₀r hc₀.ne
    obtain ⟨hh, hhB, hhd⟩ := hτ c₁ hc₁r hc₁.ne'
    have himg₃ : ∀ j, (F₃.ball j).image = (F₂.ball j).image := fun j =>
      image_congr fun p hp => hball₃ j hp
    have hT : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Bad →
        (H.shift (Q t) (hQ t)).IsTransverse (fun j => (F₃.ball j).image) F₃.surface.frames ∧
        (V t ↔ (H.shift (Q t) (hQ t)).HasValue A F₃ d v x) := fun t ht htB => by
      have h := hiso₃ (Q t) (hQ t) (htransverse t ht htB)
      exact ⟨h.isTransverse.2,
        fun hv => hv.of_transverseIsotopic h.symm, fun hv => hv.of_transverseIsotopic h⟩
    have hcross : V (τ c₀) ↔ V (τ c₁) := by
      rw [(hT _ hl hlB).2, (hT _ hh hhB).2]
      exact hneck F₃ _ R' K _ _ (hQ _) (hQ _) hbox hrR (hQi _ hl) (hQi _ hh)
        (fun j hj => by rw [hQne _ j hj, hQne _ j hj]) (hT _ hl hlB).1 (hT _ hh hhB).1 x
    -- before and after the fold
    have hstep : ∀ t u, |t - t₀| ≤ δ → t ∈ Icc (0 : ℝ) 1 → t < t₀ → u ∈ Icc (0 : ℝ) 1 →
        u ∉ Bad → t₀ < u → (V t → V u) → V 1 := by
      intro t u htd ht htt hu huB hut htu
      obtain ⟨h1, -⟩ := abs_le.1 htd
      have hst : s ≤ t := by linarith [hδB.2]
      have hVt : V t := (hmove s t hs ht hst fun y hy hyB => by
        rcases eq_or_lt_of_le hy.1 with e | e
        · exact hsB (e ▸ hyB)
        · have := ht₀min y (Finset.mem_filter.2 ⟨hBad.mem_toFinset.2 hyB, e⟩)
          exact absurd (this.trans hy.2) (not_le.2 htt)).1 hV
      refine ih _ ?_ u hu huB rfl (htu hVt)
      rw [← hn]
      refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
        exact Finset.mem_filter.2 ⟨h1, (hst₀.trans hut).trans h2⟩
      · exact lt_asymm hut (Finset.mem_filter.1 (hsub ht₀mem)).2
    rcases hα.lt_or_gt with hneg | hpos
    · exact hstep (τ c₁) (τ c₀) hhd hh
        (by simp only [τ]; nlinarith) hl hlB (by simp only [τ]; nlinarith) hcross.2
    · exact hstep (τ c₀) (τ c₁) hld hl
        (by simp only [τ]; nlinarith) hh hhB (by simp only [τ]; nlinarith) hcross.1

end HandleChart

end Lasagna

end
