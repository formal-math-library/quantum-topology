/-
Flat pictures of lollipops turned upside down.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.TrackPictures
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorDrawings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PetalCurves
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Pictures turned upside down

A decreasing change of the levels of the strip turns the tracks of flat pictures upside down.  So
the lollipops round a hole, which are drawn upside down over the hole of a cut cylinder, have flat
pictures there.

## Main results

* `FurtherTheorems.GraphLikeBasis.isPictureTrack_turned`: tracks turned upside down.
* `FurtherTheorems.GraphLikeBasis.exists_lowerPicture`: pictures of the lower lollipops.
* `FurtherTheorems.GraphLikeBasis.exists_upperPicture`: pictures of the upper lollipops.
-/

noncomputable section

open Function GilmerMasbaum Set
open Canon.BHMVPlanar (mirror netHeight petalStrand)
open scoped ContDiff Topology

namespace FurtherTheorems.GraphLikeBasis

/-- A decreasing change of the levels which turns the drawings upside down. -/
theorem exists_turnedLevels : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ y, deriv μ y < 0) ∧
    (∀ y ∈ Icc (-2 : ℝ) 9, μ y = 7 - y) ∧ ∀ y, 21 ≤ |y| → μ y = -y := by
  obtain ⟨h₁, s₁, d₁, l₁, r₁⟩ := RibbonGraphB.exists_smooth_increasing_glue (f := id)
    (g := fun y : ℝ => y - 7) contDiff_id (contDiff_id.sub contDiff_const) (by simp)
    (fun t => by simp) (a := -21) (b := -2) (by norm_num) (by norm_num)
  obtain ⟨h₂, s₂, d₂, l₂, r₂⟩ := RibbonGraphB.exists_smooth_increasing_glue s₁ contDiff_id d₁
    (g := id) (by simp) (a := 9) (b := 21) (by norm_num) (by rw [r₁ 9 (by norm_num)]; norm_num)
  refine ⟨fun y => -h₂ y, s₂.neg, fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [deriv.fun_neg]
    exact neg_neg_of_pos (d₂ y)
  · dsimp only
    rw [l₂ y hy.2, r₁ y hy.1, neg_sub]
  · dsimp only
    rcases le_abs.1 hy with h | h
    · rw [r₂ y h, id]
    · rw [l₂ y (by linarith), l₁ y (by linarith), id]

/-- The lines of strands turned upside down. -/
theorem image_strandLines_of_strictAnti {μ : ℝ → ℝ} (hc : Continuous μ) (hμ : StrictAnti μ)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Prod.map id μ '' strandLines n (Icc a b) = strandLines n (Icc (μ b) (μ a)) := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hr⟩, rfl⟩
    exact ⟨⟨hμ.antitone hw.2, hμ.antitone hw.1⟩, hr⟩
  · rintro ⟨hz, hr⟩
    obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hab hc.continuousOn hz
    exact ⟨(z.1, y), ⟨hy, hr⟩, Prod.ext rfl hyz⟩

/-- **Tracks turned upside down.** -/
theorem isPictureTrack_turned {m n : ℕ} {S : Set (ℝ × ℝ)} {ι : Type} {succ : Equiv.Perm ι}
    {γ : ι → ℝ → ℝ × ℝ} (h : IsPictureTrack m n S succ γ) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hμ' : ∀ y, deriv μ y < 0) (hμe : ∀ y, 21 ≤ |y| → μ y = -y) :
    IsPictureTrack n m (Prod.map id μ '' S) succ fun q t => Prod.map id μ (γ q t) := by
  have hanti : StrictAnti μ := strictAnti_of_deriv_neg hμ'
  have hinj : Injective (Prod.map id μ : ℝ × ℝ → ℝ × ℝ) := injective_id.prodMap hanti.injective
  have h24 : μ 24 = -24 := hμe _ (by norm_num)
  have h24' : μ (-24) = 24 := (hμe _ (by norm_num)).trans (neg_neg _)
  have h21 : μ 21 = -21 := hμe _ (by norm_num)
  have h21' : μ (-21) = 21 := (hμe _ (by norm_num)).trans (neg_neg _)
  have hl : ∀ {a b : ℝ}, μ a = b → ∀ y, (b ≤ μ y ↔ y ≤ a) ∧ (μ y ≤ b ↔ a ≤ y) := fun e y =>
    e ▸ ⟨hanti.le_iff_ge, hanti.le_iff_ge⟩
  have hedge : ∀ y, |μ y| = 24 ↔ |y| = 24 := fun y => by
    rw [abs_eq (by norm_num), abs_eq (by norm_num), or_comm]
    exact or_congr (h24 ▸ hanti.injective.eq_iff) ⟨fun e => hanti.injective (e.trans h24'.symm),
      fun e => e ▸ h24'⟩
  exact {
    smooth := fun q => (h.smooth q).fst.prodMk (hμ.comp_contDiffOn (h.smooth q).snd)
    next := fun q t ht => congrArg _ (h.next q t ht)
    immersed := fun q t ht => by
      have hd : HasDerivAt (γ q) (deriv (γ q) t) t :=
        (((h.smooth q).contDiffAt (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
          ).differentiableAt (by simp)).hasDerivAt
      have hd' : HasDerivAt (fun t => Prod.map id μ (γ q t))
          ((deriv (γ q) t).1, deriv μ (γ q t).2 * (deriv (γ q) t).2) t :=
        hd.fst.prodMk ((hμ.differentiable (by simp) _).hasDerivAt.comp t hd.snd)
      rw [hd'.deriv]
      intro h0
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h0
      exact h.immersed q t ht (Prod.ext e1 ((mul_eq_zero.1 e2).resolve_left (hμ' _).ne))
    injective := fun q q' s hs t ht e => h.injective q q' s hs t ht (hinj e)
    inter_eq := by
      rw [← h.inter_eq]
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 hz
        exact ⟨γ q t, ⟨mem_iUnion.2 ⟨q, t, ht, rfl⟩, ((hl h24' _).2.1 hz'.2),
          ((hl h24 _).1.1 hz'.1)⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 hw
        exact ⟨mem_iUnion.2 ⟨q, t, ht, rfl⟩, ((hl h24 _).1.2 hw'.2), ((hl h24' _).2.2 hw'.1)⟩
    over_interval := by
      rintro _ ⟨w, hw, rfl⟩
      exact h.over_interval w hw
    below := by
      rw [← image_inter_preimage, ← h24, ← h21,
        ← image_strandLines_of_strictAnti hμ.continuous hanti (by norm_num), ← h.above]
      exact congrArg (fun A => _ '' (S ∩ A)) (ext fun z => hanti.le_iff_ge)
    above := by
      rw [← image_inter_preimage, ← h24', ← h21',
        ← image_strandLines_of_strictAnti hμ.continuous hanti (by norm_num), ← h.below]
      exact congrArg (fun A => _ '' (S ∩ A)) (ext fun z => hanti.le_iff_ge)
    crossing := fun q t ht h1 => by
      have h1 := (hedge _).1 h1
      obtain ⟨h0, k, hk, he⟩ := h.crossing q t ht h1
      refine ⟨h0, -k, neg_ne_zero.2 hk, ?_⟩
      have hk3 : ∀ᶠ t' in 𝓝 t, |k * (t' - t)| < 3 := by
        have hc : Continuous fun t' => |k * (t' - t)| := by fun_prop
        exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
      filter_upwards [he, hk3] with t' e1 e2
      have h2 : 21 ≤ |(γ q t).2 + k * (t' - t)| := by
        have := abs_sub_abs_le_abs_add (γ q t).2 (k * (t' - t))
        linarith
      rw [e1]
      refine Prod.ext rfl ?_
      show μ ((γ q t).2 + k * (t' - t)) = μ (γ q t).2 + -k * (t' - t)
      rw [hμe _ h2, hμe _ (by linarith)]
      ring
    once := fun q s hs t ht h1 h2 => h.once q s hs t ht ((hedge _).1 h1) ((hedge _).1 h2) }

/-- The petal and the tangle at its legs are turned upside down about the level `7 / 2`. -/
theorem image_turned_eq {μ : ℝ → ℝ} (hμ : ∀ y ∈ Icc (-2 : ℝ) 9, μ y = 7 - y) {A : Set (ℝ × ℝ)}
    (hA : ∀ z ∈ A, z.2 ∈ Icc (-2 : ℝ) 9) : Prod.map id μ '' A = mirror (netHeight 1) '' A :=
  image_congr fun z hz => Prod.ext rfl ((hμ _ (hA z hz)).trans (by norm_num [mirror, netHeight]))

/-- **The picture of a lower lollipop.** -/
theorem exists_lowerPicture {e m : ℕ} {T : Set (ℝ × ℝ)} (hT₀ : ∀ z ∈ T, -2 ≤ z.2)
    (hT : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack m 0 (lowerSet e m T) succ γ)
    (hT' : ∀ z ∈ lowerSet e m T, z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture 0 m (stripLines 0 m (lowerDrawing e T)) b a ∧
      Skein.bandSet b ∪ Skein.arcSet a ⊆
        {z | 11 / 2 < z.2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + (z.2 - 7) ^ 2} := by
  obtain ⟨μ, hμ, hμ', hmid, hedge⟩ := exists_turnedLevels
  obtain ⟨ι, _, succ, γ, hγ⟩ := hT
  have hanti : StrictAnti μ := strictAnti_of_deriv_neg hμ'
  have h2 : μ (-2) = 9 := (hmid _ (by norm_num)).trans (by norm_num)
  have h24 : μ (-24) = 24 := (hedge _ (by norm_num)).trans (neg_neg _)
  have hlow : ∀ z ∈ T ∪ ⋃ i, petalStrand ![e] 0 i, z.2 ∈ Icc (-2 : ℝ) 9 := fun z hz =>
    ⟨hz.elim (hT₀ z) fun hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      linarith [(petalStrand_bounds hi).2.1.1], by linarith [(hT' z (Or.inl hz)).1]⟩
  have key : Prod.map id μ '' lowerSet e m T = stripLines 0 m (lowerDrawing e T) := by
    rw [lowerSet, image_union, image_turned_eq hmid hlow,
      image_strandLines_of_strictAnti hμ.continuous hanti (by norm_num), h2, h24, stripLines,
      strandLines_zero, union_empty, lowerDrawing]
  have hγ' := isPictureTrack_turned hγ hμ hμ' hedge
  rw [key] at hγ'
  have hU : IsOpen {z : ℝ × ℝ | 11 / 2 < z.2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + (z.2 - 7) ^ 2} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_const
      (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)))
  obtain ⟨N, M, b, a, hp, hsub⟩ := hγ'.exists_isFlatPicture hU (by
    rw [← key]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h3⟩ := hT' z hz
    rcases le_or_gt (-2) z.2 with h | h
    · have e : μ z.2 = 7 - z.2 := hmid _ ⟨h, by linarith⟩
      refine ⟨show 11 / 2 < μ z.2 by linarith, ?_⟩
      show 1 + 1 / 20 < (z.1 - 3) ^ 2 + (μ z.2 - 7) ^ 2
      rw [e]
      linarith
    · have e : 9 < μ z.2 := h2 ▸ hanti h
      exact ⟨show 11 / 2 < μ z.2 by linarith,
        show 1 + 1 / 20 < (z.1 - 3) ^ 2 + (μ z.2 - 7) ^ 2 by nlinarith [sq_nonneg (z.1 - 3)]⟩)
  refine ⟨N, M, b, a, hp, fun z hz => ?_⟩
  rcases hsub hz with (hz | ⟨-, r, -⟩) | ⟨hz, -⟩
  · exact hz
  · exact r.elim0
  · exact ⟨by linarith [hz.1], by nlinarith [hz.1, sq_nonneg (z.1 - 3)]⟩

/-- **The pictures of upper lollipops**, off any closed set off the lollipops above the level
`-2`. -/
theorem exists_upperPicture {e n : ℕ} {T : Set (ℝ × ℝ)} (hT₀ : ∀ z ∈ T, z.2 ≤ 9)
    (hT : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack 0 n (upperSet e n T) succ γ)
    (hT' : ∀ z ∈ upperSet e n T, 11 / 2 < z.2) {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (hK' : ∀ z ∈ K, -2 < z.2) (hKT : Disjoint (upperDrawing e T) K) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture n 0 (stripLines n 0 (upperDrawing e T)) b a ∧
      Skein.bandSet b ∪ Skein.arcSet a ⊆ {z | z.2 < 3 / 2} \ K := by
  obtain ⟨μ, hμ, hμ', hmid, hedge⟩ := exists_turnedLevels
  obtain ⟨ι, _, succ, γ, hγ⟩ := hT
  have hanti : StrictAnti μ := strictAnti_of_deriv_neg hμ'
  have h9 : μ 9 = -2 := (hmid _ (by norm_num)).trans (by norm_num)
  have h24 : μ 24 = -24 := hedge _ (by norm_num)
  have h1 : netHeight 1 = 7 := by norm_num [netHeight]
  have hm : mirror (netHeight 1) '' (mirror (netHeight 1) '' ⋃ i, petalStrand ![e] 0 i) =
      ⋃ i, petalStrand ![e] 0 i :=
    LeftInverse.image_image (fun z => Prod.ext rfl (sub_sub_cancel _ _)) _
  have hup : ∀ z ∈ T ∪ mirror (netHeight 1) '' ⋃ i, petalStrand ![e] 0 i,
      z.2 ∈ Icc (-2 : ℝ) 9 := fun z hz => ⟨by linarith [hT' z (Or.inl hz)], hz.elim (hT₀ z) (by
    rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    have h2 := (petalStrand_bounds hi).2.1.1
    show netHeight 1 - w.2 ≤ 9
    linarith)⟩
  have key : Prod.map id μ '' upperSet e n T = stripLines n 0 (upperDrawing e T) := by
    rw [upperSet, image_union, image_turned_eq hmid hup,
      image_strandLines_of_strictAnti hμ.continuous hanti (by norm_num), h9, h24, stripLines,
      strandLines_zero, union_empty, upperDrawing, image_union, hm]
  have hγ' := isPictureTrack_turned hγ hμ hμ' hedge
  rw [key] at hγ'
  have hU : IsOpen ({z : ℝ × ℝ | z.2 < 3 / 2} \ K) :=
    (isOpen_lt continuous_snd continuous_const).sdiff hK
  obtain ⟨N, M, b, a, hp, hsub⟩ := hγ'.exists_isFlatPicture hU (by
    rintro z ((hz | hz) | hz)
    · refine ⟨?_, hKT.notMem_of_mem_left hz⟩
      rcases hz with ⟨w, hw, rfl⟩ | hz
      · have := hT' w (Or.inl (Or.inl hw))
        show netHeight 1 - w.2 < 3 / 2
        linarith
      · have : 11 / 2 < netHeight 1 - z.2 := hT' _ (Or.inl (Or.inr ⟨z, hz, rfl⟩))
        show z.2 < 3 / 2
        linarith
    · exact ⟨show z.2 < 3 / 2 by linarith [hz.1.2], fun h => by linarith [hz.1.2, hK' z h]⟩
    · exact hz.2.choose.elim0)
  refine ⟨N, M, b, a, hp, fun z hz => ?_⟩
  rcases hsub hz with (hz | ⟨hz, -⟩) | ⟨-, r, -⟩
  · exact hz
  · exact ⟨show z.2 < 3 / 2 by linarith [hz.2], fun h => by linarith [hz.2, hK' z h]⟩
  · exact r.elim0

end FurtherTheorems.GraphLikeBasis

end
