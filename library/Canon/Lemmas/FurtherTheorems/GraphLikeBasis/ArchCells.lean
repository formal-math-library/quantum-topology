/-
The two cells round a hole at the rim of a surface.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchPicture

/-!
# The cells round a hole at the rim

The edge that ends at the rim and the cell between the rim and the hole form a disc, and so does the
cell below the hole.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.exists_param_upper`,
  `FurtherTheorems.GraphLikeBasis.IsRimChart.exists_param_lower`: the cells are discs.
-/

open scoped Manifold ContDiff
open Set Metric Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- An embedded rectangle is a closed disc. -/
theorem exists_param_rectangle {F : Type*} [TopologicalSpace F] {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) {g : ℝ × ℝ → F} (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hgi : InjOn g (Icc a b ×ˢ Icc c d)) : ∃ φ : ℂ → F, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (closedBall 0 1) ∧ φ '' closedBall 0 1 = g '' (Icc a b ×ˢ Icc c d) := by
  obtain ⟨e, -⟩ := exists_homeomorph_rectangle_closedBall hab hcd
  classical
  let f : ℂ → ℝ × ℝ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then e.symm ⟨z, hz⟩ else 0
  have hf : ∀ z : closedBall (0 : ℂ) 1, f z = e.symm z := fun z => dif_pos z.2
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun z => (hf z).symm
  have hfi : InjOn f (closedBall 0 1) := fun z hz w hw hzw => by
    rw [hf ⟨z, hz⟩, hf ⟨w, hw⟩] at hzw
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hzw))
  have hfm : f '' closedBall 0 1 = Icc a b ×ˢ Icc c d := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hf ⟨z, hz⟩]
      exact (e.symm ⟨z, hz⟩).2
    · intro hp
      exact ⟨e ⟨p, hp⟩, (e ⟨p, hp⟩).2, by rw [hf, e.symm_apply_apply]⟩
  have hmaps : MapsTo f (closedBall 0 1) (Icc a b ×ˢ Icc c d) := fun z hz =>
    hfm ▸ mem_image_of_mem f hz
  refine ⟨g ∘ f, hg.comp hfc hmaps, hgi.comp hfi hmaps, ?_⟩
  rw [image_comp, hfm]

theorem isCompact_archUpper : IsCompact archUpper := by
  have h1 := contDiff_archStep.continuous
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 6)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 4))
    |>.of_isClosed_subset ?_ fun p hp => ?_
  · exact (isClosed_le (f := fun p : ℝ × ℝ => |p.1 - 3|) (by fun_prop) continuous_const).inter
      ((isClosed_le (f := fun p : ℝ × ℝ => (1 + archStep p.1) / 2) (by fun_prop)
        continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  · have h2 := abs_le.1 hp.1
    have h3 := (archStep_mem p.1).1
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hp.2.1], hp.2.2⟩

theorem isCompact_archLower : IsCompact archLower := by
  have h1 := contDiff_archStep.continuous
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 6)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 1))
    |>.of_isClosed_subset ?_ fun p hp => ?_
  · exact (isClosed_le (f := fun p : ℝ × ℝ => |p.1 - 3|) (by fun_prop) continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (g := fun p : ℝ × ℝ => -(1 / 2) + 3 * archStep p.1 / 2) continuous_snd
          (by fun_prop)))
  · have h2 := abs_le.1 hp.1
    have h3 := (archStep_mem p.1).2
    exact ⟨⟨by linarith, by linarith⟩, hp.2.1, by linarith [hp.2.2]⟩

/-- The two cells meet on the line `y = 1` beside the hole. -/
theorem eq_one_of_mem_archUpper {p : ℝ × ℝ} (h1 : p ∈ archUpper) (h2 : p ∈ archLower) :
    archStep p.1 = 1 ∧ p.2 = 1 := by
  have := (archStep_mem p.1).2
  constructor <;> linarith [h1.2.1, h2.2.2]

/-- The gates lie between the two cells. -/
theorem archGate_mem {c : ℕ} {r : Bool → Fin c → ℝ} {q : Bool × Fin c}
    (hr : r q.1 q.2 ∈ Icc (21 / 20 : ℝ) (3 / 2)) : archGate r q ∈ archUpper ∩ archLower := by
  obtain ⟨b, i⟩ := q
  have h1 : |(archGate r (b, i)).1 - 3| = r b i := by
    have h2 : 0 ≤ r b i := le_trans (by norm_num) hr.1
    cases b
    · simp [archGate, abs_of_nonneg h2]
    · simp [archGate, abs_of_nonneg h2]
  have h2 : archStep (archGate r (b, i)).1 = 1 := archStep_eq_one (by
    rw [← sq_abs, h1]
    nlinarith [hr.1])
  have h3 : (archGate r (b, i)).2 = 1 := rfl
  refine ⟨⟨h1.trans_le hr.2, ?_, ?_⟩, h1.trans_le hr.2, ?_, ?_⟩ <;> rw [h3] <;> norm_num [h2]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}

/-- The cell below the hole is a disc. -/
theorem IsRimChart.exists_param_lower (hX : IsRimChart ρ X) : ∃ φ : ℂ → F,
    ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = X '' archLower := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1, -2 + p.2 * (3 / 2 + 3 * archStep p.1 / 2))
  have hg : Continuous g := continuous_fst.prodMk (continuous_const.add
    (continuous_snd.mul (continuous_const.add ((continuous_const.mul
      (contDiff_archStep.continuous.comp continuous_fst)).div_const _))))
  have hpos : ∀ x, 0 < 3 / 2 + 3 * archStep x / 2 := fun x => by linarith [(archStep_mem x).1]
  have hgi : Injective g := fun p q hpq => by
    have h1 : p.1 = q.1 := (Prod.ext_iff.1 hpq).1
    have h2 : -2 + p.2 * _ = -2 + q.2 * _ := (Prod.ext_iff.1 hpq).2
    rw [h1] at h2
    exact Prod.ext h1 (mul_right_cancel₀ (hpos q.1).ne' (add_left_cancel h2))
  obtain ⟨φ, h1, h2, h3⟩ := exists_param_rectangle (show (3 / 2 : ℝ) < 9 / 2 by norm_num)
    (zero_lt_one' ℝ) (g := X ∘ g) (hX.isOpenEmbedding.continuous.comp hg).continuousOn
    (hX.injective.comp hgi).injOn
  refine ⟨φ, h1, h2, ?_⟩
  rw [h3, image_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨q, ⟨h4, h5⟩, rfl⟩
    refine ⟨abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩, ?_, ?_⟩
    · show -2 ≤ -2 + q.2 * _
      linarith [mul_nonneg h5.1 (hpos q.1).le]
    · show -2 + q.2 * _ ≤ _
      nlinarith [mul_le_mul_of_nonneg_right h5.2 (hpos q.1).le]
  · rintro ⟨h4, h5, h6⟩
    have h7 := abs_le.1 h4
    refine ⟨(p.1, (p.2 + 2) / (3 / 2 + 3 * archStep p.1 / 2)), ⟨⟨by linarith, by linarith⟩,
      div_nonneg (by linarith) (hpos _).le, (div_le_one (hpos _)).2 (by linarith)⟩, ?_⟩
    refine Prod.ext rfl ?_
    show -2 + (p.2 + 2) / _ * _ = p.2
    rw [div_mul_cancel₀ _ (hpos p.1).ne']
    ring

/-- The edge at the rim and the cell between the rim and the hole form a disc. -/
theorem IsArchSite.exists_param_upper (hs : IsArchSite G h ρ X) : ∃ φ : ℂ → F,
    ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ X '' archUpper := by
  obtain ⟨ε, hε, hε'⟩ := hs.end_eq
  have hX := hs.isRimChart
  have hε2 : ε * ε = 1 := mul_self_eq_one_iff.2 hε
  have hεm : ∀ t ∈ Icc (-1 : ℝ) 1, ε * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    rcases hε with rfl | rfl
    · rwa [one_mul]
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set H : ℝ → ℝ := fun t => 4 - (1 + archStep (3 + 3 / 2 * t)) / 2 with hH
  have hHp : ∀ t, 0 < H t := fun t => by
    show 0 < 4 - (1 + archStep (3 + 3 / 2 * t)) / 2
    linarith [(archStep_mem (3 + 3 / 2 * t)).2]
  let g₁ : ℝ × ℝ → ℝ × ℝ := fun p => (3 + 3 / 2 * p.1, 4 + p.2 * H p.1)
  let g₂ : ℝ × ℝ → ℝ × ℝ := fun p => (if h.2 then 1 - p.2 else p.2, ε * p.1)
  let g : ℝ × ℝ → F := fun p => if p.2 ≤ 0 then X (g₁ p) else G.strip h.1 (g₂ p)
  have hg₂m : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g₂ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro p ⟨h1, h2⟩
    refine ⟨?_, hεm _ h1⟩
    show (if h.2 then 1 - p.2 else p.2) ∈ Icc (0 : ℝ) 1
    split_ifs
    · exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · exact h2
  have hg₂ : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g p = G.strip h.1 (g₂ p) := by
    rintro p ⟨h1, h2⟩
    by_cases h3 : p.2 ≤ 0
    · have h4 : p.2 = 0 := le_antisymm h3 h2.1
      have h5 := hε' _ h1
      simp only [g, if_pos h3, g₁, g₂, h4, zero_mul, add_zero, sub_zero]
      exact h5
    · exact if_neg h3
  have hsplit : Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 =
      Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0 ∪ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) zero_le_one]
  have hc : ContinuousOn g (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · have h1 : Continuous g₁ := (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
        (continuous_const.add (continuous_snd.mul (continuous_const.sub ((continuous_const.add
          (contDiff_archStep.continuous.comp (continuous_const.add (continuous_const.mul
            continuous_fst)))).div_const _))))
      exact (hX.isOpenEmbedding.continuous.comp h1).continuousOn.congr fun p hp => if_pos hp.2.2
    · have h1 : Continuous g₂ := by
        refine Continuous.prodMk ?_ (continuous_const.mul continuous_fst)
        split_ifs
        exacts [continuous_const.sub continuous_snd, continuous_snd]
      exact ((G.contMDiffOn_strip h.1).continuousOn.comp h1.continuousOn hg₂m).congr hg₂
  have hi : InjOn g (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    have key : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        p.2 ≤ 0 → 0 < q.2 → g p ≠ g q := by
      intro p hp q hq h1 h2 he
      have h3 : g₂ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := hg₂m q ⟨hq.1, h2.le, hq.2.2⟩
      rw [show g p = X (g₁ p) from if_pos h1, show g q = G.strip h.1 (g₂ q) from
        if_neg h2.not_ge] at he
      have h4 : (g₁ p).2 ≤ 4 := by
        show 4 + p.2 * H p.1 ≤ 4
        nlinarith [hHp p.1]
      obtain ⟨t, ht, h5⟩ := hs.exists_eq_strip h4 (he ▸ IsArchSite.strip_mem h3)
      have h6 := (G.strip_injective h.1 h.1 _ h3 _ (IsArchSite.end_mem h.2 ht)
        (he.symm.trans h5)).2
      have h7 : (if h.2 then 1 - q.2 else q.2) = if h.2 then 1 else 0 := (Prod.ext_iff.1 h6).1
      split_ifs at h7 <;> linarith
    intro p hp q hq he
    rcases le_or_gt p.2 0 with h1 | h1 <;> rcases le_or_gt q.2 0 with h2 | h2
    · simp only [g, if_pos h1, if_pos h2] at he
      have h3 := Prod.ext_iff.1 (hX.injective he)
      have h4 : p.1 = q.1 := by
        have h5 : 3 + 3 / 2 * p.1 = 3 + 3 / 2 * q.1 := h3.1
        linarith
      have h5 : 4 + p.2 * H p.1 = 4 + q.2 * H q.1 := h3.2
      rw [h4] at h5
      exact Prod.ext h4 (mul_right_cancel₀ (hHp q.1).ne' (add_left_cancel h5))
    · exact (key p hp q hq h1 h2 he).elim
    · exact (key q hq p hp h2 h1 he.symm).elim
    · have h3 : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hp.1, h1.le, hp.2.2⟩
      have h4 : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hq.1, h2.le, hq.2.2⟩
      rw [hg₂ p h3, hg₂ q h4] at he
      have h5 := Prod.ext_iff.1 (G.strip_injective h.1 h.1 _ (hg₂m p h3) _ (hg₂m q h4) he).2
      have h6 : (if h.2 then 1 - p.2 else p.2) = if h.2 then 1 - q.2 else q.2 := h5.1
      have h7 : ε * p.1 = ε * q.1 := h5.2
      refine Prod.ext (mul_left_cancel₀ (by rintro rfl; simp at hε2) h7) ?_
      split_ifs at h6 <;> linarith
  obtain ⟨φ, h1, h2, h3⟩ := exists_param_rectangle (show (-1 : ℝ) < 1 by norm_num)
    (show (-1 : ℝ) < 1 by norm_num) hc hi
  refine ⟨φ, h1, h2, h3.trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨p, hp, rfl⟩
    rcases le_or_gt p.2 0 with h4 | h4
    · have h5 : H p.1 = 4 - (1 + archStep (3 + 3 / 2 * p.1)) / 2 := rfl
      have h6 := hHp p.1
      refine Or.inr ⟨g₁ p, ⟨?_, ?_, ?_⟩, (if_pos h4).symm⟩
      · show |3 + 3 / 2 * p.1 - 3| ≤ 3 / 2
        exact abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      · show (1 + archStep (3 + 3 / 2 * p.1)) / 2 ≤ 4 + p.2 * H p.1
        nlinarith [hp.2.1]
      · show 4 + p.2 * H p.1 ≤ 4
        nlinarith
    · exact Or.inl ⟨g₂ p, hg₂m p ⟨hp.1, h4.le, hp.2.2⟩, (if_neg h4.not_ge).symm⟩
  · rintro x (⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩)
    · have h4 : (ε * q.2, if h.2 then 1 - q.1 else q.1) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
        refine ⟨hεm _ hq.2, ?_⟩
        show (if h.2 then 1 - q.1 else q.1) ∈ Icc (0 : ℝ) 1
        split_ifs
        · exact ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
        · exact hq.1
      refine ⟨_, hsplit ▸ Or.inr h4, (hg₂ _ h4).trans (congrArg _ ?_)⟩
      refine Prod.ext ?_ ?_
      · show (if h.2 then 1 - (if h.2 then 1 - q.1 else q.1) else if h.2 then 1 - q.1 else q.1) = _
        split_ifs <;> ring
      · show ε * (ε * q.2) = q.2
        rw [← mul_assoc, hε2, one_mul]
    · obtain ⟨h4, h5, h6⟩ := hp
      have h7 := abs_le.1 h4
      have h8 : 3 + 3 / 2 * ((p.1 - 3) * (2 / 3)) = p.1 := by ring
      have h9 : H ((p.1 - 3) * (2 / 3)) = 4 - (1 + archStep p.1) / 2 := by
        show 4 - (1 + archStep (3 + 3 / 2 * ((p.1 - 3) * (2 / 3)))) / 2 = _
        rw [h8]
      have h10 := hHp ((p.1 - 3) * (2 / 3))
      refine ⟨((p.1 - 3) * (2 / 3), (p.2 - 4) / H ((p.1 - 3) * (2 / 3))),
        ⟨⟨by linarith [h7.1], by linarith [h7.2]⟩, ?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ h10, h9]
        linarith
      · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) h10.le).trans zero_le_one
      · refine (if_pos (div_nonpos_of_nonpos_of_nonneg (by linarith) h10.le)).trans
          (congrArg X (Prod.ext h8 ?_))
        show 4 + (p.2 - 4) / H _ * H _ = p.2
        rw [div_mul_cancel₀ _ h10.ne']
        ring

end FurtherTheorems.GraphLikeBasis
