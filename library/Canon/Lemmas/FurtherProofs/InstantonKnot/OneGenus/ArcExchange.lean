/-
Arcs between two discs of an oriented surface are exchanged by homeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.ArcChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.RadialArcs

/-!
# Arcs between two discs

Any two arcs between the same points of the boundary circles of two discs of an oriented surface,
outside of the discs, are carried onto one another by a homeomorphism that fixes the discs.  The
arcs are prolonged to the centres.  Each of them is the unit interval of an embedded plane, and the
planes agree near the two centres, so the prolonged arcs are exchanged by a homeomorphism that rests
near the centres; small discs about the centres are then stretched over the given discs.

## Main results

* `InstantonKnot.exists_homeomorph_exchange`: the homeomorphism.
-/

open Set Metric Topology Filter
open scoped ComplexConjugate

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [TopologicalSpace X] {E₀ E₁ : ℂ → X} {γ γ' : ℝ → X}

/-- The curve `γ` is an arc from the boundary circle of the disc `E₀` to that of the disc `E₁`,
outside of the discs, which starts and ends at the points with coordinate `1`. -/
structure JoinsDiscs (E₀ E₁ : ℂ → X) (γ : ℝ → X) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  apply_zero : γ 0 = E₀ 1
  apply_one : γ 1 = E₁ 1
  notMem_left : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ E₀ '' closedBall 0 1
  notMem_right : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ E₁ '' closedBall 0 1

/-- The arc `γ` between two discs, prolonged to their centres. -/
private def prolong (E₀ E₁ : ℂ → X) (γ : ℝ → X) : Set X :=
  E₀ '' (Complex.ofReal '' Icc 0 1) ∪ γ '' Icc 0 1 ∪ E₁ '' (Complex.ofReal '' Icc 0 1)

namespace JoinsDiscs

/-- The reversed arc. -/
theorem symm (h : JoinsDiscs E₀ E₁ γ) : JoinsDiscs E₁ E₀ fun t => γ (1 - t) where
  continuousOn := h.continuousOn.comp (by fun_prop) fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  injOn s hs t ht hst := by
    linarith [h.injOn ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst]
  apply_zero := by rw [sub_zero, h.apply_one]
  apply_one := by rw [sub_self, h.apply_zero]
  notMem_left t ht := h.notMem_right _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  notMem_right t ht := h.notMem_left _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The plane along the prolonged arc. -/
private theorem exists_chart [T2Space X] (h : JoinsDiscs E₀ E₁ γ)
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) (h₀ : IsOpenEmbedding E₀)
    (h₁ : IsOpenEmbedding E₁) (hd : Disjoint (E₀ '' closedBall 0 1) (E₁ '' closedBall 0 1)) :
    ∃ (f : ℂ → X) (κ : ℂ ≃ₜ ℂ), IsOpenEmbedding f ∧
      (κ = .refl ℂ ∨ κ = Complex.conjCLE.toHomeomorph) ∧ (∀ᶠ z in 𝓝 0, f z = E₀ z) ∧
      (∀ᶠ z in 𝓝 0, f (1 - z) = E₁ (κ z)) ∧
        f '' (Complex.ofReal '' Icc 0 1) = prolong E₀ E₁ γ := by
  set η : ℝ → X := fun t => if t ≤ 0 then E₀ (t + 1 : ℝ) else if t ≤ 1 then γ t else E₁ (2 - t : ℝ)
    with hη
  have hη0 : ∀ t ≤ (0 : ℝ), η t = E₀ (t + 1 : ℝ) := fun t ht => if_pos ht
  have hη1 : ∀ t ∈ Icc (0 : ℝ) 1, η t = γ t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h'
    · rw [hη0 0 le_rfl, h.apply_zero]
      simp
    · simp [hη, h'.not_ge, ht.2]
  have hη2 : ∀ t, (1 : ℝ) ≤ t → η t = E₁ (2 - t : ℝ) := fun t ht => by
    rcases ht.eq_or_lt with rfl | h'
    · rw [hη1 1 (by norm_num), h.apply_one]
      norm_num
    · simp [hη, h'.not_ge, (one_pos.trans h').not_ge]
  have hc : ContinuousOn η (Icc (-2) 3) := by
    have h1 : ContinuousOn η (Icc (-2) 0) := (h₀.continuous.comp
      (by fun_prop : Continuous fun t : ℝ => ((t + 1 : ℝ) : ℂ))).continuousOn.congr
        fun t ht => hη0 t ht.2
    have h2 : ContinuousOn η (Icc 1 3) := (h₁.continuous.comp
      (by fun_prop : Continuous fun t : ℝ => ((2 - t : ℝ) : ℂ))).continuousOn.congr
        fun t ht => hη2 t ht.1
    have h3 := (h1.union_of_isClosed (h.continuousOn.congr hη1) isClosed_Icc isClosed_Icc)
      |>.union_of_isClosed h2 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h3
  have hb : ∀ x : ℝ, |x| ≤ 1 → (x : ℂ) ∈ closedBall (0 : ℂ) 1 := fun x hx => by simpa using hx
  have hm0 : ∀ t ∈ Icc (-2 : ℝ) 0, η t ∈ E₀ '' closedBall 0 1 := fun t ht => by
    rw [hη0 t ht.2]
    exact ⟨_, hb _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), rfl⟩
  have hm1 : ∀ t ∈ Icc (1 : ℝ) 3, η t ∈ E₁ '' closedBall 0 1 := fun t ht => by
    rw [hη2 t ht.1]
    exact ⟨_, hb _ (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩), rfl⟩
  have hne : ∀ s t : ℝ, -2 ≤ s → s < t → t ≤ 3 → η s ≠ η t := by
    intro s t hs hst ht he
    rcases le_or_gt s 0 with h1 | h1
    · rcases le_or_gt t 0 with h2 | h2
      · rw [hη0 s h1, hη0 t h2] at he
        have := Complex.ofReal_injective (h₀.injective he)
        linarith
      · rcases le_or_gt t 1 with h3 | h3
        · exact h.notMem_left t ⟨h2, h3⟩ (by rw [← hη1 t ⟨h2.le, h3⟩, ← he]; exact hm0 s ⟨hs, h1⟩)
        · exact disjoint_left.1 hd (hm0 s ⟨hs, h1⟩) (he ▸ hm1 t ⟨h3.le, ht⟩)
    · rcases le_or_gt t 1 with h3 | h3
      · rw [hη1 s ⟨h1.le, by linarith⟩, hη1 t ⟨by linarith, h3⟩] at he
        exact hst.ne (h.injOn ⟨h1.le, by linarith⟩ ⟨by linarith, h3⟩ he)
      · rcases lt_or_ge s 1 with h4 | h4
        · exact h.notMem_right s ⟨h1.le, h4⟩
            (by rw [← hη1 s ⟨h1.le, h4.le⟩, he]; exact hm1 t ⟨h3.le, ht⟩)
        · rw [hη2 s h4, hη2 t h3.le] at he
          have := Complex.ofReal_injective (h₁.injective he)
          linarith
  obtain ⟨f, κ, hf, hκ, hf0, hf1, himg⟩ := exists_arcChart hX h₀ h₁ hc (fun s hs t ht hst => by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h1 | h1
      exacts [hne s t hs.1 h1 ht.2 hst, hne t s ht.1 h1 hs.2 hst.symm])
    (fun x hx => by rw [hη0 _ (by linarith [hx.2]), sub_add_cancel])
    (fun x hx => by rw [hη2 _ (by linarith [hx.2]), sub_sub_cancel])
  have e0 : η '' Icc (-1) 0 = E₀ '' (Complex.ofReal '' Icc 0 1) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, (hη0 t ht.2).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x - 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        by rw [hη0 _ (by linarith [hx.2]), sub_add_cancel]⟩
  have e1 : η '' Icc 1 2 = E₁ '' (Complex.ofReal '' Icc 0 1) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨2 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, (hη2 t ht.1).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨2 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        by rw [hη2 _ (by linarith [hx.2]), sub_sub_cancel]⟩
  refine ⟨f, κ, hf, hκ, hf0, hf1, himg.trans ?_⟩
  rw [← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num) one_le_two,
    ← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one, image_union, image_union,
    prolong, image_congr hη1, e0, e1]

/-- **Stretching small discs over both discs**, so that the prolonged arc is carried to itself. -/
private theorem exists_expand [T2Space X] (h : JoinsDiscs E₀ E₁ γ) (h₀ : IsOpenEmbedding E₀)
    (h₁ : IsOpenEmbedding E₁) (hd : Disjoint (E₀ '' closedBall 0 1) (E₁ '' closedBall 0 1)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ σ : X ≃ₜ X, (∀ v, ‖v‖ ≤ ε → σ (E₀ v) = E₀ ((ε⁻¹ : ℝ) * v) ∧ σ (E₁ v) = E₁ ((ε⁻¹ : ℝ) * v)) ∧
      σ '' prolong E₀ E₁ γ = prolong E₀ E₁ γ := by
  have hcl : ∀ {E : ℂ → X}, IsOpenEmbedding E → IsOpen (E '' closedBall 0 1)ᶜ := fun hE =>
    ((isCompact_closedBall _ _).image hE.continuous).isClosed.isOpen_compl
  obtain ⟨σ, hσ, hσ', hσL⟩ := exists_homeomorph_expand h₀ h.continuousOn h.injOn h.apply_zero
    h.notMem_left (hcl h₁) hd.subset_compl_right hε hε1
  obtain ⟨τ, hτ, hτ', hτL⟩ := exists_homeomorph_expand h₁ h.symm.continuousOn h.symm.injOn
    h.symm.apply_zero h.symm.notMem_left (hcl h₀) hd.symm.subset_compl_right hε hε1
  have hγ : (fun t => γ (1 - t)) '' Icc 0 1 = γ '' Icc 0 1 := by
    rw [← image_image γ fun t => 1 - t]
    simp
  have hfix : ∀ {E : ℂ → X} {ρ : X ≃ₜ X}, (∀ x ∉ (E '' closedBall 0 1)ᶜ, ρ x = x) →
      ∀ v, ‖v‖ ≤ 1 → ρ (E v) = E v := fun hρ v hv =>
    hρ _ (not_not.2 ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩)
  have hseg : ∀ {E : ℂ → X} {ρ : X ≃ₜ X}, (∀ v, ‖v‖ ≤ 1 → ρ (E v) = E v) →
      ρ '' (E '' (Complex.ofReal '' Icc 0 1)) = E '' (Complex.ofReal '' Icc 0 1) := fun hρ => by
    rw [image_image]
    refine image_congr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hρ x (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2)
  refine ⟨τ.trans σ, fun v hv => ⟨?_, ?_⟩, ?_⟩
  · rw [Homeomorph.trans_apply, hfix hτ' v (hv.trans hε1.le), hσ v hv]
  · rw [Homeomorph.trans_apply, hτ v hv, hfix hσ']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hε,
      mul_one]
    exact hv
  · have h1 : τ '' prolong E₀ E₁ γ = prolong E₀ E₁ γ := by
      rw [hγ] at hτL
      rw [prolong, union_assoc, union_comm (γ '' _), image_union, hτL, hseg (hfix hτ')]
    rw [show ⇑(τ.trans σ) = σ ∘ τ from rfl, image_comp, h1, prolong, image_union, hσL,
      hseg (hfix hσ')]

/-- The arc is the part of the prolonged arc off the open discs. -/
private theorem image_eq (h : JoinsDiscs E₀ E₁ γ) (h₀ : Function.Injective E₀)
    (h₁ : Function.Injective E₁) : γ '' Icc 0 1 =
      prolong E₀ E₁ γ \ (E₀ '' ball 0 1 ∪ E₁ '' ball 0 1) := by
  have hb : (1 : ℂ) ∉ ball (0 : ℂ) 1 := by simp
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨.inl (.inr ⟨t, ht, rfl⟩), not_or.2 ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rcases ht.1.eq_or_lt with rfl | h'
      · rw [h.apply_zero, h₀.mem_set_image] at hx
        exact hb hx
      · exact h.notMem_left t ⟨h', ht.2⟩ (image_mono ball_subset_closedBall hx)
    · rcases ht.2.eq_or_lt with rfl | h'
      · rw [h.apply_one, h₁.mem_set_image] at hx
        exact hb hx
      · exact h.notMem_right t ⟨ht.1, h'⟩ (image_mono ball_subset_closedBall hx)
  · have key : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∉ ball (0 : ℂ) 1 → x = 1 := fun x hx hxb => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1, not_lt] at hxb
      exact hx.2.antisymm hxb
    rintro ⟨(⟨_, ⟨x, hx, rfl⟩, rfl⟩ | hx) | ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hxb⟩
    · rw [key x hx fun hb => hxb (.inl ⟨_, hb, rfl⟩)]
      exact ⟨0, by norm_num, by simpa using h.apply_zero⟩
    · exact hx
    · rw [key x hx fun hb => hxb (.inr ⟨_, hb, rfl⟩)]
      exact ⟨1, by norm_num, by simpa using h.apply_one⟩

end JoinsDiscs

/-- **Arcs between two discs are exchanged.**  Any two arcs that join the same points of two discs
are carried onto one another by a homeomorphism that fixes the discs, if no homeomorphism is the
identity near the centre of the first disc and a reflection near the centre of the second. -/
theorem exists_homeomorph_exchange [T2Space X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) (h₀ : IsOpenEmbedding E₀)
    (h₁ : IsOpenEmbedding E₁) (hd : Disjoint (E₀ '' closedBall 0 1) (E₁ '' closedBall 0 1))
    (ho : ∀ H : X ≃ₜ X, (∀ᶠ z in 𝓝 0, H (E₀ z) = E₀ z) → ¬ ∀ᶠ z in 𝓝 0, H (E₁ z) = E₁ (conj z))
    (h : JoinsDiscs E₀ E₁ γ) (h' : JoinsDiscs E₀ E₁ γ') :
    ∃ H : X ≃ₜ X, (∀ x ∈ E₀ '' closedBall 0 1 ∪ E₁ '' closedBall 0 1, H x = x) ∧
      H '' (γ '' Icc 0 1) = γ' '' Icc 0 1 := by
  obtain ⟨f, κ, hf, hκ, hf0, hf1, hfL⟩ := h.exists_chart hX h₀ h₁ hd
  obtain ⟨f', κ', hf', hκ', hf0', hf1', hfL'⟩ := h'.exists_chart hX h₀ h₁ hd
  obtain ⟨G, hG⟩ := exists_homeomorph_apply_eq hf hf'
    (hf0.mp (hf0'.mono fun z h1 h2 => h2.trans h1.symm)) 2
  have hball : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ 1 := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
    exact mem_closedBall_zero_iff.1 hz
  have hG0 : ∀ᶠ z in 𝓝 0, G (E₀ z) = E₀ z := by
    filter_upwards [hf0, hf0', hball] with z h1 h2 h3
    rw [← h1, hG z (by linarith), h2, h1]
  have hG1 : ∀ᶠ z in 𝓝 0, G (E₁ (κ z)) = E₁ (κ' z) := by
    filter_upwards [hf1, hf1', hball] with z h1 h2 h3
    rw [← h1, ← h2, hG]
    linarith [norm_sub_le 1 z, norm_one (α := ℂ)]
  have hconj : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_conj.tendsto 0
  have hG1' : ∀ᶠ z in 𝓝 0, G (E₁ z) = E₁ z := by
    rcases hκ with rfl | rfl <;> rcases hκ' with rfl | rfl
    · exact hG1
    · exact absurd hG1 (ho G hG0)
    · exact absurd ((hconj.eventually hG1).mono fun z hz => by simpa using hz) (ho G hG0)
    · exact (hconj.eventually hG1).mono fun z hz => by simpa using hz
  have hGL : G '' prolong E₀ E₁ γ = prolong E₀ E₁ γ' := by
    rw [← hfL, ← hfL', image_image]
    refine image_congr ?_
    rintro _ ⟨x, hx, rfl⟩
    refine hG x ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    linarith [hx.2]
  obtain ⟨δ, hδ, hδG⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hG0.and hG1')
  set ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ one_half_pos
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  obtain ⟨σ, hσ, hσL⟩ := h.exists_expand h₀ h₁ hd hε hε1
  obtain ⟨σ', hσ', hσL'⟩ := h'.exists_expand h₀ h₁ hd hε hε1
  have hscale : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖(ε : ℂ) * v‖ ≤ ε ∧ ((ε⁻¹ : ℝ) : ℂ) * (ε * v) = v := by
    refine fun v hv => ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le hv
    · rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne', Complex.ofReal_one, one_mul]
  set H := (σ.symm.trans G).trans σ' with hH
  have hHd : ∀ x ∈ E₀ '' closedBall 0 1 ∪ E₁ '' closedBall 0 1, H x = x := by
    have key : ∀ v : ℂ, ‖v‖ ≤ 1 → H (E₀ v) = E₀ v ∧ H (E₁ v) = E₁ v := fun v hv => by
      obtain ⟨h1, h2⟩ := hscale v hv
      obtain ⟨h3, h4⟩ := hσ _ h1
      obtain ⟨h5, h6⟩ := hσ' _ h1
      obtain ⟨h7, h8⟩ := hδG (mem_closedBall_zero_iff.2 (h1.trans (min_le_left _ _)))
      rw [h2, ← Homeomorph.eq_symm_apply] at h3 h4
      exact ⟨by rw [hH, Homeomorph.trans_apply, Homeomorph.trans_apply, ← h3, h7, h5, h2],
        by rw [hH, Homeomorph.trans_apply, Homeomorph.trans_apply, ← h4, h8, h6, h2]⟩
    rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    exacts [(key v (mem_closedBall_zero_iff.1 hv)).1, (key v (mem_closedBall_zero_iff.1 hv)).2]
  refine ⟨H, hHd, ?_⟩
  have h1 : H '' prolong E₀ E₁ γ = prolong E₀ E₁ γ' := by
    have h2 : σ.symm '' prolong E₀ E₁ γ = prolong E₀ E₁ γ := by
      conv_lhs => rw [← hσL]
      rw [image_image]
      simp
    rw [show ⇑H = σ' ∘ G ∘ σ.symm from rfl, image_comp, image_comp, h2, hGL, hσL']
  have h2 : H '' (E₀ '' ball 0 1 ∪ E₁ '' ball 0 1) = E₀ '' ball 0 1 ∪ E₁ '' ball 0 1 :=
    (image_congr fun x hx => hHd x (union_subset_union (image_mono ball_subset_closedBall)
      (image_mono ball_subset_closedBall) hx)).trans (image_id' _)
  rw [h.image_eq h₀.injective h₁.injective, h'.image_eq h₀.injective h₁.injective,
    image_sdiff H.injective, h1, h2]

end FurtherProofs.InstantonKnot
