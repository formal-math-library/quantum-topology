/-
The singular set of the composite of two foams.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Canon.Lemmas.FurtherProofs.FoamMaps.Composite
import Canon.Lemmas.FurtherProofs.FoamMaps.Times

/-!
# Singular sets of composites

The completed cobordism of the composite of two foams consists of those of the foams, whose ends get
a finite length, and of a slice between them.

## Main result

* `FurtherProofs.FoamMaps.exists_isStacked`
-/

open scoped ContDiff
open Set Filter Function Metric InstantonWeb

noncomputable section

namespace FurtherProofs.FoamMaps

/-- A function is smooth if it is smooth in another time. -/
theorem contDiffAt_of_comp {l ρ : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) {t : ℝ} (ht : 0 < deriv l t)
    (h : ContDiff ℝ ∞ fun t => ρ (l t)) : ContDiffAt ℝ ∞ ρ (l t) := by
  have h1 := (hl.differentiable (by simp) t).hasDerivAt.hasFDerivAt_equiv ht.ne'
  refine (h.contDiffAt.comp _ (hl.contDiffAt.to_localInverse h1 (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [(hl.contDiffAt.hasStrictFDerivAt' h1 (by simp)).eventually_right_inverse]
    with s hs
  exact congrArg ρ hs.symm

/-- The functions `ρ₁` and `ρ₂`, in the times of the two parts, make up a function in the times of
the composite. -/
theorem exists_joined {ε : ℝ} (hε : 0 < ε) {l r : ℝ → ℝ} (hl : IsEarlyTime ε l)
    (hr : IsEarlyTime ε fun t => 1 - r (1 - t)) {ρ₁ ρ₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ ρ₁)
    (h₂ : ContDiff ℝ ∞ ρ₂) {c : ℝ} (hc₁ : ∀ t, 1 ≤ t → ρ₁ t = c) (hc₂ : ∀ t ≤ 0, ρ₂ t = c) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, ρ (l t) = ρ₁ t) ∧ (∀ t, ρ (r t) = ρ₂ t) ∧
      ρ (1 / 2) = c := by
  have hl' : Injective l := (strictMono_of_deriv_pos hl.deriv_pos).injective
  have hr' : Injective r := (strictMono_of_deriv_pos hr.deriv_late_pos).injective
  have h1 (t : ℝ) : l t < 1 / 2 := (hl.range_eq hε).subset (mem_range_self t)
  have h2 (t : ℝ) : 1 / 2 < r t := (hr.range_late hε).subset (mem_range_self t)
  let ρ (s : ℝ) : ℝ :=
    if s < 1 / 2 then ρ₁ (invFun l s) else if 1 / 2 < s then ρ₂ (invFun r s) else c
  have h3 (t : ℝ) : ρ (l t) = ρ₁ t := by simp only [ρ, if_pos (h1 t), leftInverse_invFun hl' t]
  have h4 (t : ℝ) : ρ (r t) = ρ₂ t := by
    simp only [ρ, if_neg (h2 t).not_gt, if_pos (h2 t), leftInverse_invFun hr' t]
  have h5 : ρ (1 / 2) = c := by simp [ρ]
  refine ⟨ρ, contDiff_iff_contDiffAt.2 fun s => ?_, h3, h4, h5⟩
  rcases lt_trichotomy s (1 / 2) with hs | rfl | hs
  · obtain ⟨t, rfl⟩ : s ∈ range l := hl.range_eq hε ▸ hs
    exact contDiffAt_of_comp hl.contDiff (hl.deriv_pos t) (by simpa only [h3] using h₁)
  · refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (h1 1) (h2 0)] with s hs
    rcases lt_trichotomy s (1 / 2) with hs' | rfl | hs'
    · obtain ⟨t, rfl⟩ : s ∈ range l := hl.range_eq hε ▸ hs'
      rw [h3, hc₁ _ ((strictMono_of_deriv_pos hl.deriv_pos).lt_iff_lt.1 hs.1).le]
    · exact h5
    · obtain ⟨t, rfl⟩ : s ∈ range r := hr.range_late hε ▸ hs'
      rw [h4, hc₂ _ ((strictMono_of_deriv_pos hr.deriv_late_pos).lt_iff_lt.1 hs.2).le]
  · obtain ⟨t, rfl⟩ : s ∈ range r := hr.range_late hε ▸ hs
    exact contDiffAt_of_comp hr.contDiff_late (hr.deriv_late_pos t) (by simpa only [h4] using h₂)

variable {K₀ K₁ K₂ : Web} {F : Foam K₀ K₁} {G : Foam K₁ K₂}

/-- The slices of a foam with half-cylinders at its ends. -/
def foamSlice (F : Foam K₀ K₁) (t : ℝ) : Set Space :=
  {x | (t, x) ∈ F.carrier ∨ t < 0 ∧ x ∈ K₀.carrier ∨ 1 < t ∧ x ∈ K₁.carrier}

theorem foamSlice_of_neg {t : ℝ} (ht : t < 0) : foamSlice F t = K₀.carrier := by
  ext x
  refine ⟨?_, fun hx => .inr (.inl ⟨ht, hx⟩)⟩
  rintro (hx | hx | hx)
  exacts [absurd (F.subset_slab hx).1.1 ht.not_ge, hx.2, absurd hx.1 (by linarith)]

theorem foamSlice_of_one_lt {t : ℝ} (ht : 1 < t) : foamSlice F t = K₁.carrier := by
  ext x
  refine ⟨?_, fun hx => .inr (.inr ⟨ht, hx⟩)⟩
  rintro (hx | hx | hx)
  exacts [absurd (F.subset_slab hx).1.2 ht.not_ge, absurd hx.1 (by linarith), hx.2]

theorem foamSlice_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : foamSlice F t = {x | (t, x) ∈ F.carrier} := by
  ext x
  refine ⟨?_, .inl⟩
  rintro (hx | hx | hx)
  exacts [hx, absurd hx.1 ht.1.not_gt, absurd hx.1 ht.2.not_gt]

/-- The slices do not change near the ends. -/
theorem exists_foamSlice_eq (F : Foam K₀ K₁) : ∃ ε > 0,
    (∀ t < ε, foamSlice F t = K₀.carrier) ∧ ∀ t, 1 - ε < t → foamSlice F t = K₁.carrier := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  refine ⟨min ε 1, by positivity, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 ht
    rcases lt_or_ge t 0 with h3 | h3
    · exact foamSlice_of_neg h3
    · rw [foamSlice_of_mem ⟨h3, h2.le⟩]
      exact Set.ext fun x => (h t x).1 h3 h1
  · rcases lt_or_ge 1 t with h3 | h3
    · exact foamSlice_of_one_lt h3
    · rw [foamSlice_of_mem ⟨by linarith [min_le_right ε 1], h3⟩]
      exact Set.ext fun x => (h t x).2 (by linarith [min_le_left ε 1]) h3

theorem foamSlice_stack_early {t : ℝ} (ht : t < 1 / 2) :
    foamSlice (Foam.stack G F) t = foamSlice F (2 * t) := by
  rcases lt_or_ge t 0 with h | h
  · rw [foamSlice_of_neg h, foamSlice_of_neg (by linarith)]
  · rw [foamSlice_of_mem ⟨h, by linarith⟩, foamSlice_of_mem ⟨by linarith, by linarith⟩]
    ext x
    have h1 : (2 * t + -1, x) ∉ G.carrier := fun hx => by linarith [(G.subset_slab hx).1.1]
    simp [Foam.stack, Foam.rescale_apply, h1]

theorem foamSlice_stack_late {t : ℝ} (ht : 1 / 2 < t) :
    foamSlice (Foam.stack G F) t = foamSlice G (2 * t - 1) := by
  rcases lt_or_ge 1 t with h | h
  · rw [foamSlice_of_one_lt h, foamSlice_of_one_lt (by linarith)]
  · rw [foamSlice_of_mem ⟨by linarith, h⟩, foamSlice_of_mem ⟨by linarith, by linarith⟩]
    ext x
    have h1 : (2 * t, x) ∉ F.carrier := fun hx => by linarith [(F.subset_slab hx).1.2]
    simp [Foam.stack, Foam.rescale_apply, h1, sub_eq_add_neg]

theorem foamSlice_stack_half : foamSlice (Foam.stack G F) (1 / 2) = K₁.carrier := by
  obtain ⟨ε, hε, -, h1⟩ := exists_foamSlice_eq F
  obtain ⟨δ, hδ, h2, -⟩ := exists_foamSlice_eq G
  have h3 := h1 1 (by linarith)
  have h4 := h2 0 hδ
  rw [foamSlice_of_mem ⟨zero_le_one, le_rfl⟩] at h3
  rw [foamSlice_of_mem ⟨le_rfl, zero_le_one⟩] at h4
  rw [foamSlice_of_mem ⟨by norm_num, by norm_num⟩]
  ext x
  have h5 : (1, x) ∈ F.carrier ↔ x ∈ K₁.carrier := Set.ext_iff.1 h3 x
  have h6 : (0, x) ∈ G.carrier ↔ x ∈ K₁.carrier := Set.ext_iff.1 h4 x
  simp [Foam.stack, Foam.rescale_apply, h5, h6]

/-- The slices are the same in a time which differs only near the ends. -/
theorem exists_foamSlice_comp (F : Foam K₀ K₁) : ∃ ε > 0, ∀ δ ≤ ε, δ < 1 / 2 → ∀ u : ℝ → ℝ,
    StrictMono u → (∀ t ∈ Icc δ (1 - δ), u t = t) → ∀ t, foamSlice F (u t) = foamSlice F t := by
  obtain ⟨ε, hε, h₀, h₁⟩ := exists_foamSlice_eq F
  refine ⟨ε, hε, fun δ hδ hδ' u hu h t => ?_⟩
  rcases lt_or_ge t δ with h1 | h1
  · have h2 := hu h1
    rw [h δ ⟨le_rfl, by linarith⟩] at h2
    rw [h₀ _ (h2.trans_le hδ), h₀ _ (h1.trans_le hδ)]
  · rcases le_or_gt t (1 - δ) with h2 | h2
    · rw [h t ⟨h1, h2⟩]
    · have h3 := hu h2
      rw [h (1 - δ) ⟨by linarith, le_rfl⟩] at h3
      rw [h₁ _ (by linarith), h₁ _ (by linarith)]

/-- The balls of a path avoid all slices. -/
theorem toSphere_notMem {r₀ r₁ : ℝ} {ρ : ℝ → ℝ} (hρ : IsBallPath F r₀ r₁ ρ) {t : ℝ} {x : Space}
    (hx : x ∈ foamSlice F t) : toSphere x ∉ fromInfinity '' closedBall 0 (ρ t) := by
  obtain ⟨-, -, h₀, h₁, h⟩ := hρ
  obtain ⟨ε, hε, h2, h3⟩ := exists_foamSlice_eq F
  rcases hx with hx | ⟨ht, hx⟩ | ⟨ht, hx⟩
  · exact h t x hx
  · rw [← h2 0 hε, foamSlice_of_mem ⟨le_rfl, zero_le_one⟩] at hx
    rw [h₀ t ht.le, ← h₀ 0 le_rfl]
    exact h 0 x hx
  · rw [← h3 1 (by linarith), foamSlice_of_mem ⟨zero_le_one, le_rfl⟩] at hx
    rw [h₁ t ht.le, ← h₁ 1 le_rfl]
    exact h 1 x hx

/-- **The singular set of the composite of two foams.** -/
theorem exists_isStacked {r₀ r₁ r₂ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : IsBallPath F r₀ r₁ ρ₁)
    (hρ₂ : IsBallPath G r₁ r₂ ρ₂) :
    ∃ ε > 0, ε < 1 / 2 ∧ ∀ l r, IsEarlyTime ε l → IsEarlyTime ε (fun t => 1 - r (1 - t)) →
      ∃ ρ, IsBallPath (Foam.stack G F) r₀ r₂ ρ ∧
        IsStacked l r (1 / 2) (foamSharpSet F ρ₁) (sharpSet K₁ r₁) (foamSharpSet G ρ₂)
          (foamSharpSet (Foam.stack G F) ρ) ∧
        IsStacked l r (1 / 2) (markedTube ρ₁) (markedBall r₁) (markedTube ρ₂) (markedTube ρ) ∧
        IsStacked l r (1 / 2) (hopfBand ρ₁) (hopfArc r₁) (hopfBand ρ₂) (hopfBand ρ) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_foamSlice_comp F
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_foamSlice_comp G
  set ε := min (min ε₁ ε₂) (1 / 4)
  have hε : 0 < ε := by positivity
  have hε' : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ε, hε, hε', fun l r hl hr => ?_⟩
  have hl' : StrictMono l := strictMono_of_deriv_pos hl.deriv_pos
  have hr' : StrictMono r := strictMono_of_deriv_pos hr.deriv_late_pos
  have h3 (t : ℝ) : foamSlice (Foam.stack G F) (l t) = foamSlice F t := by
    rw [foamSlice_stack_early ((hl.range_eq hε).subset (mem_range_self t))]
    refine h₁ ε ((min_le_left _ _).trans (min_le_left _ _)) hε' (fun t => 2 * l t)
      (fun s t h => ?_) (fun t ht => ?_) t
    · linarith [hl' h]
    · linarith [hl.eq_half ht]
  have h4 (t : ℝ) : foamSlice (Foam.stack G F) (r t) = foamSlice G t := by
    rw [foamSlice_stack_late ((hr.range_late hε).subset (mem_range_self t))]
    refine h₂ ε ((min_le_left _ _).trans (min_le_right _ _)) hε' (fun t => 2 * r t - 1)
      (fun s t h => ?_) (fun t ht => ?_) t
    · linarith [hr' h]
    · linarith [hr.late_eq_half ht]
  obtain ⟨ρ, hρ, hρl, hρr, hρ0⟩ := exists_joined hε hl hr hρ₁.1 hρ₂.1 hρ₁.2.2.2.1 hρ₂.2.2.1
  have h5 (s : ℝ) : (∃ t, l t = s) ∨ s = 1 / 2 ∨ ∃ t, r t = s := by
    rcases lt_trichotomy s (1 / 2) with hs | hs | hs
    exacts [.inl ((hl.range_eq hε).superset hs), .inr (.inl hs),
      .inr (.inr ((hr.range_late hε).superset hs))]
  have h6 (Q : Set Space → ℝ → Set ThreeSphere) :
      IsStacked l r (1 / 2) {p | p.2 ∈ Q (foamSlice F p.1) (ρ₁ p.1)} (Q K₁.carrier r₁)
        {p | p.2 ∈ Q (foamSlice G p.1) (ρ₂ p.1)}
          {p | p.2 ∈ Q (foamSlice (Foam.stack G F) p.1) (ρ p.1)} := by
    refine ⟨?_, ?_, ?_⟩
    · ext p
      simp [h3, hρl]
    · ext p
      simp [h4, hρr]
    · ext p
      simp only [mem_ofPred_eq, foamSlice_stack_half, hρ0]
  refine ⟨ρ, ⟨hρ, fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s x hx => ?_⟩,
    h6 fun X a => toSphere '' X ∪ fromInfinity '' hopfLink a, h6 fun _ => markedBall,
      h6 fun _ => hopfArc⟩
  · rcases h5 s with ⟨t, rfl⟩ | rfl | ⟨t, rfl⟩
    · exact hρl t ▸ hρ₁.2.1 t
    · rw [hρ0, ← hρ₁.2.2.2.1 1 le_rfl]
      exact hρ₁.2.1 1
    · exact hρr t ▸ hρ₂.2.1 t
  · rw [← hl.eq_self hs, hρl, hρ₁.2.2.1 s hs]
  · rw [← hr.late_eq_self hs, hρr, hρ₂.2.2.2.1 s hs]
  · replace hx : x ∈ foamSlice (Foam.stack G F) s := .inl hx
    rcases h5 s with ⟨t, rfl⟩ | rfl | ⟨t, rfl⟩
    · rw [h3] at hx
      exact hρl t ▸ toSphere_notMem hρ₁ hx
    · rw [foamSlice_stack_half, ← foamSlice_of_one_lt (F := F) one_lt_two] at hx
      rw [hρ0, ← hρ₁.2.2.2.1 2 one_le_two]
      exact toSphere_notMem hρ₁ hx
    · rw [h4] at hx
      exact hρr t ▸ toSphere_notMem hρ₂ hx

end FurtherProofs.FoamMaps
