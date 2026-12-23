/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Shear
import Canon.Lemmas.Topology.AlexanderStar
import Canon.RibbonGraph.Boundary

/-!
# Isotopies of the plane for bijections of the unit square

A bijection of the unit square that keeps its edges is the end of an isotopy of the plane that keeps
the square.  On the lines above and below the square it is a shear.

## Main result

* `FurtherTheorems.GraphHQFT.Thickening.exists_squareIsotopy`: the isotopy.

Route: shears along the edges, then Alexander's trick.
-/

open Set Function Topology RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The extension by the identity of an increasing bijection of the unit interval. -/
theorem exists_edge {k : ℝ → ℝ} (hk : ContinuousOn k (Icc 0 1)) (hi : InjOn k (Icc 0 1))
    (h₀ : k 0 = 0) (h₁ : k 1 = 1) : ∃ h : ℝ → ℝ, Continuous h ∧ StrictMono h ∧
      (∀ s ∉ Ioo (0 : ℝ) 1, h s = s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, h s = k s := by
  have hm : StrictMonoOn k (Icc 0 1) :=
    hk.strictMonoOn_of_injOn_Icc zero_le_one (by rw [h₀, h₁]; exact zero_le_one) hi
  set c : ℝ → ℝ := fun s => max 0 (min 1 s) with hc
  have hcI : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : Continuous c := by fun_prop
  have hc₀ : ∀ s ≤ 0, c s = 0 := fun s hs => max_eq_left ((min_le_right _ _).trans hs)
  have hc₁ : ∀ s ≥ 1, c s = 1 := fun s hs => by
    simp only [hc]
    rw [min_eq_left hs, max_eq_right zero_le_one]
  have hc' : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs => by
    simp only [hc]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  refine ⟨fun s => k (c s) + (s - c s), (hk.comp_continuous hcc hcI).add (continuous_id.sub hcc),
    fun s t hst => ?_, fun s hs => ?_, fun s hs => by simp only [hc' s hs, sub_self, add_zero]⟩
  · have h₂ : c s ≤ c t := max_le_max le_rfl (min_le_min le_rfl hst.le)
    have h₃ : c t - c s ≤ t - s := by
      have h : |c t - c s| ≤ |t - s| :=
        (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp)
          ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)] at h
      exact h
    rcases h₂.eq_or_lt with heq | hlt
    · simp only [heq]
      linarith
    · have := hm (hcI s) (hcI t) hlt
      simp only
      linarith
  · rcases le_or_gt s 0 with h | h
    · simp only [hc₀ s h, h₀]
      ring
    · have h' : 1 ≤ s := by
        by_contra hlt
        exact hs ⟨h, not_le.1 hlt⟩
      simp only [hc₁ s h', h₁]
      ring

theorem shear_fst_mem_iff {η : ℝ} {h₀ h₁ : ℝ → ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hm₀ : StrictMono h₀) (hm₁ : StrictMono h₁) (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s)
    (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x : ℝ × ℝ) :
    ((shear η h₀ h₁ u x).1 ∈ Icc (0 : ℝ) 1 ↔ x.1 ∈ Icc (0 : ℝ) 1) ∧
      ((shear η h₀ h₁ u x).1 ∈ Ioo (0 : ℝ) 1 ↔ x.1 ∈ Ioo (0 : ℝ) 1) := by
  have hm := strictMono_shear hη hη' hm₀ hm₁ hu x.2
  have hfix : ∀ s ∉ Ioo (0 : ℝ) 1, (shear η h₀ h₁ u (s, x.2)).1 = s := fun s hs => by
    rw [shear_of_fixed (hi₀ s hs) (hi₁ s hs)]
  have h0 := hfix 0 (by simp)
  have h1 := hfix 1 (by simp)
  have e : (x.1, x.2) = x := rfl
  constructor
  · refine and_congr ?_ ?_
    · conv_lhs => rw [← h0]
      exact hm.le_iff_le (a := 0) (b := x.1)
    · conv_lhs => rw [← h1]
      exact hm.le_iff_le (a := x.1) (b := 1)
  · refine and_congr ?_ ?_
    · conv_lhs => rw [← h0]
      exact hm.lt_iff_lt (a := 0) (b := x.1)
    · conv_lhs => rw [← h1]
      exact hm.lt_iff_lt (a := x.1) (b := 1)

theorem shear_level {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (h : Bool → ℝ → ℝ) (e : Bool) (s : ℝ) :
    shear η (h false) (h true) 1 (s, level e) = (h e s, level e) := by
  have h₁ : hat η 1 = 0 := hat_of_le hη (by rw [abs_one]; linarith)
  have h₂ : hat η (-1) = 0 := hat_of_le hη (by rw [abs_neg, abs_one]; linarith)
  cases e <;> simp [shear, level, hat_zero, h₁, h₂]

theorem exists_eq_level {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ∉ Ioo (0 : ℝ) 1) :
    ∃ e, t = level e := by
  rcases ht.1.eq_or_lt with h | h
  · exact ⟨false, by simp [level, ← h]⟩
  · exact ⟨true, by simpa [level] using le_antisymm ht.2 (not_lt.1 fun h' => ht' ⟨h, h'⟩)⟩

/-- **Isotopies for bijections of the unit square** that keep the edges. -/
theorem exists_squareIsotopy {α : ℝ × ℝ → ℝ × ℝ} (hα : ContinuousOn α unitSquare)
    (hb : BijOn α unitSquare unitSquare)
    (hh : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (α (s, level e)).2 = level e)
    (hv : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (α (level e, t)).1 = level e) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) :
    ∃ F : I → ℝ × ℝ → ℝ × ℝ, Continuous (fun p : I × ℝ × ℝ => F p.1 p.2) ∧
      (∀ u, IsHomeomorph (F u)) ∧ (∀ x, F 0 x = x) ∧ EqOn (F 1) α unitSquare ∧
      (∀ u x, F u x ∈ unitSquare ↔ x ∈ unitSquare) ∧
      (∀ u, ∀ x ∉ Icc (-η) (1 + η) ×ˢ Icc (-η) (1 + η), F u x = x) ∧
      ∀ u : I, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∉ Ioo (0 : ℝ) 1, F u (s, t) =
        (s + u * (hat η t * ((α (s, 0)).1 - s) + hat η (t - 1) * ((α (s, 1)).1 - s)), t) := by
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hlev' : ∀ e, level e ∉ Ioo (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hh' : ∀ e, ∃ h : ℝ → ℝ, Continuous h ∧ StrictMono h ∧ (∀ s ∉ Ioo (0 : ℝ) 1, h s = s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, h s = (α (s, level e)).1 := fun e => by
    refine exists_edge (continuous_fst.comp_continuousOn (hα.comp (by fun_prop)
      fun s hs => ⟨hs, hlev e⟩)) (fun s hs s' hs' h => ?_) (hv false _ (hlev e))
        (hv true _ (hlev e))
    have := hb.injOn (x₁ := (s, level e)) (x₂ := (s', level e)) ⟨hs, hlev e⟩ ⟨hs', hlev e⟩
      (Prod.ext h ((hh e s hs).trans (hh e s' hs').symm))
    exact (Prod.ext_iff.1 this).1
  have hv' : ∀ e, ∃ v : ℝ → ℝ, Continuous v ∧ StrictMono v ∧ (∀ s ∉ Ioo (0 : ℝ) 1, v s = s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, v s = (α (level e, s)).2 := fun e => by
    refine exists_edge (continuous_snd.comp_continuousOn (hα.comp (by fun_prop)
      fun s hs => ⟨hlev e, hs⟩)) (fun s hs s' hs' h => ?_) (hh false _ (hlev e))
        (hh true _ (hlev e))
    have := hb.injOn (x₁ := (level e, s)) (x₂ := (level e, s')) ⟨hlev e, hs⟩ ⟨hlev e, hs'⟩
      (Prod.ext ((hv e s hs).trans (hv e s' hs').symm) h)
    exact (Prod.ext_iff.1 this).2
  choose h hc hm hi hα₁ using hh'
  choose v hvc hvm hvi hα₂ using hv'
  -- the shears
  set S : ℝ → ℝ × ℝ → ℝ × ℝ := shear η (h false) (h true) with hS
  set V : ℝ → ℝ × ℝ → ℝ × ℝ := fun u x => (shear η (v false) (v true) u x.swap).swap with hV
  have hSh : ∀ u ∈ Icc (0 : ℝ) 1, IsHomeomorph (S u) := fun u hu =>
    isHomeomorph_shear hη hη' (hm _) (hm _) (hc _) (hc _) (hi _) (hi _) hu
  have hVh : ∀ u ∈ Icc (0 : ℝ) 1, IsHomeomorph (V u) := fun u hu =>
    ((Homeomorph.prodComm ℝ ℝ).isHomeomorph.comp (isHomeomorph_shear hη hη' (hvm _) (hvm _) (hvc _)
      (hvc _) (hvi _) (hvi _) hu)).comp (Homeomorph.prodComm ℝ ℝ).isHomeomorph
  have hSm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ((S u x).1 ∈ Icc (0 : ℝ) 1 ↔ x.1 ∈ Icc (0 : ℝ) 1) ∧
      ((S u x).1 ∈ Ioo (0 : ℝ) 1 ↔ x.1 ∈ Ioo (0 : ℝ) 1) := fun u hu =>
    shear_fst_mem_iff hη hη' (hm _) (hm _) (hi _) (hi _) hu
  have hVm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ((V u x).2 ∈ Icc (0 : ℝ) 1 ↔ x.2 ∈ Icc (0 : ℝ) 1) ∧
      ((V u x).2 ∈ Ioo (0 : ℝ) 1 ↔ x.2 ∈ Ioo (0 : ℝ) 1) := fun u hu x =>
    shear_fst_mem_iff hη hη' (hvm _) (hvm _) (hvi _) (hvi _) hu x.swap
  have hS2 : ∀ u x, (S u x).2 = x.2 := fun u x => rfl
  have hV1 : ∀ u x, (V u x).1 = x.1 := fun u x => rfl
  set E : ℝ → ℝ × ℝ → ℝ × ℝ := fun u x => V u (S u x) with hE
  have hEh : ∀ u ∈ Icc (0 : ℝ) 1, IsHomeomorph (E u) := fun u hu => (hVh u hu).comp (hSh u hu)
  have hEm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (E u x ∈ unitSquare ↔ x ∈ unitSquare) ∧
      (E u x ∈ openSquare ↔ x ∈ openSquare) := fun u hu x => by
    simp only [hE, unitSquare, openSquare, mem_prod, hV1, (hSm u hu x).1, (hSm u hu x).2,
      (hVm u hu (S u x)).1, (hVm u hu (S u x)).2, hS2, and_self]
  have hEc : Continuous fun p : ℝ × ℝ × ℝ => E p.1 p.2 := by
    have h₁ := continuous_shear η (hc false) (hc true)
    have h₂ := continuous_shear η (hvc false) (hvc true)
    exact continuous_swap.comp (h₂.comp (f := fun p : ℝ × ℝ × ℝ => (p.1, (S p.1 p.2).swap))
      (continuous_fst.prodMk (continuous_swap.comp h₁)))
  -- the edges
  have hedge : ∀ x ∈ unitSquare, x ∉ openSquare → E 1 x = α x := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ hx
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · obtain ⟨e, rfl⟩ := exists_eq_level hs fun hs' => hx ⟨hs', ht'⟩
      have h₁ : S 1 (level e, t) = (level e, t) :=
        shear_of_fixed (hi _ _ (hlev' e)) (hi _ _ (hlev' e))
      simp only [hE, h₁, hV, Prod.swap_prod_mk, shear_level hη hη' v]
      exact Prod.ext (hv e t ht).symm (hα₂ e t ht)
    · obtain ⟨e, rfl⟩ := exists_eq_level ht ht'
      simp only [hE, hS, shear_level hη hη' h, hV, Prod.swap_prod_mk]
      rw [shear_of_fixed (hvi _ _ (hlev' e)) (hvi _ _ (hlev' e))]
      exact Prod.ext (hα₁ e s hs) (hh e s hs).symm
  have h01 : ((0 : ℝ) ∈ Icc (0 : ℝ) 1) ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hbox : IsCompact (Icc (-η) (1 + η) ×ˢ Icc (-η) (1 + η)) := isCompact_Icc.prod isCompact_Icc
  have hI : Icc (0 : ℝ) 1 ⊆ Icc (-η) (1 + η) := Icc_subset_Icc (by linarith) (by linarith)
  have hO : openSquare ⊆ Icc (-η) (1 + η) ×ˢ Icc (-η) (1 + η) :=
    prod_mono (Ioo_subset_Icc_self.trans hI) (Ioo_subset_Icc_self.trans hI)
  have hEout : ∀ u, ∀ x ∉ Icc (-η) (1 + η) ×ˢ Icc (-η) (1 + η), E u x = x := fun u x hx => by
    have h₁ : S u x = x := shear_of_notMem hη (hi _) (hi _) fun h => hx ⟨hI h.1, h.2⟩
    have h₂ : shear η (v false) (v true) u x.swap = x.swap :=
      shear_of_notMem hη (hvi _) (hvi _) fun h => hx ⟨h.2, hI h.1⟩
    simp only [hE, h₁, hV, h₂, Prod.swap_swap]
  -- the bijection of the square, extended by the shears
  classical
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun x => if x ∈ unitSquare then α x else E 1 x with hΨ
  have hΨE : ∀ x ∉ openSquare, Ψ x = E 1 x := fun x hx => by
    simp only [hΨ]
    split_ifs with h'
    · exact (hedge x h' hx).symm
    · rfl
  have hOS : openSquare ⊆ unitSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hΨc : Continuous Ψ := by
    have hu : (univ : Set (ℝ × ℝ)) = unitSquare ∪ openSquareᶜ :=
      (eq_univ_of_forall fun x => (em (x ∈ openSquare)).imp (fun h => hOS h) id).symm
    rw [← continuousOn_univ, hu]
    refine ContinuousOn.union_of_isClosed (hα.congr fun x hx => if_pos hx)
      (((hEh 1 h01.2).continuous.continuousOn).congr hΨE) (isClosed_Icc.prod isClosed_Icc)
      (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl
  have hΨb : Bijective Ψ := by
    have hin : ∀ x ∈ unitSquare, Ψ x = α x := fun x hx => if_pos hx
    have hout : ∀ x ∉ unitSquare, Ψ x = E 1 x := fun x hx => if_neg hx
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ unitSquare <;> by_cases hy : y ∈ unitSquare
      · rw [hin x hx, hin y hy] at hxy
        exact hb.injOn hx hy hxy
      · rw [hin x hx, hout y hy] at hxy
        exact absurd ((hEm 1 h01.2 y).1.1 (hxy ▸ hb.mapsTo hx)) hy
      · rw [hout x hx, hin y hy] at hxy
        exact absurd ((hEm 1 h01.2 x).1.1 (hxy ▸ hb.mapsTo hy)) hx
      · rw [hout x hx, hout y hy] at hxy
        exact (hEh 1 h01.2).injective hxy
    · by_cases hy : y ∈ unitSquare
      · obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
        exact ⟨x, hin x hx⟩
      · obtain ⟨x, rfl⟩ := (hEh 1 h01.2).surjective y
        exact ⟨x, hout x fun hx => hy ((hEm 1 h01.2 x).1.2 hx)⟩
  have hΨh : IsHomeomorph Ψ := isHomeomorph_of_forall_notMem hΨc hΨb hbox fun x hx => by
    rw [hΨE x fun h => hx (hO h), hEout 1 x hx]
  obtain ⟨A, hA₀, hA₁, hAh, hA⟩ := Homeomorph.exists_isotopy_of_starConvex (A := openSquare)
    (c := (1 / 2, 1 / 2))
    (((convex_Ioo 0 1).prod (convex_Ioo 0 1)).starConvex (by norm_num [openSquare]))
    (Metric.isBounded_Ioo 0 1 |>.prod (Metric.isBounded_Ioo 0 1))
    ((hEh 1 h01.2).homeomorph.symm.trans hΨh.homeomorph) fun x hx => by
      have h₁ : E 1 ((hEh 1 h01.2).homeomorph.symm x) = x :=
        (hEh 1 h01.2).homeomorph.apply_symm_apply x
      have h₂ := hΨE ((hEh 1 h01.2).homeomorph.symm x) fun h =>
        hx (h₁ ▸ (hEm 1 h01.2 _).2.2 h)
      exact h₂.trans h₁
  refine ⟨fun u x => A (u, E u x), A.continuous.comp (continuous_fst.prodMk (hEc.comp
    (f := fun p : I × ℝ × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop))),
    fun u => (hAh u).comp (hEh u u.2), fun x => ?_, fun x hx => ?_, fun u x => ?_,
    fun u x hx => ?_, fun u s hs t ht => ?_⟩
  · simp only [Icc.coe_zero, hA₀]
    simp [hE, hS, hV, shear]
  · simp only [Icc.coe_one, hA₁]
    have h₁ : (hEh 1 h01.2).homeomorph.symm (E 1 x) = x :=
      (hEh 1 h01.2).homeomorph.symm_apply_apply x
    change Ψ ((hEh 1 h01.2).homeomorph.symm (E 1 x)) = α x
    rw [h₁]
    exact if_pos hx
  · rw [← (hEm u u.2 x).1]
    by_cases h : E u x ∈ openSquare
    · refine iff_of_true (hOS (by_contra fun h' => h' ?_)) (hOS h)
      exact mem_of_eq_of_mem ((hAh u).injective (hA u _ h')) h
    · simp only [hA u _ h]
  · simp only [hEout u x hx]
    exact hA u x fun h => hx (hO h)
  · have h₁ : E u (s, t) = S u (s, t) := by
      simp only [hE, hV, hS, shear, Prod.swap_prod_mk, hvi _ t ht]
      simp
    have h₂ : E u (s, t) ∉ openSquare := by
      rw [h₁]
      exact fun h => ht h.2
    simp only [hA u _ h₂]
    rw [h₁]
    simp only [hS, shear, hα₁ _ s hs]
    rfl

end FurtherTheorems.GraphHQFT.Thickening

end
