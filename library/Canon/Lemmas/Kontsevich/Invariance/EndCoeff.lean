/-
The variation of the Kontsevich integral in the time: the two chords at a cut-off critical point.
-/
import Canon.Lemmas.Kontsevich.Invariance.TruncRegular
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The coefficients of the two chords at a cut-off critical point

Along a family of pictures of Morse knots whose critical levels stay pairwise different, cut off
at the distance `η` from the critical levels, the boundary terms of the variation in the time
come in pairs: at the cut-off level of the critical point number `e`, a chord from another edge
`g` may end on the edge `e` or on the edge after it.  The two positions are `f (-√η)` and
`f (√η)` in the chart `f` of the critical point, so the coefficients of the two chords differ by
at most a constant times `√η`.  This is `PictureFamily.IsMorseLikeOn.exists_endCoeff_sub_le`.

## Main results

* `exists_lipschitz_of_contDiffOn`: a smooth map is Lipschitz with a Lipschitz derivative on a
  compact convex set.
* `exists_pos_forall_le_near_slice`: a continuous function that is positive on a compact slice
  is bounded below near the slice.
* `PictureFamily.IsMorseLikeOn.exists_tipLevel_margin`: an edge that lives at the level of a
  critical point has its ends at a fixed distance from that level.
* `PictureFamily.IsMorseLikeOn.exists_endCoeff_sub_le`: the estimate.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The difference of two quotients of complex numbers whose denominators are at least `d` in
norm is bounded by the differences of the numerators and of the denominators. -/
theorem norm_div_sub_div_le {N₁ N₂ D₁ D₂ : ℂ} {d : ℝ} (hd : 0 < d) (h₁ : d ≤ ‖D₁‖)
    (h₂ : d ≤ ‖D₂‖) :
    ‖N₁ / D₁ - N₂ / D₂‖ ≤ ‖N₁ - N₂‖ / d + ‖N₂‖ * ‖D₂ - D₁‖ / d ^ 2 := by
  have hD₁ : D₁ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h₁; linarith
  have hD₂ : D₂ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h₂; linarith
  have e : N₁ / D₁ - N₂ / D₂ = (N₁ - N₂) / D₁ + N₂ * (D₂ - D₁) / (D₁ * D₂) := by
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd h₁
  · rw [norm_div, norm_mul, norm_mul]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [pow_two]
    exact mul_le_mul h₁ h₂ hd.le (hd.le.trans h₁)

/-- A map that is smooth on an open set is Lipschitz on every compact convex subset, and so is
its derivative, which is bounded there. -/
theorem exists_lipschitz_of_contDiffOn {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : E → G} {U S : Set E} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hS : IsCompact S) (hconv : Convex ℝ S) (hSU : S ⊆ U) :
    ∃ C : ℝ, (∀ x ∈ S, ‖fderiv ℝ Φ x‖ ≤ C) ∧ (∀ x ∈ S, ∀ y ∈ S, ‖Φ y - Φ x‖ ≤ C * ‖y - x‖) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ≤ C * ‖y - x‖ := by
  have h1 : ContinuousOn (fderiv ℝ Φ) U := hΦ.continuousOn_fderiv_of_isOpen hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ Φ) U := hΦ.fderiv_of_isOpen hU (by simp)
  have h3 : ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) U := h2.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn (h1.mono hSU)
  obtain ⟨C₂, hC₂⟩ :=
    hS.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ Φ)) (h3.mono hSU)
  refine ⟨max C₁ C₂, fun x hx => (hC₁ x hx).trans (le_max_left _ _), fun x hx y hy => ?_,
    fun x hx y hy => ?_⟩
  · have := hconv.norm_image_sub_le_of_norm_fderiv_le (f := Φ) (𝕜 := ℝ)
      (fun z hz => (hΦ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hSU hz)))
      hC₁ hx hy
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have := hconv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ Φ) (𝕜 := ℝ)
      (fun z hz => (h2.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hSU hz)))
      hC₂ hx hy
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- A function that is continuous on the product of a compact set with an interval `[0, η₁]` and
positive on the slice at `0` is bounded below by a positive constant on a thinner product. -/
theorem exists_pos_forall_le_near_slice {K : Set ℝ} (hK : IsCompact K) {η₁ : ℝ}
    (hη₁ : 0 < η₁) {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (K ×ˢ Icc 0 η₁))
    (hpos : ∀ u ∈ K, 0 < φ (u, 0)) :
    ∃ d η₀ : ℝ, 0 < d ∧ 0 < η₀ ∧ η₀ ≤ η₁ ∧ ∀ u ∈ K, ∀ η ∈ Icc 0 η₀, d ≤ φ (u, η) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, η₁, one_pos, hη₁, le_rfl, by simp⟩
  have hprod : IsCompact (K ×ˢ Icc (0 : ℝ) η₁) := hK.prod isCompact_Icc
  have hslice : ContinuousOn (fun u : ℝ => φ (u, 0)) K :=
    hφ.comp (by fun_prop) fun u hu => ⟨hu, left_mem_Icc.2 hη₁.le⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hne hslice
  have hm : 0 < φ (u₀, 0) := hpos u₀ hu₀
  set d : ℝ := φ (u₀, 0) / 2 with hd
  set T : Set (ℝ × ℝ) := (K ×ˢ Icc (0 : ℝ) η₁) ∩ φ ⁻¹' Iic d with hT
  have hTc : IsCompact T :=
    hprod.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed hprod.isClosed isClosed_Iic)
      inter_subset_left
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨d, η₁, by positivity, hη₁, le_rfl, fun u hu η hη => ?_⟩
    by_contra hlt
    have : (u, η) ∈ T := ⟨⟨hu, hη⟩, (not_le.1 hlt).le⟩
    rw [hTe] at this
    exact this
  · obtain ⟨p₀, hp₀, hp₀min⟩ := hTc.exists_isMinOn hTne continuous_snd.continuousOn
    have hp₀2 : 0 < p₀.2 := by
      rcases (hp₀.1.2.1 : (0 : ℝ) ≤ p₀.2).eq_or_lt with h0 | h0
      · exfalso
        have h1 : φ (u₀, 0) ≤ φ (p₀.1, 0) := hmin hp₀.1.1
        have h2 : φ p₀ ≤ d := hp₀.2
        have h3 : p₀ = (p₀.1, 0) := Prod.ext rfl h0.symm
        rw [h3] at h2
        rw [hd] at h2
        linarith
      · exact h0
    refine ⟨d, p₀.2 / 2, by positivity, by positivity, by linarith [hp₀.1.2.2], ?_⟩
    intro u hu η hη
    by_contra hlt
    have hmem : (u, η) ∈ T :=
      ⟨⟨hu, hη.1, by linarith [hη.2, hp₀.1.2.2]⟩, (not_le.1 hlt).le⟩
    have : p₀.2 ≤ η := hp₀min hmem
    linarith [hη.2]

namespace PictureFamily

variable {F : PictureFamily} {Λ : Set ℝ}

/-- The level of a critical point of the picture at a time is the upper end of its edge if the
edge is ascending and the lower end if not. -/
theorem tipLevel_pic (F : PictureFamily) (e : Fin F.c) (u : ℝ) :
    (F.pic u).tipLevel e = if F.up e then F.hi e u else F.lo e u :=
  rfl

/-- The levels of the critical points of a family of pictures of Morse knots are smooth in the
time. -/
theorem IsMorseLikeOn.contDiffOn_tipLevel (h : F.IsMorseLikeOn Λ) (e : Fin F.c) :
    ContDiffOn ℝ ∞ (fun u => (F.pic u).tipLevel e) Λ := by
  simp only [tipLevel_pic]
  split_ifs
  · exact h.smooth_hi e
  · exact h.smooth_lo e

/-- While the critical levels are pairwise different on a compact interval of times, an edge that
lives at the level of a critical point has its two ends at a fixed distance from that level. -/
theorem IsMorseLikeOn.exists_tipLevel_margin (h : F.IsMorseLikeOn Λ) {a b : ℝ}
    (hΛab : Icc a b ⊆ Λ) (hs : ∀ u ∈ Icc a b, F.IsStrictAt u) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ Icc a b, ∀ e g : Fin F.c,
      (F.pic u).Alive g ((F.pic u).tipLevel e) →
        F.lo g u + γ ≤ (F.pic u).tipLevel e ∧ (F.pic u).tipLevel e + γ ≤ F.hi g u := by
  obtain ⟨γ, hγ, hgap⟩ := h.exists_gap_tipLevel hΛab hs
  refine ⟨γ, hγ, fun u hu e g halive => ?_⟩
  have h1 : F.lo g u < (F.pic u).tipLevel e := halive.1
  have h2 : (F.pic u).tipLevel e < F.hi g u := halive.2
  obtain ⟨p, hp⟩ := h.exists_lo_eq_tipLevel g
  obtain ⟨p', hp'⟩ := h.exists_hi_eq_tipLevel g
  rw [hp u (hΛab hu)] at h1 ⊢
  rw [hp' u (hΛab hu)] at h2 ⊢
  have hpe : p ≠ e := fun heq => by rw [heq] at h1; exact lt_irrefl _ h1
  have hpe' : e ≠ p' := fun heq => by rw [← heq] at h2; exact lt_irrefl _ h2
  constructor
  · rcases hgap p e hpe with g1 | g1
    · exact g1 u hu
    · linarith [g1 u hu]
  · rcases hgap e p' hpe' with g1 | g1
    · exact g1 u hu
    · linarith [g1 u hu]

/-- For one critical point `e` and one other edge `g`: at the cut-off level of the critical
point the coefficients of the pairs `(e, g)` and `(succ e, g)` differ by at most `C √η`. -/
theorem IsMorseLikeOn.exists_endCoeff_sub_le_pair (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ)
    {a b : ℝ} (hΛab : Icc a b ⊆ Λ) (hs : ∀ u ∈ Icc a b, F.IsStrictAt u)
    (e g : Fin F.c) (hge : g ≠ e) (hgs : g ≠ finRotate F.c e) :
    ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, ∀ u ∈ Icc a b,
      (F.pic u).Alive g ((F.pic u).tipLevel e) →
      ‖(F.trunc η).endCoeff (e, g) (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u -
          (F.trunc η).endCoeff (finRotate F.c e, g)
            (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u‖ ≤ C * Real.sqrt η := by
  obtain ⟨f, δ, hδ, hf, hne, -⟩ := h.tips
  obtain ⟨γ, hγ, hmargin⟩ := h.exists_tipLevel_margin hΛab hs
  -- the level of the critical point and the cut-off level
  set tl : ℝ → ℝ := fun u => (F.pic u).tipLevel e with htl
  set σ : ℝ := if F.up e then 1 else -1 with hσ
  have hL : ∀ η x, (if F.up e then F.hi e x - η else F.lo e x + η) = tl x - σ * η := by
    intro η x
    simp only [htl, hσ, tipLevel_pic]
    split_ifs <;> ring
  have hσ1 : |σ| = 1 := by
    rw [hσ]
    split_ifs <;> simp
  have htls : ContDiffOn ℝ ∞ tl Λ := h.contDiffOn_tipLevel e
  have htlc : ContinuousOn tl Λ := htls.continuousOn
  obtain ⟨CL, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv tl)
    ((htls.continuousOn_deriv_of_isOpen hΛ (by simp)).mono hΛab)
  -- the chart at the critical point
  set fe : ℝ × ℝ → ℂ := fun p => f e p.1 p.2 with hfe
  have hUo : IsOpen (Λ ×ˢ (univ : Set ℝ)) := hΛ.prod isOpen_univ
  have hfes : ContDiffOn ℝ ∞ fe (Λ ×ˢ (univ : Set ℝ)) := (hf e).1
  obtain ⟨CA, hCA1, hCA2, hCA3⟩ := exists_lipschitz_of_contDiffOn hUo hfes
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc (-δ) δ))
    ((convex_Icc a b).prod (convex_Icc (-δ) δ)) (prod_mono hΛab (subset_univ _))
  -- the other edge
  set P : ℝ × ℝ → ℂ := fun p => F.pos g p.1 p.2 with hP
  set R : Set (ℝ × ℝ) := {p | p.1 ∈ Λ ∧ F.lo g p.1 < p.2 ∧ p.2 < F.hi g p.1} with hR
  have hRo : IsOpen R := h.isOpen_alive hΛ g
  have hPs : ContDiffOn ℝ ∞ P R := h.smooth g
  set K : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Icc a b ∧ F.lo g p.1 + γ / 2 ≤ p.2 ∧ p.2 ≤ F.hi g p.1 - γ / 2} with hK
  have hKR : K ⊆ R := fun p hp => ⟨hΛab hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hloc : ContinuousOn (F.lo g) (Icc a b) := (h.smooth_lo g).continuousOn.mono hΛab
  have hhic : ContinuousOn (F.hi g) (Icc a b) := (h.smooth_hi g).continuousOn.mono hΛab
  have hKc : IsCompact K := by
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hloc
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hhic
    have hs₀ : IsClosed (Icc a b ×ˢ (univ : Set ℝ)) := isClosed_Icc.prod isClosed_univ
    have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc a b ×ˢ (univ : Set ℝ)) (Icc a b) :=
      fun p hp => hp.1
    have c1 : IsClosed {p ∈ Icc a b ×ˢ (univ : Set ℝ) | F.lo g p.1 + γ / 2 ≤ p.2} :=
      hs₀.isClosed_le ((hloc.comp continuousOn_fst hfst).add continuousOn_const) continuousOn_snd
    have c2 : IsClosed {p ∈ Icc a b ×ˢ (univ : Set ℝ) | p.2 ≤ F.hi g p.1 - γ / 2} :=
      hs₀.isClosed_le continuousOn_snd ((hhic.comp continuousOn_fst hfst).sub continuousOn_const)
    have hKeq : K = {p ∈ Icc a b ×ˢ (univ : Set ℝ) | F.lo g p.1 + γ / 2 ≤ p.2} ∩
        {p ∈ Icc a b ×ˢ (univ : Set ℝ) | p.2 ≤ F.hi g p.1 - γ / 2} := by
      ext p
      constructor
      · intro hp
        exact ⟨⟨⟨hp.1, mem_univ _⟩, hp.2.1⟩, ⟨⟨hp.1, mem_univ _⟩, hp.2.2⟩⟩
      · intro hp
        exact ⟨hp.1.1.1, hp.1.2, hp.2.2⟩
    have hKcl : IsClosed K := hKeq ▸ c1.inter c2
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc a b ×ˢ Icc (-B₁) B₂)).of_isClosed_subset hKcl ?_
    · intro p hp
      have h1 := hB₁ p.1 hp.1
      have h2 := hB₂ p.1 hp.1
      rw [Real.norm_eq_abs] at h1 h2
      exact ⟨hp.1, by linarith [hp.2.1, neg_abs_le (F.lo g p.1)],
        by linarith [hp.2.2, le_abs_self (F.hi g p.1)]⟩
  obtain ⟨CP, hCP⟩ := hKc.exists_bound_of_continuousOn (f := fderiv ℝ P)
    ((hPs.continuousOn_fderiv_of_isOpen hRo (by simp)).mono hKR)
  -- the times at which the edge `g` lives at the level of the critical point
  set A : Set ℝ := {u | u ∈ Icc a b ∧ F.lo g u + γ ≤ tl u ∧ tl u + γ ≤ F.hi g u} with hA
  have hAc : IsCompact A := by
    have c1 : IsClosed {u ∈ Icc a b | F.lo g u + γ ≤ tl u} :=
      isClosed_Icc.isClosed_le (hloc.add continuousOn_const) (htlc.mono hΛab)
    have c2 : IsClosed {u ∈ Icc a b | tl u + γ ≤ F.hi g u} :=
      isClosed_Icc.isClosed_le ((htlc.mono hΛab).add continuousOn_const) hhic
    have hAeq : A = {u ∈ Icc a b | F.lo g u + γ ≤ tl u} ∩
        {u ∈ Icc a b | tl u + γ ≤ F.hi g u} := by
      ext u
      constructor
      · intro hu
        exact ⟨⟨hu.1, hu.2.1⟩, ⟨hu.1, hu.2.2⟩⟩
      · intro hu
        exact ⟨hu.1.1, hu.1.2, hu.2.2⟩
    exact isCompact_Icc.of_isClosed_subset (hAeq ▸ c1.inter c2) fun u hu => hu.1
  have hση : ∀ η : ℝ, 0 ≤ η → |σ * η| = η := fun η hη => by
    rw [abs_mul, hσ1, one_mul, abs_of_nonneg hη]
  have hmemK : ∀ u ∈ A, ∀ η ∈ Icc 0 (γ / 2), (u, tl u - σ * η) ∈ K := by
    intro u hu η hη
    have := abs_le.1 (hση η hη.1).le
    exact ⟨hu.1, by linarith [hu.2.1, hη.2, this.2], by linarith [hu.2.2, hη.2, this.1]⟩
  -- the denominators stay away from zero
  set φ : ℝ × ℝ → ℝ := fun q =>
    min ‖fe (q.1, -Real.sqrt q.2) - P (q.1, tl q.1 - σ * q.2)‖
      ‖fe (q.1, Real.sqrt q.2) - P (q.1, tl q.1 - σ * q.2)‖ with hφ
  have hφc : ContinuousOn φ (A ×ˢ Icc 0 (γ / 2)) := by
    have hAΛ : A ⊆ Λ := fun u hu => hΛab hu.1
    have hfec : ContinuousOn fe (Λ ×ˢ (univ : Set ℝ)) := hfes.continuousOn
    have c1 : ContinuousOn (fun q : ℝ × ℝ => fe (q.1, -Real.sqrt q.2)) (A ×ˢ Icc 0 (γ / 2)) :=
      hfec.comp (by fun_prop) fun q hq => ⟨hAΛ hq.1, mem_univ _⟩
    have c2 : ContinuousOn (fun q : ℝ × ℝ => fe (q.1, Real.sqrt q.2)) (A ×ˢ Icc 0 (γ / 2)) :=
      hfec.comp (by fun_prop) fun q hq => ⟨hAΛ hq.1, mem_univ _⟩
    have c3 : ContinuousOn (fun q : ℝ × ℝ => P (q.1, tl q.1 - σ * q.2))
        (A ×ˢ Icc 0 (γ / 2)) := by
      refine hPs.continuousOn.comp ?_ fun q hq => hKR (hmemK q.1 hq.1 q.2 hq.2)
      exact continuousOn_fst.prodMk
        (((htlc.mono hAΛ).comp continuousOn_fst fun q hq => hq.1).sub (by fun_prop))
    exact ContinuousOn.inf (c1.sub c3).norm (c2.sub c3).norm
  have hφpos : ∀ u ∈ A, 0 < φ (u, 0) := by
    intro u hu
    have halive : (F.pic u).Alive g ((F.pic u).tipLevel e) := by
      change F.lo g u < tl u ∧ tl u < F.hi g u
      exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
    have hne' := hne u (hΛab hu.1) e g hge hgs halive
    have : 0 < ‖f e u 0 - F.pos g u (tl u)‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne'))
    simp only [hφ, Real.sqrt_zero, neg_zero, mul_zero, sub_zero, hfe, hP, lt_min_iff]
    exact ⟨this, this⟩
  obtain ⟨d, η₁, hd, hη₁, hη₁γ, hlow⟩ :=
    exists_pos_forall_le_near_slice hAc (half_pos hγ) hφc hφpos
  refine ⟨2 * CA / d + (CA + CP * max 1 CL) * (2 * CA) / d ^ 2, min η₁ (δ ^ 2),
    lt_min hη₁ (by positivity), ?_⟩
  intro η hη u hu halive
  have hη0 : 0 < η := hη.1
  have hηη₁ : η < η₁ := hη.2.trans_le (min_le_left _ _)
  have hηδ : η < δ ^ 2 := hη.2.trans_le (min_le_right _ _)
  set v : ℝ := Real.sqrt η with hv
  have hv0 : 0 < v := Real.sqrt_pos.2 hη0
  have hvδ : v < δ := by
    rw [hv, ← Real.sqrt_sq hδ.le]
    exact Real.sqrt_lt_sqrt hη0.le hηδ
  have hv2 : v ^ 2 = η := Real.sq_sqrt hη0.le
  have huΛ : u ∈ Λ := hΛab hu
  have huA : u ∈ A := ⟨hu, hmargin u hu e g halive⟩
  have hηI : η ∈ Icc 0 (γ / 2) := ⟨hη0.le, hηη₁.le.trans hη₁γ⟩
  -- the positions of the two edges at the cut-off level are given by the chart
  have hpos : ∀ x ∈ Λ, F.pos e x (tl x - σ * η) = f e x (-v) ∧
      F.pos (finRotate F.c e) x (tl x - σ * η) = f e x v := by
    intro x hx
    have h1 := ((hf e).2 x hx).2.2 v ⟨hv0, hvδ⟩
    have h2 : (F.pic x).tipHeight e v = tl x - σ * η := by
      rw [← hL η x, ← hv2]
      rfl
    rwa [h2] at h1
  -- the derivative of the position of the other edge along the cut-off level
  have htld : HasDerivAt tl (deriv tl u) u :=
    ((htls.differentiableOn (by simp)).differentiableAt (hΛ.mem_nhds huΛ)).hasDerivAt
  have hcurve : HasDerivAt (fun x => (x, tl x - σ * η)) ((1 : ℝ), deriv tl u) u :=
    (hasDerivAt_id u).prodMk (htld.sub_const _)
  have hmemR : (u, tl u - σ * η) ∈ R := hKR (hmemK u huA η hηI)
  have hPd : HasFDerivAt P (fderiv ℝ P (u, tl u - σ * η)) (u, tl u - σ * η) :=
    ((hPs.differentiableOn (by simp)).differentiableAt (hRo.mem_nhds hmemR)).hasFDerivAt
  have hG : HasDerivAt (fun x => F.pos g x (tl x - σ * η))
      (fderiv ℝ P (u, tl u - σ * η) ((1 : ℝ), deriv tl u)) u :=
    HasFDerivAt.comp_hasDerivAt (l := P) u hPd hcurve
  -- the derivative of the chart in the time
  have hchart : ∀ s : ℝ,
      HasDerivAt (fun x => f e x s) (fderiv ℝ fe (u, s) ((1 : ℝ), (0 : ℝ))) u := by
    intro s
    have h1 : HasFDerivAt fe (fderiv ℝ fe (u, s)) (u, s) :=
      ((hfes.differentiableOn (by simp)).differentiableAt
        (hUo.mem_nhds ⟨huΛ, mem_univ _⟩)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := fe) u h1
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u s))
  set G' : ℂ := fderiv ℝ P (u, tl u - σ * η) ((1 : ℝ), deriv tl u) with hG'
  have hN : ∀ (e' : Fin F.c) (s : ℝ), (∀ x ∈ Λ, F.pos e' x (tl x - σ * η) = f e x s) →
      deriv (fun x => F.pos e' x (tl x - σ * η) - F.pos g x (tl x - σ * η)) u =
        fderiv ℝ fe (u, s) ((1 : ℝ), (0 : ℝ)) - G' := by
    intro e' s hes
    have heq : (fun x => F.pos e' x (tl x - σ * η) - F.pos g x (tl x - σ * η)) =ᶠ[nhds u]
        fun x => f e x s - F.pos g x (tl x - σ * η) := by
      filter_upwards [hΛ.mem_nhds huΛ] with x hx
      rw [hes x hx]
    rw [heq.deriv_eq]
    exact ((hchart s).sub hG).deriv
  have hLf : (fun x => if F.up e then F.hi e x - η else F.lo e x + η) =
      fun x => tl x - σ * η := funext (hL η)
  rw [hLf]
  show ‖deriv (fun x => F.pos e x (tl x - σ * η) - F.pos g x (tl x - σ * η)) u /
      (F.pos e u (tl u - σ * η) - F.pos g u (tl u - σ * η)) -
    deriv (fun x => F.pos (finRotate F.c e) x (tl x - σ * η) - F.pos g x (tl x - σ * η)) u /
      (F.pos (finRotate F.c e) u (tl u - σ * η) - F.pos g u (tl u - σ * η))‖ ≤ _
  rw [hN e (-v) fun x hx => (hpos x hx).1, hN (finRotate F.c e) v fun x hx => (hpos x hx).2,
    (hpos u huΛ).1, (hpos u huΛ).2]
  -- the estimates
  have hlow' := hlow u huA η ⟨hη0.le, hηη₁.le⟩
  have hd1 : d ≤ ‖f e u (-v) - F.pos g u (tl u - σ * η)‖ := hlow'.trans (min_le_left _ _)
  have hd2 : d ≤ ‖f e u v - F.pos g u (tl u - σ * η)‖ := hlow'.trans (min_le_right _ _)
  have hm1 : ((u, -v) : ℝ × ℝ) ∈ Icc a b ×ˢ Icc (-δ) δ := ⟨hu, by constructor <;> linarith⟩
  have hm2 : ((u, v) : ℝ × ℝ) ∈ Icc a b ×ˢ Icc (-δ) δ := ⟨hu, by constructor <;> linarith⟩
  have hdist : ‖((u, v) : ℝ × ℝ) - (u, -v)‖ = 2 * v := by
    rw [Prod.mk_sub_mk, sub_self, sub_neg_eq_add, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < v + v), max_eq_right (by linarith)]
    ring
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hNN : ‖(fderiv ℝ fe (u, -v) ((1 : ℝ), (0 : ℝ)) - G') -
      (fderiv ℝ fe (u, v) ((1 : ℝ), (0 : ℝ)) - G')‖ ≤ CA * (2 * v) := by
    have e1 : (fderiv ℝ fe (u, -v) ((1 : ℝ), (0 : ℝ)) - G') -
        (fderiv ℝ fe (u, v) ((1 : ℝ), (0 : ℝ)) - G') =
        -((fderiv ℝ fe (u, v) - fderiv ℝ fe (u, -v)) ((1 : ℝ), (0 : ℝ))) := by
      rw [sub_apply]
      ring
    rw [e1, norm_neg]
    refine ((fderiv ℝ fe (u, v) - fderiv ℝ fe (u, -v)).le_opNorm _).trans ?_
    rw [h10, mul_one, ← hdist]
    exact hCA3 _ hm1 _ hm2
  have hDD : ‖(f e u v - F.pos g u (tl u - σ * η)) -
      (f e u (-v) - F.pos g u (tl u - σ * η))‖ ≤ CA * (2 * v) := by
    have e1 : (f e u v - F.pos g u (tl u - σ * η)) - (f e u (-v) - F.pos g u (tl u - σ * η)) =
        fe (u, v) - fe (u, -v) := by
      simp only [hfe]
      ring
    rw [e1, ← hdist]
    exact hCA2 _ hm1 _ hm2
  have hCP0 : 0 ≤ CP := (norm_nonneg _).trans (hCP _ (hmemK u huA η hηI))
  have hG'n : ‖G'‖ ≤ CP * max 1 CL := by
    refine ((fderiv ℝ P (u, tl u - σ * η)).le_opNorm _).trans
      (mul_le_mul (hCP _ (hmemK u huA η hηI)) ?_ (norm_nonneg _) hCP0)
    rw [Prod.norm_def]
    exact max_le_max (by simp) (hCL u hu)
  have hN2 : ‖fderiv ℝ fe (u, v) ((1 : ℝ), (0 : ℝ)) - G'‖ ≤ CA + CP * max 1 CL := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hG'n)
    have := (fderiv ℝ fe (u, v)).le_opNorm ((1 : ℝ), (0 : ℝ))
    rw [h10, mul_one] at this
    exact this.trans (hCA1 _ hm2)
  refine (norm_div_sub_div_le hd hd1 hd2).trans ?_
  have t1 : ‖(fderiv ℝ fe (u, -v) ((1 : ℝ), (0 : ℝ)) - G') -
      (fderiv ℝ fe (u, v) ((1 : ℝ), (0 : ℝ)) - G')‖ / d ≤ CA * (2 * v) / d :=
    div_le_div_of_nonneg_right hNN hd.le
  have t2 : ‖fderiv ℝ fe (u, v) ((1 : ℝ), (0 : ℝ)) - G'‖ *
      ‖(f e u v - F.pos g u (tl u - σ * η)) - (f e u (-v) - F.pos g u (tl u - σ * η))‖ / d ^ 2 ≤
      (CA + CP * max 1 CL) * (CA * (2 * v)) / d ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul hN2 hDD (norm_nonneg _) ((norm_nonneg _).trans hN2)) (by positivity)
  calc _ ≤ CA * (2 * v) / d + (CA + CP * max 1 CL) * (CA * (2 * v)) / d ^ 2 := add_le_add t1 t2
    _ = (2 * CA / d + (CA + CP * max 1 CL) * (2 * CA) / d ^ 2) * v := by ring

/-- At the cut-off level of a critical point, the coefficients of the two pairs that join another
edge `g` to the two edges at the critical point differ by at most `C √η`, uniformly over a
compact interval of times on which the critical levels are pairwise different. -/
theorem IsMorseLikeOn.exists_endCoeff_sub_le (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {a b : ℝ}
    (_hab : a ≤ b) (hΛab : Icc a b ⊆ Λ) (hs : ∀ u ∈ Icc a b, F.IsStrictAt u) :
    ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, ∀ u ∈ Icc a b, ∀ e g : Fin F.c, g ≠ e →
      g ≠ finRotate F.c e → (F.pic u).Alive g ((F.pic u).tipLevel e) →
      ‖(F.trunc η).endCoeff (e, g) (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u -
          (F.trunc η).endCoeff (finRotate F.c e, g)
            (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u‖ ≤ C * Real.sqrt η := by
  have key : ∀ q : Fin F.c × Fin F.c, ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, ∀ u ∈ Icc a b,
      q.2 ≠ q.1 → q.2 ≠ finRotate F.c q.1 → (F.pic u).Alive q.2 ((F.pic u).tipLevel q.1) →
      ‖(F.trunc η).endCoeff (q.1, q.2)
            (fun x => if F.up q.1 then F.hi q.1 x - η else F.lo q.1 x + η) u -
          (F.trunc η).endCoeff (finRotate F.c q.1, q.2)
            (fun x => if F.up q.1 then F.hi q.1 x - η else F.lo q.1 x + η) u‖ ≤
        C * Real.sqrt η := by
    intro q
    by_cases h1 : q.2 = q.1
    · exact ⟨0, 1, one_pos, fun η _ u _ h' => absurd h1 h'⟩
    by_cases h2 : q.2 = finRotate F.c q.1
    · exact ⟨0, 1, one_pos, fun η _ u _ _ h' => absurd h2 h'⟩
    obtain ⟨C, η₀, hη₀, hC⟩ := h.exists_endCoeff_sub_le_pair hΛ hΛab hs q.1 q.2 h1 h2
    exact ⟨C, η₀, hη₀, fun η hη u hu _ _ => hC η hη u hu⟩
  choose C η₀ hη₀ hC using key
  obtain ⟨η', hη', hle⟩ := Finite.exists_pos_forall_le hη₀
  obtain ⟨C', hC'⟩ := Finite.exists_le C
  refine ⟨C', η', hη', fun η hη u hu e g hge hgs halive => ?_⟩
  exact (hC (e, g) η ⟨hη.1, hη.2.trans_le (hle (e, g))⟩ u hu hge hgs halive).trans
    (mul_le_mul_of_nonneg_right (hC' (e, g)) (Real.sqrt_nonneg η))

end PictureFamily

end Invariance

end Kontsevich

end

