/-
A product neighbourhood of a band between two levels of a regular family of pictures.
-/
import Canon.Lemmas.Kontsevich.Invariance.Levels

/-!
# Product neighbourhoods of bands

Near a parameter `ξ` of a regular family of pictures with levels, the band of heights between
two levels lies in a product of two open intervals on which the edges that live throughout the
band have smooth and pairwise distinct positions.

## Main results

* `PictureFamily.IsRegularOn.exists_band_nhd`: the product neighbourhood of a band.
-/

open scoped ContDiff

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable {Q : PictureFamily} {U : Set ℝ}

variable {n : ℕ} {lev : Fin n → ℝ → ℝ} {top bot : Fin Q.c → Fin n}

/-- An open interval around a closed interval lies in any open set that contains the closed
interval, if it is thin enough. -/
theorem exists_Ioo_subset_of_Icc_subset {a b : ℝ} (hab : a ≤ b) {v : Set ℝ} (hv : IsOpen v)
    (h : Icc a b ⊆ v) : ∃ δ > 0, Ioo (a - δ) (b + δ) ⊆ v := by
  obtain ⟨δ, hδ, hδv⟩ := isCompact_Icc.exists_thickening_subset_open hv h
  refine ⟨δ, hδ, fun t ht => hδv (Metric.mem_thickening_iff.2
    ⟨max a (min t b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩)⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total t a with h1 | h1
  · rw [max_eq_left ((min_le_left _ _).trans h1)]
    constructor <;> linarith [ht.1]
  · rcases le_total t b with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1]
      constructor <;> linarith
    · rw [min_eq_right h2, max_eq_right hab]
      constructor <;> linarith [ht.2]

/-- At a parameter `ξ`, the band between two levels `j` below `i` lies in the closed interval
of heights of every edge that lives throughout the band. -/
theorem HasLevelsOn.Icc_lev_subset (hl : Q.HasLevelsOn U lev top bot) {ξ : ℝ} (hξ : ξ ∈ U)
    {i j : Fin n} {e : Fin Q.c} (h1 : top e ≤ i) (h2 : j ≤ bot e) :
    Icc (lev j ξ) (lev i ξ) ⊆ Icc (Q.lo e ξ) (Q.hi e ξ) := by
  rw [hl.lo_eq ξ hξ e, hl.hi_eq ξ hξ e]
  exact Set.Icc_subset_Icc (hl.lev_anti ξ hξ h2) (hl.lev_anti ξ hξ h1)

/-- Near a parameter `ξ`, the band between two levels `j` below `i` lies in a product of two
open intervals on which the edges that live throughout the band are smooth and at pairwise
distinct positions. -/
theorem IsRegularOn.exists_band_nhd (h : Q.IsRegularOn U) (hl : Q.HasLevelsOn U lev top bot)
    (hU : IsOpen U) {ξ : ℝ} (hξ : ξ ∈ U) {i j : Fin n} (hij : i ≤ j) :
    ∃ Λ I : Set ℝ, IsOpen Λ ∧ IsOpen I ∧ Convex ℝ Λ ∧ Convex ℝ I ∧ ξ ∈ Λ ∧ Λ ⊆ U ∧
      (∀ x ∈ Λ, lev i x ∈ I ∧ lev j x ∈ I) ∧
      (∀ e, top e ≤ i → j ≤ bot e →
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q.pos e p.1 p.2) (Λ ×ˢ I)) ∧
      ∀ e f, e ≠ f → top e ≤ i → j ≤ bot e → top f ≤ i → j ≤ bot f →
        ∀ x ∈ Λ, ∀ t ∈ I, Q.pos e x t ≠ Q.pos f x t := by
  choose V hVo hVsub hVsm using h.smooth
  have hab : lev j ξ ≤ lev i ξ := hl.lev_anti ξ hξ hij
  -- the edges that live throughout the band, and the pairs of distinct such edges
  set S : Set (Fin Q.c) := {e | top e ≤ i ∧ j ≤ bot e} with hS
  set T : Set (Fin Q.c × Fin Q.c) := {q | q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ q.2} with hT
  -- the open set on which the two edges of a pair are smooth and at distinct positions
  set W : Fin Q.c × Fin Q.c → Set (ℝ × ℝ) := fun q => (V q.1 ∩ V q.2) ∩
    (fun p : ℝ × ℝ => Q.pos q.1 p.1 p.2 - Q.pos q.2 p.1 p.2) ⁻¹' {0}ᶜ with hW
  have hWo : ∀ q, IsOpen (W q) := fun q =>
    (((hVsm q.1).continuousOn.mono inter_subset_left).sub
      ((hVsm q.2).continuousOn.mono inter_subset_right)).isOpen_inter_preimage
        ((hVo q.1).inter (hVo q.2)) isOpen_compl_singleton
  set O : Set (ℝ × ℝ) := (⋂ e ∈ S, V e) ∩ ⋂ q ∈ T, W q with hO
  have hOo : IsOpen O := ((Set.toFinite S).isOpen_biInter fun e _ => hVo e).inter
    ((Set.toFinite T).isOpen_biInter fun q _ => hWo q)
  have hKO : ({ξ} : Set ℝ) ×ˢ Icc (lev j ξ) (lev i ξ) ⊆ O := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain rfl : x = ξ := hx
    have hV : ∀ e ∈ S, (x, t) ∈ V e := fun e he =>
      hVsub e ⟨hξ, hl.Icc_lev_subset hξ he.1 he.2 ht⟩
    refine ⟨mem_iInter₂.2 hV, mem_iInter₂.2 fun q hq => ⟨⟨hV q.1 hq.1, hV q.2 hq.2.1⟩, ?_⟩⟩
    exact mem_compl_singleton_iff.2 (sub_ne_zero.2 (h.pos_ne x hξ q.1 q.2 t hq.2.2
      (hl.Icc_lev_subset hξ hq.1.1 hq.1.2 ht) (hl.Icc_lev_subset hξ hq.2.1.1 hq.2.1.2 ht)))
  obtain ⟨u, v, huo, hvo, hu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hOo hKO
  obtain ⟨δ, hδ, hIv⟩ := exists_Ioo_subset_of_Icc_subset hab hvo hv
  have haI : lev j ξ ∈ Ioo (lev j ξ - δ) (lev i ξ + δ) := ⟨by linarith, by linarith⟩
  have hbI : lev i ξ ∈ Ioo (lev j ξ - δ) (lev i ξ + δ) := ⟨by linarith, by linarith⟩
  -- a small interval of parameters on which the two levels stay in the interval of heights
  have hc : ∀ k, ContinuousAt (lev k) ξ := fun k =>
    (hl.smooth_lev k).continuousOn.continuousAt (hU.mem_nhds hξ)
  have hN : u ∩ U ∩ (lev i ⁻¹' Ioo (lev j ξ - δ) (lev i ξ + δ) ∩
      lev j ⁻¹' Ioo (lev j ξ - δ) (lev i ξ + δ)) ∈ nhds ξ :=
    Filter.inter_mem (Filter.inter_mem (huo.mem_nhds (hu rfl)) (hU.mem_nhds hξ))
      (Filter.inter_mem ((hc i).preimage_mem_nhds (isOpen_Ioo.mem_nhds hbI))
        ((hc j).preimage_mem_nhds (isOpen_Ioo.mem_nhds haI)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  rw [Real.ball_eq_Ioo] at hball
  have hprod : Ioo (ξ - ε) (ξ + ε) ×ˢ Ioo (lev j ξ - δ) (lev i ξ + δ) ⊆ O := fun p hp =>
    huv ⟨(hball hp.1).1.1, hIv hp.2⟩
  refine ⟨Ioo (ξ - ε) (ξ + ε), Ioo (lev j ξ - δ) (lev i ξ + δ), isOpen_Ioo, isOpen_Ioo,
    convex_Ioo _ _, convex_Ioo _ _, ⟨by linarith, by linarith⟩, fun x hx => (hball hx).1.2,
    fun x hx => (hball hx).2, fun e h1 h2 => (hVsm e).mono fun p hp =>
      mem_iInter₂.1 (hprod hp).1 e ⟨h1, h2⟩, fun e f hef h1 h2 h3 h4 x hx t ht => ?_⟩
  exact sub_ne_zero.1 (mem_compl_singleton_iff.1
    (mem_iInter₂.1 (hprod (mk_mem_prod hx ht)).2 (e, f) ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hef⟩).2)

end PictureFamily

end Invariance

end Kontsevich

end
