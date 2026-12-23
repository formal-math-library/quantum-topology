/-
Slices of a Morse knot near a parameter: the knot stays in the slice, or stays out of it.
-/
import Canon.Kontsevich.SliceSpace
import Canon.Lemmas.Knot.Morse

/-!
# Germs of the slices of a Morse knot

The height of a Morse knot takes a given value only at isolated parameters. So, just after a
parameter, and just before it, the height stays on one side of the value, and the knot either
stays in a slice or stays out of it.

* `Kontsevich.eventually_height_ne`: a level of a Morse knot is discrete.
* `Kontsevich.eventually_lt_or_eventually_gt_right`, `…_left`: just after, and just before, a
  parameter the height stays below a value or stays above it.
* `Kontsevich.eventually_mem_sliceSet_or_right`, `…_left`: just after, and just before, a
  parameter the knot stays in a slice or stays out of it.
-/

open scoped Manifold Topology

open Set Filter

namespace Kontsevich

open SliceSpace (sliceSet IsStart Site kind)

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The height of a knot is continuous. -/
theorem continuous_height
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Continuous (K.height 0) :=
  (K.contDiff_height 0).continuous

/-- A level of a Morse knot is discrete: near a parameter, the height takes a given value at most
at the parameter itself. -/
theorem eventually_height_ne (hK : K.IsMorse) (ℓ s : ℝ) :
    ∀ᶠ u in 𝓝[≠] s, K.height 0 u ≠ ℓ := by
  have hC : ContDiff ℝ 2 (K.height 0) := (K.contDiff_height 0).of_le (by norm_cast)
  have hd : Differentiable ℝ (K.height 0) := hC.differentiable (by norm_num)
  by_cases h1 : deriv (K.height 0) s = 0
  · by_cases hs : K.height 0 s = ℓ
    · have hev := NondegenerateCritical.eventually_deriv_ne_zero hC (hK 0 s h1)
      rw [eventually_nhdsWithin_iff] at hev ⊢
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun u hu hne hul => ?_⟩
      rw [Real.dist_eq] at hu
      rcases lt_or_gt_of_ne (show u ≠ s from hne) with hlt | hgt
      · obtain ⟨v, hv, hv0⟩ := exists_deriv_eq_zero hlt hd.continuous.continuousOn
          (by rw [hul, hs])
        refine hball (y := v) ?_ (ne_of_lt hv.2) hv0
        rw [Real.dist_eq, abs_lt]
        have := abs_lt.1 hu
        constructor <;> linarith [hv.1, hv.2]
      · obtain ⟨v, hv, hv0⟩ := exists_deriv_eq_zero hgt hd.continuous.continuousOn
          (by rw [hul, hs])
        refine hball (y := v) ?_ (ne_of_gt hv.1) hv0
        rw [Real.dist_eq, abs_lt]
        have := abs_lt.1 hu
        constructor <;> linarith [hv.1, hv.2]
    · exact (hd.continuous.continuousAt.eventually_ne hs).filter_mono nhdsWithin_le_nhds
  · exact (hd s).hasDerivAt.eventually_ne h1

/-- On an interval on which the height of a knot does not take the value `ℓ`, the height stays
below `ℓ` or stays above it. -/
theorem forall_lt_or_forall_gt_of_ordConnected
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {I : Set ℝ}
    (hI : I.OrdConnected) {ℓ : ℝ} (hne : ∀ u ∈ I, K.height 0 u ≠ ℓ) :
    (∀ u ∈ I, K.height 0 u < ℓ) ∨ ∀ u ∈ I, ℓ < K.height 0 u := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨u, hu, hul⟩, ⟨v, hv, hvl⟩⟩ := hcon
  have hul' : ℓ < K.height 0 u := lt_of_le_of_ne hul (hne u hu).symm
  have hvl' : K.height 0 v < ℓ := lt_of_le_of_ne hvl (hne v hv)
  have hmem : ℓ ∈ uIcc (K.height 0 u) (K.height 0 v) := by
    rw [mem_uIcc]
    exact Or.inr ⟨hvl'.le, hul'.le⟩
  obtain ⟨w, hw, hwl⟩ := intermediate_value_uIcc (continuous_height K).continuousOn hmem
  exact hne w (hI.uIcc_subset hu hv hw) hwl

/-- Just after a parameter, the height of a Morse knot stays below a given value or stays above
it. -/
theorem eventually_lt_or_eventually_gt_right (hK : K.IsMorse) (ℓ s : ℝ) :
    (∀ᶠ u in 𝓝[>] s, K.height 0 u < ℓ) ∨ ∀ᶠ u in 𝓝[>] s, ℓ < K.height 0 u := by
  have hev : ∀ᶠ u in 𝓝[>] s, K.height 0 u ≠ ℓ :=
    (eventually_height_ne hK ℓ s).filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  obtain ⟨t, hts, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  rcases forall_lt_or_forall_gt_of_ordConnected K (I := Ioo s t) ordConnected_Ioo
      (fun u hu => ht hu) with h | h
  · exact Or.inl (mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t, hts, fun u hu => h u hu⟩)
  · exact Or.inr (mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t, hts, fun u hu => h u hu⟩)

/-- Just before a parameter, the height of a Morse knot stays below a given value or stays above
it. -/
theorem eventually_lt_or_eventually_gt_left (hK : K.IsMorse) (ℓ s : ℝ) :
    (∀ᶠ u in 𝓝[<] s, K.height 0 u < ℓ) ∨ ∀ᶠ u in 𝓝[<] s, ℓ < K.height 0 u := by
  have hev : ∀ᶠ u in 𝓝[<] s, K.height 0 u ≠ ℓ :=
    (eventually_height_ne hK ℓ s).filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  obtain ⟨t, hts, ht⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  rcases forall_lt_or_forall_gt_of_ordConnected K (I := Ioo t s) ordConnected_Ioo
      (fun u hu => ht hu) with h | h
  · exact Or.inl (mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨t, hts, fun u hu => h u hu⟩)
  · exact Or.inr (mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨t, hts, fun u hu => h u hu⟩)

/-- Just after a parameter, a Morse knot stays in a slice or stays out of it. -/
theorem eventually_mem_sliceSet_or_right (hK : K.IsMorse) (a b s : ℝ) :
    (∀ᶠ u in 𝓝[>] s, u ∈ sliceSet K a b) ∨ ∀ᶠ u in 𝓝[>] s, u ∉ sliceSet K a b := by
  rcases eventually_lt_or_eventually_gt_right hK a s with ha | ha
  · exact Or.inr (ha.mono fun u hu hmem => not_le.2 hu hmem.1)
  · rcases eventually_lt_or_eventually_gt_right hK b s with hb | hb
    · exact Or.inl ((ha.and hb).mono fun u hu => ⟨hu.1.le, hu.2.le⟩)
    · exact Or.inr (hb.mono fun u hu hmem => not_le.2 hu hmem.2)

/-- Just before a parameter, a Morse knot stays in a slice or stays out of it. -/
theorem eventually_mem_sliceSet_or_left (hK : K.IsMorse) (a b s : ℝ) :
    (∀ᶠ u in 𝓝[<] s, u ∈ sliceSet K a b) ∨ ∀ᶠ u in 𝓝[<] s, u ∉ sliceSet K a b := by
  rcases eventually_lt_or_eventually_gt_left hK a s with ha | ha
  · exact Or.inr (ha.mono fun u hu hmem => not_le.2 hu hmem.1)
  · rcases eventually_lt_or_eventually_gt_left hK b s with hb | hb
    · exact Or.inl ((ha.and hb).mono fun u hu => ⟨hu.1.le, hu.2.le⟩)
    · exact Or.inr (hb.mono fun u hu hmem => not_le.2 hu hmem.2)

end Kontsevich
