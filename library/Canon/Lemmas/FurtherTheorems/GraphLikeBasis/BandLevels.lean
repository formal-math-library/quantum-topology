/-
Parallel bands at given levels of a band.
-/
import Canon.Lemmas.Skein.Cable
import Mathlib.Data.Finset.Sort

/-!
# Parallel bands at given levels

The cable of a band consists of parallel bands at fixed levels.  Other levels give isotopic links.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_cable_bandIsotopic`.
-/

open scoped Manifold ContDiff
open Set Function Skein

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]

/-- **Parallel bands at given levels** of a band of the half width `r` form a framed link isotopic
to its cable. -/
theorem exists_cable_bandIsotopic {b : Fin 1 → ℝ × ℝ → M} (hb : IsBandFamily I b) (σ : Finset ℝ)
    {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (h1 : ∀ t ∈ σ, |t| + η ≤ r)
    (h2 : ∀ t ∈ σ, ∀ t' ∈ σ, t ≠ t' → 2 * η < |t - t'|) :
    ∃ L : FramedLink I M, (L : Set M) = b 0 '' {z | r * z.2 ∈ {y | ∃ t ∈ σ, |y - t| ≤ η}} ∧
      (cable I b fun _ => σ.card).BandIsotopic L := by
  let w : ℕ → ℝ := fun j => if h : j < σ.card then σ.orderEmbOfFin rfl ⟨j, h⟩ else 0
  have hw : ∀ {j} (h : j < σ.card), w j = σ.orderEmbOfFin rfl ⟨j, h⟩ := fun h => dif_pos h
  have hwσ : ∀ j < σ.card, w j ∈ σ := fun j h => hw h ▸ σ.orderEmbOfFin_mem rfl _
  have hlt : ∀ j' < σ.card, ∀ j < j', (w j + η) / r < (w j' - η) / r := fun j' hj' j hj => by
    have h3 : w j < w j' := by
      rw [hw hj', hw (hj.trans hj')]
      exact (σ.orderEmbOfFin rfl).strictMono hj
    have h4 := h2 _ (hwσ _ (hj.trans hj')) _ (hwσ _ hj') h3.ne
    rw [abs_of_neg (sub_neg.2 h3)] at h4
    exact div_lt_div_of_pos_right (by linarith) hr
  have huv : ∀ j, (w j - η) / r < (w j + η) / r := fun j =>
    div_lt_div_of_pos_right (by linarith) hr
  have hW : ∀ j < σ.card, -1 ≤ (w j - η) / r ∧ (w j + η) / r ≤ 1 := fun j hj => by
    have h3 := abs_le.1 (le_sub_iff_add_le.2 (h1 _ (hwσ j hj)))
    exact ⟨(le_div_iff₀ hr).2 (by linarith), (div_le_one hr).2 (by linarith)⟩
  have hset : b 0 '' {z | r * z.2 ∈ {y | ∃ t ∈ σ, |y - t| ≤ η}} =
      ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range σ.card, Icc ((w j - η) / r) ((w j + η) / r)) := by
    refine Eq.trans (congrArg _ (Set.ext fun z => ?_)) (iSup_unique (f := fun i => b i '' _)).symm
    simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_iUnion, Finset.mem_range,
      exists_prop, abs_sub_le_iff, mem_Icc, div_le_iff₀ hr, le_div_iff₀ hr, mul_comm r]
    constructor
    · rintro ⟨t, ht, h3, h4⟩
      obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin σ rfl).ge ht
      exact ⟨j, j.2, by rw [hw j.2]; linarith, by rw [hw j.2]; linarith⟩
    · rintro ⟨j, hj, h3, h4⟩
      exact ⟨w j, hwσ j hj, by linarith, by linarith⟩
  let L : FramedLink I M := ⟨_, _, subBandFamily b (fun _ => σ.card) (-1) 1
    (fun _ j => (w j - η) / r) fun _ j => (w j + η) / r,
    isBandFamily_of_Icc (bandConditions_subBandFamily (by norm_num) hb _ _ _ (fun _ j _ => huv j)
      (fun i j hj t ht => abs_le.2 ⟨(hW j hj).1.trans ht.1, ht.2.trans (hW j hj).2⟩)
      fun i j hj j' hj' hne => ?_), rfl⟩
  · have hL := (bandSet_eq_setOf_Icc _).trans ((setOf_subBandFamily (by norm_num) b
      (fun _ => σ.card) (fun _ j => (w j - η) / r) (fun _ j => (w j + η) / r)
      fun _ j _ => huv j).trans hset.symm)
    exact ⟨L, hL, FramedLink.cable_bandIsotopic hb _ _ _ (fun _ j _ => huv j)
      (fun _ j hj => (hW j hj).1) (fun _ j hj => (hW j hj).2) (fun _ => hlt) L (hL.trans hset)⟩
  · rcases hne.lt_or_gt with h | h
    · exact disjoint_Icc_of_lt (hlt _ hj' _ h)
    · exact (disjoint_Icc_of_lt (hlt _ hj _ h)).symm

end FurtherTheorems.GraphLikeBasis
