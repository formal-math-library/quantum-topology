import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.LatticeConjectures.Skein.Model.Exists

/-!
# Drawings with prescribed tails

The chart of an edge run backwards, with the coordinate across turned round, is a chart of the
edge that starts at its other dart. So a thickened graph can be drawn with any choice of tails.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_base_tail_eq`: some drawing has given first legs
  and tails.
-/

open CombinatorialMapB Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The coordinates of a band seen from its other end. -/
def bandReverse (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - q.1, -q.2.1, q.2.2)

/-- Reversing twice gives the coordinates back. -/
theorem bandReverse_bandReverse (q : ℝ × ℝ × ℝ) : bandReverse (bandReverse q) = q := by
  simp [bandReverse]

/-- The reversed coordinates lie in the chart. -/
theorem mapsTo_bandReverse : MapsTo bandReverse bandDom bandDom := by
  rintro q ⟨ht, ⟨hu, hu'⟩, hz⟩
  exact ⟨Ioo.one_sub_mem ht, ⟨neg_lt_neg hu', neg_lt.1 hu⟩, hz⟩

/-- A band run backwards keeps orientation. -/
theorem IsPositiveMap.comp_bandReverse {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : IsPositiveMap g bandDom) : IsPositiveMap (g ∘ bandReverse) bandDom := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hd : ∀ q, HasFDerivAt bandReverse L q := fun q =>
    (L.hasFDerivAt.const_add (1, 0, 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [L, bandReverse, sub_eq_add_neg])
  refine ⟨hg.contDiffOn.comp (ContDiff.contDiffOn (by unfold bandReverse; fun_prop))
      mapsTo_bandReverse,
    hg.injOn.comp (Function.LeftInverse.injective bandReverse_bandReverse).injOn
      mapsTo_bandReverse, fun q hq => ?_⟩
  have hg' : DifferentiableAt ℝ g (bandReverse q) :=
    (hg.contDiffOn.contDiffAt ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
      (mapsTo_bandReverse hq))).differentiableAt (by simp)
  rw [(hg'.hasFDerivAt.comp q (hd q)).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map]
  exact mul_pos (hg.det_pos _ (mapsTo_bandReverse hq)) (by simp [L, det3])

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}

/-- The drawing with new tails: the bands that start at the other end are run backwards. -/
def retail (G : ThickGraph Γ) (tail : E → D) (htail : ∀ e, Γ.edge (tail e) = e) : ThickGraph Γ :=
  have heq : ∀ e, tail e = G.tail e ∨ tail e = Γ.flip (G.tail e) := fun e =>
    (Γ.edge_eq_iff (G.tail e) (tail e)).1 ((G.edge_tail e).trans (htail e).symm)
  have hne : ∀ e, tail e ≠ G.tail e → Γ.flip (tail e) = G.tail e := fun e h => by
    rw [(heq e).resolve_left h, Γ.flip_flip]
  { base := G.base
    tail := tail
    vertexMap := G.vertexMap
    bandMap := fun e => if tail e = G.tail e then G.bandMap e else G.bandMap e ∘ bandReverse
    vert_base := G.vert_base
    edge_tail := htail
    vertexMap_positive := G.vertexMap_positive
    bandMap_positive := fun e => by
      split_ifs
      exacts [G.bandMap_positive e, (G.bandMap_positive e).comp_bandReverse]
    bandMap_start := fun e q hq hlt => by
      split_ifs with h
      · rw [h]
        exact G.bandMap_start e q hq hlt
      · rw [Function.comp_apply, G.bandMap_end e _ (mapsTo_bandReverse hq)
          (by simp only [bandReverse]; linarith), (heq e).resolve_left h]
        simp only [bandReverse, sub_sub_cancel, neg_div, ← sub_eq_add_neg]
    bandMap_end := fun e q hq hlt => by
      split_ifs with h
      · rw [h]
        exact G.bandMap_end e q hq hlt
      · rw [Function.comp_apply, G.bandMap_start e _ (mapsTo_bandReverse hq)
          (by simp only [bandReverse]; linarith), hne e h]
        simp only [bandReverse, neg_div, sub_neg_eq_add]
    vertexMap_disjoint := G.vertexMap_disjoint
    bandMap_disjoint := fun e e' h => (G.bandMap_disjoint h).mono
      (by split_ifs; exacts [Subset.rfl,
        by rw [image_comp]; exact image_mono mapsTo_bandReverse.image_subset])
      (by split_ifs; exacts [Subset.rfl,
        by rw [image_comp]; exact image_mono mapsTo_bandReverse.image_subset])
    overlap := fun e q hq v p hp h => by
      split_ifs at h with ht
      · simpa only [ht] using G.overlap e q hq v p hp h
      · rcases G.overlap e _ (mapsTo_bandReverse hq) v p hp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by simp only [bandReverse] at h1; linarith, by rw [hne e ht]; exact h2⟩
        · exact Or.inl ⟨by simp only [bandReverse] at h1; linarith,
            by rw [(heq e).resolve_left ht]; exact h2⟩ }

/-- A trivalent ribbon graph has a drawing with given first legs and tails. -/
theorem exists_base_tail_eq (hΓ : Γ.IsTrivalent) (base : V → D)
    (hbase : ∀ v, Γ.vert (base v) = v) (tail : E → D) (htail : ∀ e, Γ.edge (tail e) = e) :
    ∃ G : ThickGraph Γ, G.base = base ∧ G.tail = tail :=
  let ⟨G, hG⟩ := exists_base_eq hΓ base hbase
  ⟨G.retail tail htail, hG, rfl⟩

end ThickGraph

end LatticeConjectures.Skein
