/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.CobordismEnds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CollarIsotopy

/-!
# Diffeomorphisms that match tiles

Thick boxes that end on the boundary can be given other tiles by a diffeomorphism of the manifold
that changes only a collar.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_diffeo_tiles`: the diffeomorphism.
-/

open Set Filter Function Topology Manifold Clasper RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (IsThick within face isThick_face)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2}

/-- A map that changes nothing near a point keeps the velocity along the framing there. -/
theorem speed_congr {F : Set Bool} {A : ℝ × ℝ × ℝ → W.W} (hA : IsThick W F A) {s t : ℝ}
    (h : (s, t, 0) ∈ box) {Φ : W.W → W.W} (hΦ : ∀ᶠ w in 𝓝 (A (s, t, 0)), Φ w = w) :
    speed (fun z => Φ (A (s, t, z))) = speed fun z => A (s, t, z) := by
  obtain ⟨U, hU, hbU, hs, -⟩ := hA
  have hc : Continuous fun z : ℝ => ((s, t, z) : ℝ × ℝ × ℝ) := by fun_prop
  have hAc : ContinuousAt (fun z => A (s, t, z)) 0 := by
    refine ContinuousWithinAt.continuousAt (s := {z | (s, t, z) ∈ U ∩ within F})
      (ContinuousWithinAt.comp (f := fun z : ℝ => ((s, t, z) : ℝ × ℝ × ℝ)) (x := 0)
        (hs.continuousOn _ ⟨hbU h, box_subset_within F h⟩) hc.continuousWithinAt fun z hz => hz) ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hbU h))] with z hz
    exact ⟨hz, fun _ => h.2.1.1, fun _ => h.2.1.2⟩
  have h₁ : (fun z => Φ (A (s, t, z))) =ᶠ[𝓝 0] fun z => A (s, t, z) := hAc.eventually hΦ
  exact DFunLike.congr_fun h₁.mfderiv_eq (1 : ℝ)

variable {ι : Type*} [Finite ι] {e : ι → Bool} {A B : ι → ℝ × ℝ × ℝ → W.W}

/-- **Other tiles.**  Let two families of thick boxes end on the boundary, with disjoint tiles, the
same middles of the tiles, and the same directions of the framing there.  A diffeomorphism of the
manifold carries neighbourhoods of the tiles of the first family to those of the second.  It changes
nothing near a given closed set in the interior, and it keeps the middle lines of the first boxes
with the directions of the framing. -/
theorem exists_diffeo_tiles (hA : ∀ j, IsThick W {e j} (A j)) (hB : ∀ j, IsThick W {e j} (B j))
    (hm : ∀ j, A j (mid (level (e j))) = B j (mid (level (e j))))
    (hs : ∀ j, SameRay ℝ (speed fun z => A j (1 / 2, level (e j), z))
      (speed fun z => B j (1 / 2, level (e j), z)))
    (hAd : Pairwise fun i j => Disjoint (face (A i) (e i) '' tile) (face (A j) (e j) '' tile))
    (hBd : Pairwise fun i j => Disjoint (face (B i) (e i) '' tile) (face (B j) (e j) '' tile))
    {K : Set W.W} (hK : IsClosed K) (hKb : Disjoint K ((𝓡∂ (2 + 1)).boundary W.W)) :
    ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W, W.orientation.IsPreserving W.orientation Φ ∧
      (∀ᶠ w in 𝓝ˢ K, Φ w = w) ∧
      (∀ j, ∀ᶠ q in 𝓝ˢ tile, Φ (face (A j) (e j) q) = face (B j) (e j) q) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Φ (A j (mid t)) = A j (mid t) ∧
        SameRay ℝ (speed fun z => A j (1 / 2, t, z)) (speed fun z => Φ (A j (1 / 2, t, z))) := by
  set i : W.base₀.M ⊕ W.base₁.M → W.W := Sum.elim W.incl₀ W.incl₁ with hi
  have hr : range i = (𝓡∂ (2 + 1)).boundary W.W := W.range_sumElim_incl
  have hib : ∀ x, (𝓡∂ (2 + 1)).IsBoundaryPoint (i x) := fun x => hr.subset (mem_range_self x)
  obtain ⟨c, ε, hε, hc, hci, hc₀, hcA⟩ := exists_collar_faces hA hAd W.contMDiff_sumElim_incl
    W.isClosedEmbedding_sumElim_incl.injective hib W.injective_mfderiv_sumElim_incl
  obtain ⟨O, hO, hOA, hOd⟩ := exists_face_nhds hA hAd
  obtain ⟨O', hO', hOB, hOd'⟩ := exists_face_nhds hB hBd
  choose Q U hQ hU hQi using fun j => exists_isPatch_face (hA j) hc hci hc₀ (hO j)
    (inter_subset_right.trans hr.superset) (hOA j)
  choose R V hR hV hRi using fun j => exists_isPatch_face (hB j) hc hci hc₀ (hO' j)
    (inter_subset_right.trans hr.superset) (hOB j)
  have hii : Injective i := W.isClosedEmbedding_sumElim_incl.injective
  -- the isotopy of the boundary
  have hQR : ∀ j, Q j tileMid = R j tileMid := fun j => hii <|
    (hQi j _ (hU j tileMid_mem)).1.trans ((hm j).trans (hRi j _ (hV j tileMid_mem)).1.symm)
  let A' : ι → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun j =>
    mfderiv (𝓡 2) (𝓡 2) (Q j) tileMid
  let B' : ι → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun j =>
    mfderiv (𝓡 2) (𝓡 2) (R j) tileMid
  have hA' : ∀ j, HasMFDerivAt (𝓡 2) (𝓡 2) (Q j) tileMid (A' j) := fun j =>
    (((hQ j).contMDiffOn.contMDiffAt ((hQ j).isOpen.mem_nhds
      (hU j tileMid_mem))).mdifferentiableAt (by simp)).hasMFDerivAt
  have hB' : ∀ j, HasMFDerivAt (𝓡 2) (𝓡 2) (R j) tileMid (B' j) := fun j =>
    (((hR j).contMDiffOn.contMDiffAt ((hR j).isOpen.mem_nhds
      (hV j tileMid_mem))).mdifferentiableAt (by simp)).hasMFDerivAt
  have hAB := fun j => face_deriv (hA j) (hB j) (hs j) W.contMDiff_sumElim_incl
    (eventually_of_mem ((hQ j).isOpen.mem_nhds (hU j tileMid_mem)) fun q hq => (hQi j q hq).1)
    (eventually_of_mem ((hR j).isOpen.mem_nhds (hV j tileMid_mem)) fun q hq => (hRi j q hq).1)
    (hQR j) (hA' j) (hB' j)
  obtain ⟨r, hr₀, hrUV⟩ := isCompact_tile.exists_cthickening_subset_open
    (isOpen_iInter_of_finite fun j => (hQ j).isOpen.inter (hR j).isOpen)
    (subset_iInter fun j => subset_inter (hU j) (hV j))
  have hrUV : ∀ j, Metric.cthickening r tile ⊆ U j ∩ V j := subset_iInter_iff.1 hrUV
  have hrt : tile ⊆ Metric.cthickening r tile := Metric.self_subset_cthickening tile
  obtain ⟨ψ, hψ, hψr, -⟩ := exists_isotopy_match hQ hR (fun j => (hrUV j).trans inter_subset_left)
    (fun j => (hrUV j).trans inter_subset_right) (fun j l hjl => disjoint_left.2 (by
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      have h₁ := (hQi l q' hq').2
      rw [← (hQi l q' hq').1, h, (hQi j q hq).1] at h₁
      exact disjoint_left.1 (hOd hjl) (hQi j q hq).2 h₁))
    (fun j l hjl => disjoint_left.2 (by
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      have h₁ := (hRi l q' hq').2
      rw [← (hRi l q' hq').1, h, (hRi j q hq).1] at h₁
      exact disjoint_left.1 (hOd' hjl) (hRi j q hq).2 h₁))
    isCompact_tile.cthickening ((convex_tile.cthickening r).starConvex (hrt tileMid_mem))
    (hrt tileMid_mem) hQR hA' hB'
    (fun j => (hAB j).1) fun j => (hAB j).2
  -- the part of the manifold that stays
  set S : ι → Set (ℝ × ℝ × ℝ) := fun j => box ∩ {p | ε ≤ |p.2.1 - level (e j)|} with hS
  have hSc : ∀ j, IsClosed (A j '' S j) := fun j => isClosed_image_of_isThick (hA j)
    (isCompact_box.isClosed.inter (isClosed_le (by fun_prop) (by fun_prop))) inter_subset_left
  set K' : Set W.W := K ∪ ⋃ j, A j '' S j with hK'
  have hK'c : IsClosed K' := hK.union (isClosed_iUnion_of_finite hSc)
  have hK'b : ∀ x, i x ∉ K' := fun x hx => by
    rcases hx with hx | hx
    · exact disjoint_left.1 hKb hx (hib x)
    · obtain ⟨j, p, hp, hpx⟩ := mem_iUnion.1 hx
      obtain ⟨V, -, hbV, -, -, H⟩ := hA j
      obtain ⟨_, rfl, h⟩ := (H p ⟨hbV hp.1, box_subset_within _ hp.1⟩).2.1.1 (hpx ▸ hib x)
      have h₁ : ε ≤ |p.2.1 - level (e j)| := hp.2
      rw [h, sub_self, abs_zero] at h₁
      exact hε.not_ge h₁
  obtain ⟨δ, hδ, hδK⟩ := exists_forall_halfLineCoord_lt_mem
    (hK'c.isOpen_compl.preimage hc.contMDiff.continuous) fun x => by
      rw [mem_preimage, hc₀]
      exact hK'b x
  obtain ⟨Ψ, s, hΦ, -, hs₀, hΦc, hoff⟩ := exists_diffeo_of_isotopy hc hci ψ (half_pos hδ)
  set Φ := Ψ 1
  have hΦK : ∀ᶠ w in 𝓝ˢ K', Φ w = w := by
    refine mem_of_superset ((isClosed_image_halfLineCoord_le hc.contMDiff.continuous
      (δ / 2)).isOpen_compl.mem_nhdsSet.2 ?_) (hoff 1)
    rintro _ hw ⟨p, hp, rfl⟩
    exact hδK p (lt_of_le_of_lt hp (half_lt_self hδ)) hw
  refine ⟨Φ, hΦ 1, hΦK.filter_mono (nhdsSet_mono subset_union_left),
    fun j => mem_of_superset (Metric.cthickening_mem_nhdsSet tile hr₀) fun q hq => ?_,
    fun j t ht => ?_⟩
  · show Φ (face (A j) (e j) q) = face (B j) (e j) q
    rw [← (hQi j q (hrUV j hq).1).1, ← hc₀, hΦc, halfLineCoord_mk_of_nonneg le_rfl, hs₀, mul_one,
      hψ j q hq, hc₀, (hRi j q (hrUV j hq).2).1]
  rcases le_or_gt ε |t - level (e j)| with h | h
  · have hn := hΦK.filter_mono (nhds_le_nhdsSet (show A j (mid t) ∈ K' from
      Or.inr (mem_iUnion.2 ⟨j, mid t, ⟨mid_mem_box ht, h⟩, rfl⟩)))
    exact ⟨hn.self_of_nhds, by rw [speed_congr (hA j) (mid_mem_box ht) hn]⟩
  · exact line_of_collar (σ := fun d => ψ.toFun (1 * s d)) hc.contMDiff (hcA j)
      (eventually_of_mem ((hQ j).isOpen.mem_nhds (hU j tileMid_mem)) fun q hq => (hQi j q hq).1)
      (hA' j) (hΦc 1) (fun d => hψr j _) ht h.le

end FurtherTheorems.GraphHQFT.Thickening

end
