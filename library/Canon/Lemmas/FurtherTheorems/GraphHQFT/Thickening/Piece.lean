/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.ImageGraph

/-!
# Thick boxes in a piece of a manifold

A manifold is glued from pieces.  A thick box that leaves a piece at one of its levels is cut off
there to a thick box in the piece.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsPiece`: maps onto a piece of a manifold.

## Main results

* `FurtherTheorems.GraphHQFT.isPiece_left`, `isPiece_right`: the two pieces of a glued manifold.
* `FurtherTheorems.GraphHQFT.IsPiece.isThick_invFun`: thick boxes in a piece.
-/

open Set Function Filter Topology RibbonGraphB HQFT
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within mem_interior_within uniqueMDiffOn_within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2} {j : V.W → W.W}

/-- The map `j` carries the manifold `V` onto a **piece** of `W`.  Its boundary consists of points
of the boundary of `W` and of points next to the rest of `W`. -/
structure IsPiece (j : V.W → W.W) : Prop where
  isClosedEmbedding : IsClosedEmbedding j
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j
  isPreserving : V.orientation.IsPreserving W.orientation j
  mem_boundary_iff : ∀ v, v ∈ (𝓡∂ (2 + 1)).boundary V.W ↔
    j v ∈ (𝓡∂ (2 + 1)).boundary W.W ∨ j v ∉ interior (range j)

theorem bijective_mfderiv_of_isPreserving (hp : V.orientation.IsPreserving W.orientation j)
    (v : V.W) : Bijective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j v) :=
  (LinearMap.equivOfDetNeZero (show EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (2 + 1)) from mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j v).toLinearMap
      fun h0 => (hp v).ne' (by rw [h0, mul_zero])).bijective

/-- A closed smooth embedding that preserves the orientation carries a manifold onto a piece. -/
theorem isPiece_of_isPreserving (he : IsClosedEmbedding j)
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hp : V.orientation.IsPreserving W.orientation j) : IsPiece j := by
  refine ⟨he, hj, hp, fun v => ?_⟩
  have hbij := bijective_mfderiv_of_isPreserving hp v
  rw [← not_iff_not, not_or, not_not, ← mem_compl_iff, ← mem_compl_iff,
    ModelWithCorners.compl_boundary, ModelWithCorners.compl_boundary]
  constructor
  · intro hv
    have h := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hv
      (.of_forall fun w => hj w) hbij
    refine ⟨(h.isInteriorPoint_iff (by simp)).1 hv, mem_interior_iff_mem_nhds.2 ?_⟩
    rw [← h.map_nhds_eq']
    exact range_mem_map
  · rintro ⟨hv, hr⟩
    obtain ⟨U, g, hU, hvU, -, hg, hgs⟩ :=
      Manifold.HalfSpace.exists_contMDiffOn_leftInverse hj hbij univ_mem
    have hn : j '' U ∈ 𝓝 (j v) := by
      obtain ⟨O, hO, rfl⟩ := he.isOpen_iff.1 hU
      rw [image_preimage_eq_inter_range]
      exact inter_mem (hO.mem_nhds hvU) (mem_interior_iff_mem_nhds.1 hr)
    have hgd := (hgs.contMDiffAt hn).mdifferentiableAt (n := ∞) (by simp)
    have hgj : g (j v) = v := hg v hvU
    have h := hgd.isInteriorPoint_of_surjective_mfderiv ?_ hv
    · rwa [hgj] at h
    · intro w
      have hcomp := mfderiv_comp v hgd (hj.mdifferentiable (by simp) v)
      have hid : g ∘ j =ᶠ[𝓝 v] id := eventually_of_mem (hU.mem_nhds hvU) hg
      rw [hid.mfderiv_eq, mfderiv_id] at hcomp
      exact ⟨mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j v w, (DFunLike.congr_fun hcomp w).symm⟩

section Gluing

variable {X : Type v'} [TopologicalSpace X] {x : X} {W₀ W₁ W' : XCobordism.{0} X x 2}
  {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} (D : W₀.Gluing W₁ W' f)

/-- The first of two glued manifolds is a piece. -/
theorem isPiece_left : IsPiece (V := W₀.toCobordism) (W := W'.toCobordism) D.j₀ :=
  isPiece_of_isPreserving D.isClosedEmbedding₀ D.contMDiff₀ D.isPreserving₀

/-- The second of two glued manifolds is a piece. -/
theorem isPiece_right : IsPiece (V := W₁.toCobordism) (W := W'.toCobordism) D.j₁ :=
  isPiece_of_isPreserving D.isClosedEmbedding₁ D.contMDiff₁ D.isPreserving₁

end Gluing

/-- A map into a piece is smooth when it is smooth in the manifold. -/
theorem IsPiece.contMDiffOn_invFun [Nonempty V.W] (H : IsPiece j) {f : ℝ × ℝ × ℝ → W.W}
    {s : Set (ℝ × ℝ × ℝ)} (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f s)
    (hfs : MapsTo f s (range j)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (invFun j ∘ f) s := by
  intro p hp
  obtain ⟨v, hv⟩ := hfs hp
  have hinv := leftInverse_invFun H.isClosedEmbedding.injective
  obtain ⟨U, g, hU, hvU, -, hg, hgs⟩ :=
    Manifold.HalfSpace.exists_contMDiffOn_leftInverse H.contMDiff
      (bijective_mfderiv_of_isPreserving H.isPreserving v) univ_mem
  obtain ⟨O, hO, rfl⟩ := H.isClosedEmbedding.isOpen_iff.1 hU
  have hpO : f p ∈ O := by rw [← hv]; exact hvU
  have hn : f ⁻¹' O ∈ 𝓝[s] p := (hf p hp).continuousWithinAt (hO.mem_nhds hpO)
  have hm : ∀ q ∈ s ∩ f ⁻¹' O, ∃ w ∈ j ⁻¹' O, j w = f q := fun q hq => by
    obtain ⟨w, hw⟩ := hfs hq.1
    exact ⟨w, by rw [mem_preimage, hw]; exact hq.2, hw⟩
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (g ∘ f) (s ∩ f ⁻¹' O) p :=
    (hgs (f p) (hm p ⟨hp, hpO⟩)).comp p ((hf p hp).mono inter_subset_left) fun q hq => hm q hq
  refine ((h1.congr (fun q hq => ?_) ?_).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin hn))
  · obtain ⟨w, hw, hwq⟩ := hm q hq
    rw [comp_apply, comp_apply, ← hwq, hinv, hg w hw]
  · obtain ⟨w, hw, hwq⟩ := hm p ⟨hp, hpO⟩
    rw [comp_apply, comp_apply, ← hwq, hinv, hg w hw]

/-- An immersion of space is a local diffeomorphism between the levels. -/
theorem isLocalDiffeomorphAt_of_within {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (U ∩ within F)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ U ∩ interior (within F))
    (hd : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within F) p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f p := by
  rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hp.2)] at hd
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (eventually_of_mem
      ((hU.inter isOpen_interior).mem_nhds hp) fun q hq =>
        (hf q ⟨hq.1, interior_subset hq.2⟩).contMDiffAt
          (inter_mem (hU.mem_nhds hq.1) (mem_interior_iff_mem_nhds.1 hq.2))) ⟨hd, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))))
      (by rw [finrank_space]; simp)).1 hd

/-- A point on a level in `E` is not an interior one. -/
theorem within_notMem_nhds {E : Set Bool} {e : Bool} (he : e ∈ E) {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 = level e) : within E ∉ 𝓝 p := by
  intro h
  have hc : Continuous fun t : ℝ => (p.1, t, p.2.2) := by fun_prop
  have h1 : ∀ᶠ t in 𝓝 (level e), (p.1, t, p.2.2) ∈ within E :=
    hc.continuousAt (by rw [← hp]; exact h)
  cases e
  · obtain ⟨t, ht, hlt⟩ := (h1.and_frequently (frequently_lt_nhds _)).exists
    exact absurd (ht.1 he) (not_le.2 hlt)
  · obtain ⟨t, ht, hlt⟩ := (h1.and_frequently (frequently_gt_nhds _)).exists
    exact absurd (ht.2 he) (not_le.2 hlt)

/-- **A thick box that leaves a piece at its levels in `E`** is a thick box in the piece, with these
levels on the boundary. -/
theorem IsPiece.isThick_invFun [Nonempty V.W] (H : IsPiece j) {F E : Set Bool}
    {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W F f)
    (hE : ∀ᶠ p in 𝓝ˢ box, p ∈ within F → (f p ∈ range j ↔ p ∈ within E)) :
    IsThick V (F ∪ E) (invFun j ∘ f) := by
  obtain ⟨U, hU, hbox, hs, hi, hUF⟩ := hf
  obtain ⟨N, hN, hbN, hNE⟩ := mem_nhdsSet_iff_exists.1 hE
  have hw : within (F ∪ E) = within F ∩ within E := by
    ext p
    simp only [within, mem_ofPred_eq, mem_inter_iff, mem_union]
    tauto
  set S := U ∩ N ∩ within (F ∪ E) with hS
  have hSU : S ⊆ U ∩ within F := fun p hp => ⟨hp.1.1, (hw ▸ hp.2).1⟩
  have hSr : MapsTo f S (range j) := fun p hp =>
    (hNE hp.1.2 (hw ▸ hp.2).1).2 (hw ▸ hp.2).2
  have hj : ∀ p ∈ S, j (invFun j (f p)) = f p := fun p hp => invFun_eq (hSr hp)
  have hsm := H.contMDiffOn_invFun (hs.mono hSU) hSr
  refine ⟨U ∩ N, hU.inter hN, subset_inter hbox hbN, hsm, fun p hp q hq h => ?_, fun p hp => ?_⟩
  · exact hi (hSU hp) (hSU hq) (by rw [← hj p hp, ← hj q hq]; exact congrArg j h)
  obtain ⟨h1, h2, h3⟩ := hUF p (hSU hp)
  have hUN : U ∩ N ∈ 𝓝 p := (hU.inter hN).mem_nhds hp.1
  have hfs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (within F) p :=
    (contMDiffWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hp.1.1))).1
      (inter_comm U _ ▸ hs p (hSU hp))
  have hgs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (invFun j ∘ f) (within (F ∪ E)) p :=
    (contMDiffWithinAt_inter' (mem_nhdsWithin_of_mem_nhds hUN)).1
      (inter_comm (U ∩ N) _ ▸ hsm p hp)
  have hjd := H.contMDiff.mdifferentiable (by simp) (invFun j (f p))
  have hun := uniqueMDiffOn_within (F ∪ E) p hp.2
  have hd := mfderiv_comp_mfderivWithin p hjd (hgs.mdifferentiableWithinAt (by simp)) hun
  have hjf : j ∘ (invFun j ∘ f) =ᶠ[𝓝[within (F ∪ E)] p] f :=
    eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hUN) self_mem_nhdsWithin) hj
  have hb : invFun j (f p) ∈ (𝓡∂ (2 + 1)).boundary V.W ↔ ∃ e ∈ F ∪ E, p.2.1 = level e := by
    rw [H.mem_boundary_iff, hj p hp, h2]
    constructor
    · rintro (⟨e, he, h⟩ | h)
      · exact ⟨e, .inl he, h⟩
      by_contra! hne
      have hint := mem_interior_within hp.2 hne
      have hloc := isLocalDiffeomorphAt_of_within hU hs
        ⟨hp.1.1, interior_mono (hw ▸ inter_subset_left) hint⟩ h1
      refine h (mem_interior_iff_mem_nhds.2 ?_)
      rw [← hloc.map_nhds_eq']
      have hSn : S ∈ 𝓝 p := inter_mem hUN (mem_interior_iff_mem_nhds.1 hint)
      exact mem_map.2 (mem_of_superset hSn hSr)
    · rintro ⟨e, he, h⟩
      by_cases hF : ∃ e ∈ F, p.2.1 = level e
      · exact .inl hF
      refine .inr fun hint => ?_
      have heE : e ∈ E := he.resolve_left fun he => hF ⟨e, he, h⟩
      push Not at hF
      have hpF := mem_interior_iff_mem_nhds.1 (mem_interior_within (hSU hp).2 hF)
      refine within_notMem_nhds heE h ?_
      filter_upwards [hUN, hpF, (hfs.contMDiffAt hpF).continuousAt
        (mem_interior_iff_mem_nhds.1 hint)] with q hq hqF hqr
      exact (hNE hq.2 hqF).1 hqr
  refine ⟨?_, hb, fun hint => ?_⟩
  · rw [← mfderivWithin_subset (hw ▸ inter_subset_left) hun (hfs.mdifferentiableWithinAt (by simp)),
      ← hjf.mfderivWithin_eq (hj p hp), hd] at h1
    exact Injective.of_comp (f := mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (invFun j (f p))) h1
  · have hne : ∀ e ∈ F ∪ E, p.2.1 ≠ level e := fun e he h => by
      rw [← ModelWithCorners.compl_boundary] at hint
      exact hint (hb.2 ⟨e, he, h⟩)
    have hpn := mem_interior_iff_mem_nhds.1 (mem_interior_within hp.2 hne)
    have hfi : f p ∈ (𝓡∂ (2 + 1)).interior W.W := by
      rw [← ModelWithCorners.compl_boundary]
      exact fun h => (h2.1 h).elim fun e he => hne e (.inl he.1) he.2
    rw [nhdsWithin_eq_nhds.2 hpn] at hjf
    exact .of_comp_left (f := invFun j ∘ f) (g := j)
      ((V.orientation.preservesAt_toOrientation_iff W.orientation _).2 (H.isPreserving _)).neg
      ((h3 hfi).congr_of_eventuallyEq hjf.symm) hjd
      ((hgs.contMDiffAt hpn).mdifferentiableAt (by simp))

end FurtherTheorems.GraphHQFT

end
