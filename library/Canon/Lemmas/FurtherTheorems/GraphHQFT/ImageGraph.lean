/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Ribbon graphs in diffeomorphic manifolds

A diffeomorphism that preserves the orientation carries ribbon graphs to ribbon graphs.

## Main definitions

* `FurtherTheorems.GraphHQFT.imageGraph`: the image of a ribbon graph.

## Main results

* `FurtherTheorems.GraphHQFT.isThick_comp`: the image of a thick box.
-/

open Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick RibbonGraph boundaryPoints within mem_interior_within
  uniqueMDiffOn_within)
open FieldTheoryResults.SurgeryHQFT (box)

/-- **A thick box in another manifold**: a smooth injection on an open set that contains the box
preserves the orientation and the boundary. -/
theorem isThick_comp {W W' : HQFT.Cobordism.{0} 2} {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W}
    (hf : IsThick W F f) {j : W.W → W'.W} {O : Set W.W} (hO : IsOpen O)
    (hj : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j O)
    (hp : ∀ w ∈ O, W.orientation.toOrientation.PreservesAt W'.orientation.toOrientation j w)
    (hi : InjOn j O)
    (hb : ∀ w ∈ O, j w ∈ (𝓡∂ (2 + 1)).boundary W'.W ↔ w ∈ (𝓡∂ (2 + 1)).boundary W.W)
    (hfO : MapsTo f box O) : IsThick W' F (j ∘ f) := by
  obtain ⟨U, hU, hbox, hs, hfi, H⟩ := hf
  obtain ⟨V, hV, hVe⟩ := continuousOn_iff'.1 hs.continuousOn O hO
  have hVO : ∀ p ∈ U ∩ V ∩ within F, p ∈ U ∩ within F ∧ f p ∈ O := fun p hp =>
    ⟨⟨hp.1.1, hp.2⟩, (hVe.superset ⟨hp.1.2, hp.1.1, hp.2⟩).1⟩
  refine ⟨U ∩ V, hU.inter hV, fun p hp => ⟨hbox hp, (hVe.subset ⟨hfO hp, hbox hp,
    fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).1⟩, hj.comp (hs.mono fun p hp => (hVO p hp).1)
      fun p hp => (hVO p hp).2, fun p hp q hq h => hfi (hVO p hp).1 (hVO q hq).1
        (hi (hVO p hp).2 (hVO q hq).2 h), fun p hp' => ?_⟩
  obtain ⟨hpU, hpO⟩ := hVO p hp'
  obtain ⟨h₁, h₂, h₃⟩ := H p hpU
  have hd : Bijective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (f p)) :=
    (LinearMap.equivOfDetNeZero (show EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) from mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (f p)).toLinearMap
        fun h0 => ((W.orientation.preservesAt_toOrientation_iff W'.orientation (f p)).1
          (hp _ hpO)).ne' (by rw [h0, mul_zero])).bijective
  have hjd := (hj.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt (n := ∞) (by simp)
  have hUn : U ∈ nhds p := hU.mem_nhds hpU.1
  have hfs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (within F) p :=
    (contMDiffWithinAt_inter' (mem_nhdsWithin_of_mem_nhds hUn)).1 (inter_comm U _ ▸ hs p hpU)
  refine ⟨?_, (hb _ hpO).trans h₂, fun hint => ?_⟩
  · rw [mfderiv_comp_mfderivWithin p hjd (hfs.mdifferentiableWithinAt (by simp))
      (uniqueMDiffOn_within F p hpU.2)]
    exact hd.1.comp h₁
  · have hnb : f p ∉ (𝓡∂ (2 + 1)).boundary W.W := fun h => by
      rw [← ModelWithCorners.compl_boundary] at hint
      exact hint ((hb _ hpO).2 h)
    have hfd := (hfs.contMDiffAt (mem_interior_iff_mem_nhds.1 (mem_interior_within hpU.2
      fun e he h => hnb (h₂.2 ⟨e, he, h⟩)))).mdifferentiableAt (by simp)
    exact (hp _ hpO).neg.comp (h₃ (by rwa [← ModelWithCorners.compl_boundary])) hjd hfd

variable {V W : HQFT.Cobordism.{0} 2}

/-- A diffeomorphism that preserves the orientation carries thick boxes to thick boxes. -/
theorem isThick_diffeomorph_comp (f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W)
    (hf : V.orientation.IsPreserving W.orientation f) {F : Set Bool} {A : ℝ × ℝ × ℝ → V.W}
    (hA : IsThick V F A) : IsThick W F (f ∘ A) :=
  isThick_comp hA isOpen_univ f.contMDiff.contMDiffOn
    (fun w _ => (V.orientation.preservesAt_toOrientation_iff W.orientation w).2 (hf w))
    f.injective.injOn
    (fun w _ => Set.ext_iff.1 (f.isLocalDiffeomorph.preimage_boundary (by simp)) w)
    (mapsTo_univ _ _)

/-- The **image of a ribbon graph** under a diffeomorphism that preserves the orientation and the
base points of the boundary. -/
def imageGraph (Γ : RibbonGraph V) (f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W)
    (hf : V.orientation.IsPreserving W.orientation f)
    (hb : f '' boundaryPoints V = boundaryPoints W) : RibbonGraph W where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs := Γ.legs
  arc r := f ∘ Γ.arc r
  coupon c := f ∘ Γ.coupon c
  isThick_arc r := isThick_diffeomorph_comp f hf (Γ.isThick_arc r)
  isThick_coupon c := isThick_diffeomorph_comp f hf (Γ.isThick_coupon c)
  arc_eq_coupon c top i := by
    obtain ⟨δ, hδ, h⟩ := Γ.arc_eq_coupon c top i
    exact ⟨δ, hδ, fun s hs z hz t ht => congrArg f (h s hs z hz t ht)⟩
  coupon_disjoint c c' h := by
    rw [image_comp, image_comp]
    exact (disjoint_image_iff f.injective).2 (Γ.coupon_disjoint c c' h)
  arc_disjoint r r' h := by
    rw [image_comp, image_comp]
    exact (disjoint_image_iff f.injective).2 (Γ.arc_disjoint r r' h)
  arc_coupon r c p hp q hq h := Γ.arc_coupon r c p hp q hq (f.injective h)
  end_notMem r e h hm := Γ.end_notMem r e h (f.injective.mem_set_image.1 (hb ▸ hm))

end FurtherTheorems.GraphHQFT

end
