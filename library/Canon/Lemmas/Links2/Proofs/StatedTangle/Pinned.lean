/-
Stated tangles with prescribed end points on the surface.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation
import Canon.Lemmas.Links2.SurfaceTangle.Ends
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinned
import Canon.Published2.SurfaceTangle.EndPoints

/-!
# Stated tangles with prescribed end points

Framed curves are pinned at points of the surface when their ends lie over these points, one over
each.  Bands have their ends over the points when the connected parts of the bands over the
boundary do.  For bands which run along framed curves both mean the same.

## Main results

* `Published2.Links.StatedTangle.exists_endClass_equiv`: the ends of the curves are the connected
  parts of the bands over the boundary.
* `Published2.Links.StatedTangle.isPinned_iff`: the curves are pinned at the points exactly when
  the bands have their ends over them.
-/

noncomputable section

open Set Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]

/-- The ends of the bands of a tangle are the connected parts of the bands over the boundary. -/
theorem exists_endClass_equiv {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {B : Set (F × ℝ)}
    (hB : B = bandSystemSet c a) :
    ∃ ε : Fin m × Bool ≃ ConnectedComponents ↥(B ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F),
      ∀ e p, p.1 ∈ endSegment a e → ConnectedComponents.mk p = ε e := by
  subst hB
  have hmem (e : Fin m × Bool) {p : F × ℝ} (hp : p ∈ endSegment a e) :
      p ∈ bandSystemSet c a ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F :=
    ⟨(h.endSegment_subset e hp).1,
      TangleStack.mem_boundary_prod_real_iff.1 (h.endSegment_subset e hp).2⟩
  have h0 (e : Fin m × Bool) : a e.1 (endParam e.2, 0) ∈ endSegment a e :=
    ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hmk (e : Fin m × Bool) (p : ↥(bandSystemSet c a ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F))
      (hp : p.1 ∈ endSegment a e) :
      ConnectedComponents.mk p = ConnectedComponents.mk ⟨_, hmem e (h0 e)⟩ := by
    have hpre : IsPreconnected ((↑) ⁻¹' endSegment a e :
        Set ↥(bandSystemSet c a ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F)) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 fun _ => hmem e]
      exact h.isPreconnected_endSegment e
    exact ConnectedComponents.coe_eq_coe'.2 (hpre.subset_connectedComponent (h0 e) hp)
  refine ⟨Equiv.ofBijective (fun e => ConnectedComponents.mk ⟨_, hmem e (h0 e)⟩)
    ⟨fun e e' he => ?_, fun x => ?_⟩, hmk⟩
  · have hsub := h.subset_endSegment_of_isPreconnected
      ((isPreconnected_connectedComponent (x := (⟨_, hmem e' (h0 e')⟩ :
        ↥(bandSystemSet c a ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F)))).image _
          continuous_subtype_val.continuousOn)
      (by
        rintro _ ⟨y, -, rfl⟩
        exact ⟨y.2.1, TangleStack.mem_boundary_prod_real_iff.2 y.2.2⟩)
      (mem_image_of_mem _ mem_connectedComponent) (h0 e')
    exact h.eq_of_mem_endSegment (h0 e)
      (hsub (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 he)))
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨e, he⟩ := h.exists_mem_endSegment p.2.1 (TangleStack.mem_boundary_prod_real_iff.2 p.2.2)
    exact ⟨e, (hmk e p he).symm⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **Prescribed end points agree.**  Framed curves are pinned at the points `b i` exactly when the
bands along them have their ends over these points. -/
theorem isPinned_iff {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : IsBandsOf α T) {k : ℕ} (b : Fin k → F) :
    α.IsPinned b ↔ SurfaceTangle.HasEndsOver T b := by
  obtain ⟨c, a, hp, hT, -, ha⟩ := h
  obtain ⟨ε, hε⟩ := exists_endClass_equiv hp (congrArg Prod.fst hT)
  have hend (e : α.End) : (α.endPoint e).proj.1 = (a e.1 (endTime e.2, 0)).1 :=
    congrArg Prod.fst (ha e.1 _ (endTime_mem_Icc e.2)).1
  have hpt (p : ↥(T.1.1 ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F)) :
      ∃ e : α.End, ConnectedComponents.mk p = ε e ∧ p.1.1 = (α.endPoint e).proj.1 := by
    obtain ⟨e, he⟩ := hp.exists_mem_endSegment ((congrArg Prod.fst hT).le p.2.1)
      (TangleStack.mem_boundary_prod_real_iff.2 p.2.2)
    exact ⟨e, hε e p he, (hp.fst_eq_of_mem_endSegment he).trans (hend e).symm⟩
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.symm.trans ε, fun p => ?_⟩
    obtain ⟨e, he, hpe⟩ := hpt p
    rw [hpe, hf, he]
    simp
  · rintro ⟨f, hf⟩
    refine ⟨ε.trans f.symm, fun e => ?_⟩
    obtain ⟨p, hpe⟩ := ConnectedComponents.surjective_coe (ε e)
    obtain ⟨e', he, hp'⟩ := hpt p
    obtain rfl : e' = e := ε.injective (he.symm.trans hpe)
    rw [← hp', hf, hpe]
    rfl

end Published2.Links.StatedTangle
