/-
Lemmas only: a point is a frame without windows.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.OneFrame

/-!
# Frames without windows

A point of a surface is a frame without windows, and each system of circles off the point follows it
freely.

## Main results

* `FurtherProofs.ContactClass.isFrame_singleton`: the frame.
* `FurtherProofs.ContactClass.followsFreely_singleton`: the circles.
-/

open Set Function FloerAnalysis FloerAnalysis.MOV HeegaardFloer
open FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality.OneSurface
open scoped Manifold

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {κ : Type*} [IsEmpty κ]

/-- **A point is a frame** without windows. -/
theorem isFrame_singleton [T1Space S] (w : S) (Ψ : κ → OpenPartialHomeomorph S ℂ) :
    IsFrame {w} Ψ :=
  ⟨isClosed_singleton, isPathConnected_singleton w, isEmptyElim, isEmptyElim⟩

/-- **A system of circles off a point** follows it freely. -/
theorem followsFreely_singleton [RiemannSurface S] {w : S} {d : ℕ} {a : Fin d → Circle → S}
    (h : IsSystem {w} a) (Ψ : κ → OpenPartialHomeomorph S ℂ) (ζ : ℂ) :
    FollowsFreely {w} Ψ ζ (range fun i => range (a i)) := by
  have hw : ∀ i, w ∉ range (a i) := fun i => disjoint_singleton_right.1 (h.disjoint_avoid i)
  have hcl : IsClosed (⋃ i, range (a i)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (h.isSmoothEmbedding i).contMDiff.continuous).isClosed
  refine ⟨⟨?_, isEmptyElim⟩, {w}, isClosed_singleton, subset_rfl, isEmptyElim, ?_, ?_, w, rfl, ?_⟩
  · rw [sUnion_range, disjoint_singleton_left, mem_iUnion]
    exact fun ⟨i, hi⟩ => hw i hi
  · rw [sUnion_range, compl_union, inter_comm, ← sdiff_eq]
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) hcl.isOpen_compl
      h.isPreconnected_compl (fun x _ => BoundarylessManifold.isInteriorPoint) (finite_singleton w)
  · rintro _ ⟨i, rfl⟩ hi
    exact hw i ((hi ⟨1, rfl⟩ : a i 1 = w) ▸ ⟨1, rfl⟩)
  · refine mem_closure_iff_nhdsWithin_neBot.2 (Filter.neBot_iff.2 fun h0 => ?_)
    have ho := (chartAt ℂ w).isOpen_image_of_subset_source
      ((isOpen_singleton_iff_punctured_nhds w).2 h0) (singleton_subset_iff.2 (mem_chart_source ℂ w))
    rw [image_singleton] at ho
    exact not_isOpen_singleton _ ho

/-- **The circles of two vertices on one surface** follow the basepoint freely. -/
theorem followsFreely_basepoint {X : BasedThreeManifold} {s : X.SpinClass}
    {n n' : FloerVertex X Flavour.hat s} (hg : 0 < n.diagram.genus)
    (hb : n'.diagram.lowerBody = n.diagram.lowerBody)
    (Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ) (ζ : ℂ) :
    FollowsFreely {n.diagram.basepoint} Ψ ζ (range fun i =>
        n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ n'.diagram.lower i)) ∧
      FollowsFreely {n.diagram.basepoint} Ψ ζ (range fun i =>
        n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ n'.diagram.upper i)) := by
  have hover := n.isOver_stage hg
  obtain ⟨c, φ, hφ, g'⟩ := exists_isSystemPair (n.stage hg) (by
    rw [hover.basepoint_eq, n.inclusion_basepoint]) n' (genus_eq_of_lowerBody_eq hb ▸ hg)
    ((upperBody_eq_of_lowerBody_eq hb).trans hover.upperBody_eq)
  have hpre : ∀ u : Fin (n'.diagram.genus + 1 - 1) → Circle → n'.diagram.Surface,
      (range fun i => n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ u i)) =
        range fun i => range (φ ∘ u (Fin.cast c i)) := fun u => by
    rw [← hφ]
    refine ((finCongr c).surjective.range_comp _).symm.trans (congrArg range (funext fun i => ?_))
    rw [comp_apply, comp_assoc, range_comp]
    exact n.diagram.isDiagram.complexStructure.isEmbedding.injective.preimage_image _
  have hw : range (n.stage hg).diagram.w = {n.diagram.basepoint} := range_const (ι := Fin 1)
  rw [hpre, hpre]
  exact ⟨followsFreely_singleton (hw ▸ g'.lower) Ψ ζ, followsFreely_singleton (hw ▸ g'.upper) Ψ ζ⟩

end FurtherProofs.ContactClass
