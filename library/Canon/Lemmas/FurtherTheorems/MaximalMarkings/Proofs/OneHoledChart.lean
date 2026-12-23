/-
A chart of the piece inside a one-holed torus, with both holes over the cut.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.PieceCases
import Canon.Lemmas.BordismPresentation.Markings.Lego.SeamLoop
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.OneHoledPiece
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Row
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Turn

/-!
# The two holes over the cut of a one-holed torus

The cut of a one-holed torus has the same pair of pants on both sides.  Two boundary circles of the
standard pair of pants lie over it, and a symmetry makes them the circles of the two holes.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_oneHoledChart`
-/

open scoped Manifold ContDiff
open Metric Set Topology Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass
open FurtherNotions.LegoGraph (IsModelMap)

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {c U : Set S} {M : Marking X}

/-- A symmetry of the standard pair of pants carries the outer circle to any other. -/
theorem exists_isModelMap_outer {C : Set ℂ} (hC : C ∈ circles 2 pantsHoles) :
    ∃ σ : ℂ → ℂ, IsModelMap σ 2 pantsHoles ∧ σ '' sphere 0 2 = C := by
  obtain ⟨ρ, hρ, v0, v1, -⟩ := FurtherNotions.LegoGraph.exists_tripodRotation
  have key : ∀ σ, IsModelMap σ 2 pantsHoles → σ outerPoint ∈ C → σ '' sphere 0 2 = C :=
    fun σ hσ h => BordismPresentation.GenusZero.eq_of_mem_pantsCircles
      (hσ.image_mem_circles _ (mem_insert _ _)) hC (mem_image_of_mem σ (by simp [outerPoint])) h
  rcases BordismPresentation.GenusZero.mem_pantsCircles.1 hC with rfl | rfl | rfl
  · exact ⟨id, FurtherNotions.LegoGraph.isModelMap_of_forall_notMem (k := Homeomorph.refl ℂ)
      fun _ _ => rfl, image_id _⟩
  · exact ⟨ρ ∘ ρ, hρ.comp hρ, key _ (hρ.comp hρ) 
      (by simp [v0, v1, leftPoint, sub_eq_add_neg, add_comm (-1 : ℂ)])⟩
  · exact ⟨ρ, hρ, key ρ hρ (by simp [v0, rightPoint])⟩

/-- **A chart with both holes over the cut** of a one-holed torus. -/
theorem exists_oneHoledChart (hU : IsOpen U) (hUM : IsCutComponent I (M.curves \ {c}) U)
    (hT : IsOfType U 1 0 1) (hc : c ∈ M.curves) (hcU : c ⊆ U) :
    ∃ φ : ℂ → S, IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ ∧
      φ '' openHoledDisc 2 pantsHoles = U \ c ∧ ∀ a ∈ pantsHoles, φ '' holeCircle a = c := by
  obtain ⟨hP, h3⟩ := isOfType_sdiff_cut hU hUM hT hc hcU
  have hUb : Disjoint U (I.boundary S) :=
    disjoint_left.2 fun x hx => (mem_region.1 (subset_region hUM hx)).1
  obtain ⟨x, hx, hPx⟩ := id hP
  rcases M.exists_chart x hx with ⟨R, a, G, D, φ, ⟨ha, hd, v, hv, -⟩, hφ, hxφ, -⟩ | ⟨h, -⟩
  swap
  · exact absurd ((hPx ▸ h3).type_unique h).2.2 (by norm_num)
  have hφP : φ '' openHoledDisc R a = U \ c :=
    (eq_connectedComponentIn_of_mem hφ.2.2.1 hxφ).trans hPx.symm
  have h2 := (Marking.isOfType_image ((norm_nonneg v).trans_lt hv) (fun z hz => (ha z hz).2) hd
    hφ).type_unique (hφP ▸ h3)
  obtain ⟨T, hT', -⟩ := FurtherNotions.LegoGraph.exists_isModelMap_row ha hd (by omega)
  obtain ⟨hφ₁, hφ₁P⟩ := hT'.isPieceChart hφ
  have hcP : c ⊆ closure (U \ c) := fun y hy => by
    obtain ⟨γ, hγ, hγc⟩ := M.isSimpleClosedCurve c hc
    refine by_contra fun h => (isPlanarAt_of_notMem_boundary X
      (disjoint_left.1 hUb (hcU hy))).not_subset_range (Filter.inter_mem (hU.mem_nhds (hcU hy))
        (isClosed_closure.isOpen_compl.mem_nhds h)) hγ fun z hz => ?_
    exact hγc ▸ by_contra fun hzc => hz.2 (subset_closure ⟨hz.1, hzc⟩)
  have key := fun {ψ : ℂ → S} (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2
      pantsHoles ψ) hψP => BordismPresentation.Markings.exists_circle_over M.pairwise_disjoint hU
    hUb hT (sdiff_union_of_subset hcU).symm hc (M.isSimpleClosedCurve c hc).isConnected.nonempty hcP
    hψ hψP
  obtain ⟨C, hC, hCc⟩ := (key hφ₁ (hφ₁P.trans hφP)).1
  obtain ⟨σ, hσ, hσC⟩ := exists_isModelMap_outer hC
  obtain ⟨hφ₂, hφ₂P⟩ := hσ.isPieceChart hφ₁
  have hφ₂P' := hφ₂P.trans (hφ₁P.trans hφP)
  exact ⟨_, hφ₂, hφ₂P', fun a ha => image_holeCircle_eq (key hφ₂ hφ₂P').2
    (by rwa [image_comp, hσC]) ha⟩

end FurtherTheorems.MaximalMarkings
