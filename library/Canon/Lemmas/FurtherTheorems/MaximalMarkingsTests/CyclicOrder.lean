/-
The cyclic order of the edges of a marking of a pair of pants.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LegOrder
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.DrawnEdges
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.Tripod

/-!
# The cyclic order of the edges

The edges of a marking without cuts lead to the boundary circles in a cyclic order, which depends
only on the orientation.  So two charts which draw them below the holes put the circles in the same
cyclic order, and a half twist leads to a marking of a pair of pants which no homeomorphism that
preserves the orientation and fixes the boundary matches with the first one.

## Main results

* `FurtherTheorems.MaximalMarkings.eq_of_edges`: two charts which draw the same edges.
* `FurtherTheorems.MaximalMarkings.image_edges_ne`: the half twist changes the edges.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open FurtherNotions.LegoGraph (pantsHoles_spec)
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {φ ψ : ℂ → S} {R : ℝ} {a : Finset ℂ} {M N P Q : Marking X}

/-- The standard pair of pants is a disc with a row of holes. -/
theorem isRowDisc_pants : IsRowDisc 2 pantsHoles :=
  ⟨by norm_num, pantsHoles_spec, pairwise_pantsHoles⟩

omit [FiniteDimensional ℝ E] in
/-- A chart which covers a pair of pants is bijective. -/
theorem bijOn_chart (hS : IsOfType S 0 3 0) (h : IsRowDisc R a)
    (hφ : IsPieceChart X ∅ X.markedPoints R a φ) : BijOn φ (holedDisc R a) univ := by
  obtain ⟨ψ, hψ, hb, hint⟩ := exists_pantsChart X hS
  obtain ⟨ρ, -, hρ, -, he⟩ := exists_chartChange isRowDisc_pants h hψ hφ
    (hint.trans ((isCutComponent_empty_iff X hS).1 hφ.2.2.1).symm)
  exact (hb.comp hρ).congr he

/-- **The cyclic order of the edges.**  Two charts which draw the edges of a marking without cuts
below the holes agree on the lowest points of all circles if they agree on one of them. -/
theorem eq_of_edges (h : IsRowDisc R a) (hM : M.curves = ∅)
    (hφ : IsPieceChart X ∅ X.markedPoints R a φ) (hint : φ '' openHoledDisc R a = I.interior S)
    (hi : InjOn φ (holedDisc R a)) (hs : ∀ A ∈ M.edges, A ⊆ φ '' lowerHalf R a)
    (hψ : IsPieceChart X ∅ X.markedPoints R a ψ) (hint' : ψ '' openHoledDisc R a = I.interior S)
    (ht : ∀ A ∈ M.edges, A ⊆ ψ '' lowerHalf R a) {v₀ v : ℂ} (hv₀ : v₀ ∈ vertices R a)
    (h₀ : ψ v₀ = φ v₀) (hv : v ∈ vertices R a) : ψ v = φ v := by
  obtain ⟨L, p, hL, hLM⟩ := exists_isLowerStar_edges h hM hψ hint' ht
  obtain ⟨L', p', hL', hLM'⟩ := exists_isLowerStar_edges h hM hφ hint hs
  obtain ⟨ρ, hc, hb, hbo, he⟩ := exists_chartChange h h hφ hψ (hint.trans hint'.symm)
  have hsub := openHoledDisc_subset R a
  have hvD := vertices_subset_holedDisc h.mem h.half_lt
  have hLD : ∀ v ∈ vertices R a, L v ⊆ holedDisc R a := fun v hv z hz =>
    (hL.subset_lowerHalf h hv hz).1
  have hp := fun v hv => (hL.subset v hv ⟨(hL.isArc v hv).left_mem, (hL.isArc v hv).ne⟩).1
  have ho : IsOrientationPreservingAt ρ p := by
    have hopen := isOpen_openHoledDisc R a
    refine (preservesOrientationAt_comp_iff (hφ.2.2.2.1 _ (hbo.mapsTo (hp v hv))) hopen
      (hc.mono hsub) hbo.injOn (hp v hv)).1 ((hψ.2.2.2.1 p (hp v hv)).congr ?_)
    filter_upwards [hopen.mem_nhds (hp v hv)] with w hw
    exact (he (hsub hw)).symm
  have hleg : ∀ v ∈ vertices R a, ρ v ∈ vertices R a ∧ ρ '' L v = L' (ρ v) := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := hLM'.subset (hLM.superset (mem_image_of_mem _ hv))
    have hρ : ρ '' L v = L' w := by
      refine (hi.image_eq_image_iff (image_subset_iff.2 fun z hz => hb.mapsTo (hLD v hv hz))
        fun z hz => (hL'.subset_lowerHalf h hw hz).1).1 ?_
      rw [← image_comp]
      exact ((he.mono (hLD v hv)).image_eq).trans hwv.symm
    have hvw : ρ v = w := by
      by_contra hne
      obtain ⟨z, hz, hzv⟩ := hbo.surjOn (hL'.subset w hw
        ⟨hρ.subset (mem_image_of_mem ρ (hL.isArc v hv).right_mem), hne⟩).1
      exact (vertex_bounds h.mem h.half_lt hv).2.2 (hb.injOn (hsub hz) (hvD hv) hzv ▸ hz)
    exact hvw ▸ ⟨hw, hρ⟩
  rw [← he (hvD hv), Function.comp_apply, hL.eq_of_image h hL' hb.injOn ho
    (fun v hv => (hleg v hv).1) (fun v hv => (hleg v hv).2) hv₀ (hi (hb.mapsTo (hvD hv₀)) (hvD hv₀)
      ((he (hvD hv₀)).trans h₀)) hv]

/-- Homeomorphisms which preserve the orientation and fix the boundary carry a chart which covers
the surface to such a chart. -/
theorem isPieceChart_homeo_comp (h : homeoGroup X.orientation (∅ : Set S))
    (hφ : IsPieceChart X ∅ X.markedPoints R a φ) (hint : φ '' openHoledDisc R a = I.interior S) :
    IsPieceChart X ∅ X.markedPoints R a ((h : S ≃ₜ S) ∘ φ) ∧
      ((h : S ≃ₜ S) ∘ φ) '' openHoledDisc R a = I.interior S := by
  have hb : ∀ T ⊆ I.boundary S, (h : S ≃ₜ S) '' T = T := fun T hT =>
    (image_congr fun x hx => homeoGroup_le_fixing h.2 x (hT hx)).trans (image_id' T)
  refine ⟨by simpa [hb _ X.markedPoints_subset] using isPieceChart_comp h hφ, ?_⟩
  rw [image_comp, hint, ← ModelWithCorners.compl_boundary, (h : S ≃ₜ S).image_compl,
    hb _ Subset.rfl]

/-- **A half twist changes the edges** of a marking of a pair of pants without cuts, also up to
homeomorphisms which preserve the orientation and fix the boundary. -/
theorem image_edges_ne (hS : IsOfType S 0 3 0) (hN : N.curves = ∅)
    (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hs : ∀ A ∈ M.edges, A ⊆ (φ ∘ halfTwist) '' lowerHalf 2 pantsHoles)
    (ht : ∀ A ∈ N.edges, A ⊆ φ '' lowerHalf 2 pantsHoles)
    (h : homeoGroup X.orientation (∅ : Set S)) :
    (fun A => (h : S ≃ₜ S) '' A) '' M.edges ≠ N.edges := by
  intro he
  have hint := (isCutComponent_empty_iff X hS).1 hφ.2.2.1
  have hi := (bijOn_chart hS isRowDisc_pants hφ).injOn
  obtain ⟨hψ, hψi⟩ := isPieceChart_homeo_comp h (ArbitrarySeams.isPieceChart_comp_halfTwist hφ)
    (by rw [image_comp, halfTwist_image_open, hint])
  have hv := fun v (hv : v ∈ vertices 2 pantsHoles) =>
    homeoGroup_le_fixing h.2 (φ v) (X.markedPoints_subset (hφ.2.2.2.2.2 hv))
  have hl : leftPoint ∈ vertices 2 pantsHoles := by simp [PantsModel.vertices_eq]
  have hr : rightPoint ∈ vertices 2 pantsHoles := by simp [PantsModel.vertices_eq]
  have hD := vertices_subset_holedDisc isRowDisc_pants.mem isRowDisc_pants.half_lt
  have key := eq_of_edges isRowDisc_pants hN hφ hint hi ht hψ hψi (v₀ := outerPoint)
    (v := leftPoint) (fun A hA => ?_) (by simp [PantsModel.vertices_eq]) ?_ hl
  · rw [Function.comp_apply, Function.comp_apply, halfTwist_leftPoint, hv _ hr] at key
    have := congrArg Complex.re (hi (hD hr) (hD hl) key)
    norm_num [leftPoint, rightPoint] at this
  · obtain ⟨B, hB, rfl⟩ := he.superset hA
    rw [image_comp]
    exact image_mono (hs B hB)
  · rw [Function.comp_apply, Function.comp_apply, halfTwist_outerPoint,
      hv _ (by simp [PantsModel.vertices_eq])]

/-- Edges which no homeomorphism matches are different in all isotopic markings. -/
theorem edges_ne_of_equiv (hMN : ∀ h : homeoGroup X.orientation (∅ : Set S),
    (fun A => (h : S ≃ₜ S) '' A) '' M.edges ≠ N.edges) (hP : M ≈ P) (hQ : N ≈ Q) :
    P.edges ≠ Q.edges := by
  intro h
  obtain ⟨g, hg, -, -, hPe, -⟩ := hP
  obtain ⟨k, hk, -, -, hNe, -⟩ := Setoid.symm hQ
  refine hMN ⟨(k * g : Homeomorph.fixing (I.boundary S)), mem_homeoGroup_of_isotopic
    (Homeomorph.mem_isotopicToOne.1 (mul_mem hk hg))⟩ ?_
  rw [hNe, ← h, hPe, image_image]
  exact image_congr fun A _ => image_comp (k : S ≃ₜ S) (g : S ≃ₜ S) A

end FurtherTheorems.MaximalMarkings
