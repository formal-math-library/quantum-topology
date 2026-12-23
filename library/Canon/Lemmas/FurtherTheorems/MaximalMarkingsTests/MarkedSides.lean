/-
The marked points on the two sides of a cut of a sphere with four holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.FusionTarget
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.StarEdges
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.Subdivision

/-!
# The marked points on the two sides of a cut

A cut of a sphere with four holes separates the marked points of the boundary circles.  A chart
draws them as lowest points inside and outside a circle.  Isotopies of the cut keep them.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.covers`: a chart of a sphere with four holes.
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.image_vertices_eq_or`: the marked points on the sides.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N K L : Marking X} {R R' b b' r r' : ℝ} {a a' : Finset ℂ} {φ φ' : ℂ → S}
  {B B' : Set ℂ}

omit [ChartedSpace H S] [IsManifold I ∞ S] in
/-- An injective map of a compact set draws only the closure of a set into the closure of its
image. -/
theorem mem_closure_of_apply_mem [T2Space S] {K T : Set ℂ} (hK : IsCompact K)
    (hφ : ContinuousOn φ K) (hi : InjOn φ K) (hT : T ⊆ K) {z : ℂ} (hz : z ∈ K)
    (h : φ z ∈ closure (φ '' T)) : z ∈ closure T := by
  have hK' := closure_minimal hT hK.isClosed
  obtain ⟨w, hw, e⟩ := closure_minimal (image_mono subset_closure)
    ((hK.of_isClosed_subset isClosed_closure hK').image_of_continuousOn (hφ.mono hK')).isClosed h
  exact hi (hK' hw) hz e ▸ hw

/-- A chart which covers a sphere with four holes is bijective. -/
theorem bijOn_fourHoles (hS : IsOfType S 0 4 0) (hR : IsRowDisc R a)
    (hφ : IsPieceChart X ∅ X.markedPoints R a φ) : BijOn φ (holedDisc R a) univ := by
  obtain ⟨ψ, -, -, hψ, hb, -⟩ := exists_isAMove_fourHoles X hS
  have h₄ := (isRoundCut_four (b := 1) (.inr rfl)).1
  obtain ⟨ρ, -, hρ, -, he⟩ := exists_chartChange ⟨by norm_num, h₄.hole, h₄.disjoint⟩ hR hψ hφ
    (((isCutComponent_empty_iff X hS).1 hψ.2.2.1).trans
      ((isCutComponent_empty_iff X hS).1 hφ.2.2.1).symm)
  exact (hb.comp hρ).congr he

/-- The only cut of a sphere with four holes is drawn in a chart which covers the surface. -/
theorem IsDrawnCut.covers (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1)
    (h : IsDrawnCut R a φ b r M L) : M.curves = {φ '' sphere (b : ℂ) r} ∧ L.curves = ∅ ∧
      L.points = ∅ ∧ IsPieceChart X ∅ X.markedPoints R a φ ∧
        φ '' openHoledDisc R a = I.interior S ∧ BijOn φ (holedDisc R a) univ := by
  obtain ⟨c, hc⟩ := ncard_eq_one.1 hM
  have hφ := h.isLowerChart.isPieceChart
  have hφc : φ '' sphere (b : ℂ) r = c := hc.subset (h.curves ▸ mem_insert _ _)
  have hL : L.curves = ∅ := eq_empty_of_forall_notMem fun d hd =>
    not_subset_piece (isCutSystem L) hφ.2.2.1 hd ((show d = c from hc.subset
      (h.curves ▸ mem_insert_of_mem _ hd)) ▸ hφc ▸ image_mono h.isRoundCut.subset)
  have hL' : L.points = ∅ := subset_empty_iff.1 (L.points_subset.trans (by simp [hL]))
  rw [hL, hL', empty_union] at hφ
  exact ⟨hφc ▸ hc, hL, hL', hφ, (isCutComponent_empty_iff X hS).1 hφ.2.2.1,
    bijOn_fourHoles hS h.isLowerChart.isRowDisc hφ⟩

/-- A chart which covers the surface draws the marked points as the lowest points of the circles. -/
theorem IsRowDisc.image_vertices (hR : IsRowDisc R a) (hφ : IsPieceChart X ∅ X.markedPoints R a φ)
    (hb : BijOn φ (holedDisc R a) univ) : φ '' vertices R a = X.markedPoints := by
  refine subset_antisymm (image_subset_iff.2 hφ.2.2.2.2.2) fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
  have hC : IsCutSystem I (∅ : Set (Set S)) ∅ := by constructor <;> simp
  exact mem_image_of_mem φ (hC.mem_vertices (by linarith [hR.half_lt]) (by rwa [empty_union]) hz
    (fun hzo => (mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem φ hzo))).1
      (X.markedPoints_subset hx)) (.inr hx))

/-- **The marked points on one side of a cut** are the lowest points there. -/
theorem IsSides.closure_inter_markedPoints (hB : IsSides b r B B') (h : IsRoundCut R a b r)
    (hR : IsRowDisc R a) (hφ : IsPieceChart X ∅ X.markedPoints R a φ)
    (hb : BijOn φ (holedDisc R a) univ) :
    closure (φ '' (openHoledDisc R a \ B')) ∩ X.markedPoints = φ '' (vertices R a ∩ B) := by
  have := X.t2Space
  obtain ⟨hBc, hBc', hBu, hBi⟩ := hB.spec
  have hD := vertices_subset_holedDisc hR.mem hR.half_lt
  have hsub : openHoledDisc R a \ B' ⊆ holedDisc R a :=
    sdiff_subset.trans (openHoledDisc_subset R a)
  rw [← hR.image_vertices hφ hb]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨hx, v, hv, rfl⟩
    exact ⟨v, ⟨hv, closure_minimal (fun w hw => (hBu.superset (mem_univ w)).resolve_right hw.2) hBc
      (mem_closure_of_apply_mem (isCompact_holedDisc R a) hφ.1 hb.injOn hsub (hD hv) hx)⟩, rfl⟩
  · rintro _ ⟨v, ⟨hv, hvB⟩, rfl⟩
    refine ⟨((hφ.1 v (hD hv)).mono hsub).mem_closure_image ?_, mem_image_of_mem φ hv⟩
    obtain ⟨C, hC, hvC⟩ := exists_circle_of_vertex (by linarith [hR.half_lt]) hv
    rw [sdiff_eq, inter_comm]
    exact hBc'.isOpen_compl.inter_closure ⟨fun hv' => (vertex_bounds hR.mem hR.half_lt hv).2.2
      (h.subset (hBi ⟨hvB, hv'⟩)), (circle_spec (by linarith [hR.half_lt])
        (fun w hw => (hR.mem w hw).2) hR.pairwise hC hvC).2.2⟩

/-- **Isotopies keep the marked points on the sides of a cut.** -/
theorem IsDrawnCut.image_vertices_eq_or [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0)
    (hM : M.curves.ncard = 1) (hMN : IsSame M N) (h : IsDrawnCut R a φ b r M L)
    (h' : IsDrawnCut R' a' φ' b' r' N K) :
    φ '' (vertices R a ∩ closedBall (b : ℂ) r) = φ' '' (vertices R' a' ∩ closedBall (b' : ℂ) r') ∨
      φ '' (vertices R a ∩ closedBall (b : ℂ) r) = φ' '' (vertices R' a' ∩ (ball (b' : ℂ) r')ᶜ) := by
  obtain ⟨g, -, hc, -⟩ := isSame_iff.1 hMN
  have hN : N.curves.ncard = 1 := by
    rw [← hc, curves_image, ncard_image_of_injective _ (g : S ≃ₜ S).injective.image_injective, hM]
  obtain ⟨-, -, -, hφ, hint, hb⟩ := h.covers hS hM
  obtain ⟨-, -, -, hφ', hint', hb'⟩ := h'.covers hS hN
  have hB : IsSides b r (closedBall (b : ℂ) r) (ball (b : ℂ) r)ᶜ := .inl ⟨rfl, rfl⟩
  have hB' : IsSides b' r' (closedBall (b' : ℂ) r') (ball (b' : ℂ) r')ᶜ := .inl ⟨rfl, rfl⟩
  have hg : ∀ x ∈ X.markedPoints, (g : S ≃ₜ S) x = x := fun x hx =>
    homeoGroup_le_fixing g.2 x (X.markedPoints_subset hx)
  have hV := isCutComponent_image g (h.isCutComponent hB)
  rw [← curves_image, hc] at hV
  have e : closure ((g : S ≃ₜ S) '' (φ '' (openHoledDisc R a \ (ball (b : ℂ) r)ᶜ))) ∩
      X.markedPoints = φ '' (vertices R a ∩ closedBall (b : ℂ) r) := by
    rw [← hB.closure_inter_markedPoints h.isRoundCut h.isLowerChart.isRowDisc hφ hb,
      ← (g : S ≃ₜ S).image_closure]
    ext x
    refine and_congr_left fun hx => ⟨?_, fun h => ⟨x, h, hg x hx⟩⟩
    rintro ⟨y, hy, e⟩
    rwa [← (g : S ≃ₜ S).injective (e.trans (hg x hx).symm)]
  have hVU : (g : S ≃ₜ S) '' (φ '' (openHoledDisc R a \ (ball (b : ℂ) r)ᶜ)) ⊆
      φ' '' openHoledDisc R' a' := fun x hx => by
    rw [hint', ← ModelWithCorners.compl_boundary]
    exact (mem_region.1 (subset_region hV hx)).1
  rw [← e, ← hB'.closure_inter_markedPoints h'.isRoundCut h'.isLowerChart.isRowDisc hφ' hb',
    ← hB'.symm.closure_inter_markedPoints h'.isRoundCut h'.isLowerChart.isRowDisc hφ' hb']
  exact (h'.eq_side_or hB' hV hVU).imp (fun e => by rw [e]) fun e => by rw [e]

/-- The lowest points inside a round cut are those of the holes there. -/
theorem IsRoundCut.ncard_vertices_inter (h : IsRoundCut R a b r) :
    (vertices R a ∩ closedBall (b : ℂ) r).ncard = (innerHoles a b r).card := by
  have hre : ∀ z ∈ a, ((z.re : ℝ) : ℂ) = z := fun z hz =>
    Complex.ext rfl (by simp [(h.hole z hz).1])
  have e : vertices R a ∩ closedBall (b : ℂ) r =
      (fun y : ℝ => (y - Complex.I / 2 : ℂ)) '' innerHoles a b r := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨rfl | ⟨z, hz, rfl⟩, hv⟩
      · exact (h.notMem_closedBall hv).elim
      · have h₁ := (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hv)
        have h₂ := h.bounds.2 z.re ((hre z hz).symm ▸ hz)
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.I_re, zero_div, sub_zero,
          Complex.ofReal_re] at h₁
        exact ⟨z.re, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, by
          rcases h₂ with h₂ | h₂ <;> linarith⟩, congrArg (· - Complex.I / 2) (hre z hz)⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hya, hyr⟩ := Finset.mem_filter.1 hy
      have hya := h.mem_image_re.1 hya
      refine ⟨.inr ⟨y, hya, rfl⟩, mem_closedBall_iff_norm.2 ?_⟩
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h₂ := h.bounds.2 y hya
      norm_num
      rcases h₂ with h₂ | h₂ <;> linarith
  rw [e, ncard_image_of_injective _ fun x y h => by simpa using h, ncard_coe_finset]

end FurtherTheorems.MaximalMarkings
