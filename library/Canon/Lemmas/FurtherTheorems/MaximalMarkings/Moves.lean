/-
F-moves and A-moves drawn in the chart of a piece.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.AddCut
import Canon.FurtherTheorems.MaximalMarkings

/-!
# F-moves and A-moves in a chart

A round cut around the last holes in the chart of a piece is removed by an F-move.  Two round cuts
in the chart of a sphere with four holes are exchanged by an A-move.

## Main results

* `FurtherTheorems.MaximalMarkings.agreeOutside_of_stars`: markings which agree outside a piece.
* `FurtherTheorems.MaximalMarkings.IsRoundCut.exists_isFMove`: a cut which an F-move removes.
* `FurtherTheorems.MaximalMarkings.exists_isAMove`: two cuts which an A-move exchanges.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C C' : Set (Set S)} {P U O : Set S} {R : ℝ} {a : Finset ℂ} {b r : ℝ} {φ : ℂ → S}
  {M N : Marking X}

omit [IsManifold I ∞ S] in
/-- Further curves in one piece keep the other pieces. -/
theorem isCutComponent_iff_of_disjoint (hO : IsCutComponent I C O)
    (hC : {c ∈ C' | ¬ c ⊆ O} = C) (hU : Disjoint U O) :
    IsCutComponent I C' U ↔ IsCutComponent I C U := by
  have hCC : C ⊆ C' := fun c hc => (hC.symm.subset hc).1
  have hr : ∀ {V : Set S}, V ⊆ region I C → Disjoint V O → V ⊆ region I C' := fun hV hd x hx =>
    mem_region.2 ⟨(mem_region.1 (hV hx)).1, fun c hc hxc => by
      by_cases hcO : c ⊆ O
      · exact disjoint_left.1 hd hx (hcO hxc)
      · exact (mem_region.1 (hV hx)).2 c (hC.subset ⟨hc, hcO⟩) hxc⟩
  constructor
  · intro hU'
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hU').nonempty
    have hxr : x ∈ region I C := region_anti hCC (subset_region hU' hx)
    have hV : IsCutComponent I C (connectedComponentIn (region I C) x) := ⟨x, hxr, rfl⟩
    have hxV := mem_connectedComponentIn hxr
    have hVO := (eq_or_disjoint hO hV).resolve_left fun e => disjoint_left.1 hU hx (e ▸ hxV)
    have : U = connectedComponentIn (region I C) x := Subset.antisymm
      (subset_of_isPreconnected hV (isConnected_of_isCutComponent hU').isPreconnected
        ((subset_region hU').trans (region_anti hCC)) ⟨x, hx, hxV⟩)
      (subset_of_isPreconnected hU' isPreconnected_connectedComponentIn
        (hr (subset_region hV) hVO) ⟨x, hxV, hx⟩)
    exact this ▸ hV
  · intro hU'
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hU').nonempty
    have hUr := hr (subset_region hU') hU
    refine ⟨x, hUr hx, Subset.antisymm ((isConnected_of_isCutComponent hU').isPreconnected
      |>.subset_connectedComponentIn hx hUr) ?_⟩
    exact subset_of_isPreconnected hU' isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (region_anti hCC))
      ⟨x, mem_connectedComponentIn (hUr hx), hx⟩

/-- **Markings which differ in one piece.**  Markings with the same curves, points and stars outside
a piece of a cut system agree outside this piece. -/
theorem agreeOutside_of_stars (hO : IsCutComponent I C O) (hM : {c ∈ M.curves | ¬ c ⊆ O} = C)
    (hN : {c ∈ N.curves | ¬ c ⊆ O} = C) (hp : M.points \ O = N.points \ O)
    (hs : ∀ U, IsCutComponent I C U → U ≠ O → seamsIn M.edges U = seamsIn N.edges U ∧
      seamsIn M.distinguished U = seamsIn N.distinguished U) : Marking.AgreeOutside O M N := by
  have hMC : C ⊆ M.curves := fun c hc => (hM.symm.subset hc).1
  have hNC : C ⊆ N.curves := fun c hc => (hN.symm.subset hc).1
  have key : M.EdgesAgreeOff O N := edgesAgreeOff_of_stars
    (fun U hU => subset_or_disjoint_of_subset hMC hO hU)
    (fun U hU => subset_or_disjoint_of_subset hNC hO hU) fun U hd => by
      rw [isCutComponent_iff_of_disjoint hO hM hd, isCutComponent_iff_of_disjoint hO hN hd]
      refine ⟨Iff.rfl, fun hU => hs U hU ?_⟩
      rintro rfl
      exact (isConnected_of_isCutComponent hU).nonempty.ne_empty (disjoint_self.1 hd)
  exact ⟨⟨C, hMC, hO⟩, ⟨C, hNC, hO⟩, hM.trans hN.symm, hp, key.1, key.2⟩

omit [IsManifold I ∞ S] in
/-- No curve of a cut system lies in a piece. -/
theorem not_subset_piece (hC : IsCutSystem I C P) (hO : IsCutComponent I C O) {c : Set S}
    (hc : c ∈ C) : ¬ c ⊆ O := fun h => by
  obtain ⟨γ, -, rfl⟩ := hC.isSimpleClosedCurve c hc
  exact (mem_region.1 (subset_region hO (h (mem_range_self 1)))).2 _ hc (mem_range_self 1)

omit [IsManifold I ∞ S] in
/-- The curves of a cut system with one more curve in a piece. -/
theorem sep_insert (hC : IsCutSystem I C P) (hO : IsCutComponent I C O) {c : Set S}
    (hc : c ⊆ O) : {d ∈ insert c C | ¬ d ⊆ O} = C ∧ {d ∈ insert c C | d ⊆ O} = {c} := by
  have := fun d hd => not_subset_piece hC hO (c := d) hd
  constructor <;> ext d
  · refine ⟨fun h => h.1.resolve_left ?_, fun h => ⟨Or.inr h, this d h⟩⟩
    rintro rfl
    exact h.2 hc
  · refine ⟨fun h => h.1.resolve_right fun h' => this d h' h.2, ?_⟩
    rintro rfl
    exact ⟨Or.inl rfl, hc⟩

/-- A marking whose star in the chart of a piece is the standard one is drawn there. -/
theorem isDrawnBelow_of_star {G D : Set (Set ℂ)} (hG : IsStandardGraph R a G D)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) R a φ)
    (he : seamsIn M.edges (φ '' openHoledDisc R a) = (fun s => φ '' s) '' G)
    (hd : seamsIn M.distinguished (φ '' openHoledDisc R a) = (fun s => φ '' s) '' D) :
    IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ := by
  have hc := fun c hc => not_subset_piece (isCutSystem M) hφ.2.2.1 (c := c) hc
  refine ⟨⟨G, D, hG⟩, ?_, by simp, ?_, fun A hA => ?_⟩
  · rwa [sep_eq_self_iff_mem_true.2 hc]
  · rw [image_empty, sep_eq_empty_iff_mem_false]
    exact hc
  · obtain ⟨hz, -, v, hv, hv', rfl, rfl⟩ := hG
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := he.subset hA
    have hR := half_lt_of_vertex hv hv'
    refine ⟨segment ℝ v p, fun z hzp => ⟨segment_subset_holedDisc hz hv hv' hp hzp, ?_⟩,
      (convex_segment v p).isPreconnected, rfl, ?_⟩
    · exact (convex_halfSpace_im_le 0).segment_subset (x := v) (y := p)
        (show v.im ≤ 0 by linarith) (show p.im ≤ 0 by linarith [(vertex_bounds hz hR hp).1]) hzp
    · rw [image_singleton] at hd
      have h₀ : (-R * Complex.I : ℂ) ∈ vertices R a := mem_insert _ _
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hd.subset ⟨h, hA.2⟩
        exact injOn_image_leg hz hv hv' hφ hp h₀ this ▸ right_mem_segment ℝ v p
      · have : (-R * Complex.I : ℂ) = p := by_contra fun hne => (vertex_bounds hz hR h₀).2.2
          (segment_sdiff_subset hz hv hv' hp ⟨h, hne⟩)
        exact (hd.symm.subset (by rw [this]; rfl)).1

/-- A marking with a round cut in the chart of a piece, and edges in the lower half, is drawn
there. -/
theorem IsRoundCut.isDrawnBelow (h : IsRoundCut R a b r) (hR : 1 / 2 < R) (hC : IsCutSystem I C P)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ)
    (hc : M.curves = insert (φ '' sphere (b : ℂ) r) C) (hp : P ⊆ M.points) {D : Set (Set ℂ)}
    (he : ∀ A ∈ seamsIn M.edges (φ '' openHoledDisc R a), ∃ s ⊆ holedDisc R a ∩ {z | z.im ≤ 0},
      IsPreconnected s ∧ φ '' s = A ∧ (A ∈ M.distinguished ↔ s ∈ D)) :
    IsDrawnBelow M R a {sphere (b : ℂ) r} D φ := by
  obtain ⟨h₁, h₂⟩ := sep_insert hC hφ.2.2.1 (image_mono (f := φ) h.subset)
  refine ⟨⟨_, _, h.hole, h.disjoint, -((R + 1 / 2) / 2 : ℝ) * Complex.I, ?_, ?_, rfl, rfl⟩, ?_,
    by simpa using h.subset, ?_, he⟩
  · rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg] <;>
      linarith
  · simp
    linarith
  · rw [hc, h₁]
    exact ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, fun p hp' =>
      (hφ.2.2.2.2.2 hp').imp_left fun h => hp h⟩
  · rw [hc, h₂, image_singleton]

/-- **A round cut which an F-move removes.**  Let a marking be drawn in the chart of a piece.  A
round cut around the last holes may be added to it, and an F-move removes this cut. -/
theorem IsRoundCut.exists_isFMove (h : IsRoundCut R a b r) (h₁ : (innerHoles a b r).card ≤ 2)
    (h₂ : (outerHoles a b r).card ≤ 2) (hab : ∀ z ∈ a, z.re < b + r) (hM : IsMaximal M)
    (hφ : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = insert (φ '' sphere (b : ℂ) r) M.curves ∧
      N.points = insert (φ (b - r * Complex.I)) M.points ∧
      (∀ U, IsCutComponent I M.curves U → U ≠ φ '' openHoledDisc R a →
        seamsIn N.edges U = seamsIn M.edges U ∧
          seamsIn N.distinguished U = seamsIn M.distinguished U) ∧ IsFMove N M := by
  obtain ⟨⟨_, _, -, -, v, hv, hv', -⟩, hφ', -, hempty, -⟩ := id hφ
  have hc : {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc R a} = M.curves := by
    rw [image_empty, sep_eq_empty_iff_mem_false] at hempty
    exact sep_eq_self_iff_mem_true.2 hempty
  rw [hc] at hφ'
  obtain ⟨N, hN, hNc, hNp, hNs, hNe⟩ := h.exists_marking (isCutSystem M) hφ' h₁ h₂ (Or.inl rfl)
    (seamsIn M.edges) (seamsIn M.distinguished) fun U hU _ => hM U hU
  have hO : φ '' sphere (b : ℂ) r ⊆ φ '' openHoledDisc R a := image_mono h.subset
  refine ⟨N, hN, hNc, hNp, hNs, Or.inl ⟨R, a, b, r, φ, hab, agreeOutside_of_stars hφ'.2.2.1 ?_ hc ?_
    hNs, ?_, hφ⟩⟩
  · rw [hNc]
    exact (sep_insert (isCutSystem M) hφ'.2.2.1 hO).1
  · rw [hNp, insert_sdiff_of_mem]
    exact hO (mem_image_of_mem φ (by simp [abs_of_pos h.pos]))
  · exact h.isDrawnBelow (half_lt_of_vertex hv hv') (isCutSystem M) hφ' hNc
      (hNp ▸ subset_insert _ _) hNe

/-- The circles about `-1` and `1` in the standard sphere with four holes leave pairs of pants. -/
theorem isRoundCut_four {b : ℝ} (hb : b = -1 ∨ b = 1) : IsRoundCut 4 {-2, 0, 2} b 2 ∧
    (innerHoles {-2, 0, 2} b 2).card ≤ 2 ∧ (outerHoles {-2, 0, 2} b 2).card = 2 := by
  have hre : ({-2, 0, 2} : Finset ℂ).image Complex.re = {-2, 0, 2} := by
    simp [Finset.image_insert]
  have hd : ∀ w ∈ ({-2, 0, 2} : Finset ℂ), dist w b = 1 ∨ dist w b = 3 := by
    rcases hb with rfl | rfl <;> simp [dist_eq_norm] <;> norm_num
  refine ⟨⟨?_, ?_, two_pos, fun z hz => ?_⟩, ?_, ?_⟩
  · simp
    norm_num
  · simp [Set.pairwise_insert, dist_eq_norm]
    norm_num
  · rw [mem_sphere] at hz
    refine ⟨?_, fun hz' => ?_⟩
    · have h1 : dist (b : ℂ) 0 = 1 := by rcases hb with rfl | rfl <;> simp
      have := dist_triangle z b 0
      rw [mem_ball]
      linarith
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz'
      have h1 := dist_triangle z w b
      have h2 := dist_triangle_left w (b : ℂ) z
      have := mem_closedBall.1 hzw
      rcases hd w hw with h | h <;> linarith
  · rcases hb with rfl | rfl <;> rw [innerHoles, hre] <;>
      norm_num [Finset.filter_insert, Finset.filter_singleton, abs_of_pos, abs_of_neg]
  · rcases hb with rfl | rfl <;> rw [outerHoles, hre] <;>
      norm_num [Finset.filter_insert, Finset.filter_singleton, abs_of_pos, abs_of_neg]

/-- **Two cuts which an A-move exchanges.**  In the chart of a sphere with four holes the cut around
the first two of three holes is exchanged for the one around the last two. -/
theorem exists_isAMove (hC : IsCutSystem I C P)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) 4 {-2, 0, 2} φ) (G D : Set S → Set (Set S))
    (hG : ∀ U, IsCutComponent I C U → U ≠ φ '' openHoledDisc 4 {-2, 0, 2} →
      IsStar X C P U (G U) (D U)) :
    ∃ M N : Marking X, IsMaximal M ∧ IsMaximal N ∧ M.curves = insert (φ '' sphere (-1) 2) C ∧
      M.points = insert (φ (-1 - 2 * Complex.I)) P ∧ N.curves = insert (φ '' sphere 1 2) C ∧
      N.points = insert (φ (1 - 2 * Complex.I)) P ∧ IsAMove M N := by
  have key : ∀ b : ℝ, b = -1 ∨ b = 1 → ∃ M : Marking X, IsMaximal M ∧
      M.curves = insert (φ '' sphere (b : ℂ) 2) C ∧ M.points = insert (φ (b - 2 * Complex.I)) P ∧
      {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc 4 {-2, 0, 2}} = C ∧
      M.points \ φ '' openHoledDisc 4 {-2, 0, 2} = P \ φ '' openHoledDisc 4 {-2, 0, 2} ∧
      (∀ U, IsCutComponent I C U → U ≠ φ '' openHoledDisc 4 {-2, 0, 2} →
        seamsIn M.edges U = G U ∧ seamsIn M.distinguished U = D U) ∧
      IsDrawnBelow M 4 {-2, 0, 2} {sphere (b : ℂ) 2} {s | b - 2 * Complex.I ∈ s} φ := by
    intro b hb
    obtain ⟨h, hi, ho⟩ := isRoundCut_four hb
    obtain ⟨M, hM, hMc, hMp, hMs, hMe⟩ := h.exists_marking hC hφ hi ho.le (Or.inr ⟨ho, rfl⟩) G D hG
    have hO : φ '' sphere (b : ℂ) 2 ⊆ φ '' openHoledDisc 4 {-2, 0, 2} := image_mono h.subset
    refine ⟨M, hM, hMc, hMp, ?_, ?_, hMs, h.isDrawnBelow (by norm_num) hC hφ hMc
      (hMp ▸ subset_insert _ _) fun A hA => ?_⟩
    · rw [hMc]
      exact (sep_insert hC hφ.2.2.1 hO).1
    · rw [hMp, insert_sdiff_of_mem]
      exact hO (mem_image_of_mem φ (by simp))
    · obtain ⟨s, hs, hsc, hsA, hsD⟩ := hMe A hA
      exact ⟨s, hs, hsc, hsA, hsD.trans (or_iff_left_of_imp And.left)⟩
  obtain ⟨M, hM, hMc, hMp, hMC, hMP, hMs, hMd⟩ := key (-1) (Or.inl rfl)
  obtain ⟨N, hN, hNc, hNp, hNC, hNP, hNs, hNd⟩ := key 1 (Or.inr rfl)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hMc hMp hMd hNc hNp hNd
  exact ⟨M, N, hM, hN, hMc, hMp, hNc, hNp, φ, agreeOutside_of_stars hφ.2.2.1 hMC hNC
    (hMP.trans hNP.symm) fun U hU hne => ⟨(hMs U hU hne).1.trans (hNs U hU hne).1.symm,
      (hMs U hU hne).2.trans (hNs U hU hne).2.symm⟩, hMd, hNd⟩

end FurtherTheorems.MaximalMarkings
