/-
Cuts in different pieces of a marking.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CutPiece
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut
import Canon.FurtherTheorems.MaximalMarkings

/-!
# Cuts in two pieces of a marking

Two markings with one cut more than a given marking, in different pieces, have a common refinement:
a marking with both cuts.

## Main definition

* `FurtherTheorems.MaximalMarkings.IsCutIn`: markings with one more cut in a given piece.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.exists_common_of_ne`: round circles in two pieces.
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.exists_common_of_sphere`: the same for a cut in a piece
  which is a closed sphere.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N N' K : Marking X} {C C' D : Set (Set S)} {U V W : Set S}

/-- The marking `N` has one cut more than `M`, in the piece `U`. -/
structure IsCutIn (U : Set S) (N M : Marking X) : Prop where
  isCutComponent : IsCutComponent I M.curves U
  curves : ∃ c ⊆ U, N.curves = insert c M.curves
  points : N.points \ U = M.points
  edges : N.edges \ seamsIn N.edges U = M.edges \ seamsIn M.edges U

omit [IsManifold I ∞ S] in
/-- More curves outside a piece do not change the pieces into which it is cut. -/
theorem isCutComponent_iff_of_subset (hU : IsCutComponent I D U) (hD : D ⊆ C) (hC : C ⊆ C')
    (hd : ∀ c ∈ C', c ∈ C ∨ Disjoint c U) (hW : W ⊆ U) :
    IsCutComponent I C' W ↔ IsCutComponent I C W := by
  have key : ∀ {V}, IsCutComponent I C V → V ⊆ U → V ⊆ region I C' := fun hV hVU x hx =>
    mem_region.2 ⟨(mem_region.1 (subset_region hV hx)).1, fun c hc hxc =>
      (hd c hc).elim (fun h => (mem_region.1 (subset_region hV hx)).2 c h hxc)
        fun h => disjoint_left.1 h hxc (hVU hx)⟩
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent h).nonempty
    have hxC : x ∈ region I C := region_anti hC (subset_region h hx)
    have hV : IsCutComponent I C (connectedComponentIn (region I C) x) := ⟨x, hxC, rfl⟩
    have hxV := mem_connectedComponentIn hxC
    have hVU := (subset_or_disjoint_of_subset hD hU hV).resolve_right fun h =>
      disjoint_left.1 h hxV (hW hx)
    have e : W = connectedComponentIn (region I C) x :=
      (subset_of_isPreconnected hV (isConnected_of_isCutComponent h).isPreconnected
        ((subset_region h).trans (region_anti hC)) ⟨x, hx, hxV⟩).antisymm
      (subset_of_isPreconnected h (isConnected_of_isCutComponent hV).isPreconnected
        (key hV hVU) ⟨x, hxV, hx⟩)
    exact e ▸ hV
  · intro h
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent h).nonempty
    have hxC := key h hW hx
    have hV : IsCutComponent I C' (connectedComponentIn (region I C') x) := ⟨x, hxC, rfl⟩
    have hxV := mem_connectedComponentIn hxC
    have e : W = connectedComponentIn (region I C') x :=
      (subset_of_isPreconnected hV (isConnected_of_isCutComponent h).isPreconnected
        (key h hW) ⟨x, hx, hxV⟩).antisymm
      (subset_of_isPreconnected h (isConnected_of_isCutComponent hV).isPreconnected
        ((subset_region hV).trans (region_anti hC)) ⟨x, hxV, hx⟩)
    exact e ▸ hV

omit [IsManifold I ∞ S] in
/-- A piece left by more curves lies in one left by fewer. -/
theorem exists_subset_isCutComponent (hD : D ⊆ C) (hW : IsCutComponent I C W) :
    ∃ U, IsCutComponent I D U ∧ W ⊆ U := by
  obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hW).nonempty
  have hxD : x ∈ region I D := region_anti hD (subset_region hW hx)
  have hU : IsCutComponent I D (connectedComponentIn (region I D) x) := ⟨x, hxD, rfl⟩
  exact ⟨_, hU, (subset_or_disjoint_of_subset hD hU hW).resolve_right fun h =>
    disjoint_left.1 h hx (mem_connectedComponentIn hxD)⟩

/-- An edge which enters a piece enters no other one. -/
theorem disjoint_of_mem_seamsIn [T2Space S] (hU : IsCutComponent I M.curves U) {A : Set S}
    (hA : A ∈ seamsIn M.edges U) (hV : IsOpen V) (hUV : Disjoint U V) : Disjoint A V :=
  (hUV.closure_left hV).mono_left ((isPieceStar M hU).edges.2 A hA).2

namespace IsCutIn

/-- The cuts of the given marking are cuts of the finer one. -/
theorem curves_subset (h : IsCutIn U N M) : M.curves ⊆ N.curves := by
  obtain ⟨c, -, hc⟩ := h.curves
  exact hc ▸ subset_insert _ _

/-- The finer marking has the same cuts off the piece. -/
theorem mem_curves_or_subset (h : IsCutIn U N M) {c : Set S} (hc : c ∈ N.curves) :
    c ∈ M.curves ∨ c ⊆ U := by
  obtain ⟨d, hdU, hd⟩ := h.curves
  rcases hd.subset hc with rfl | hc
  exacts [.inr hdU, .inl hc]

/-- The cuts of the finer marking avoid the other pieces. -/
theorem disjoint_of_ne (h : IsCutIn U N M) (hV : IsCutComponent I M.curves V) (hUV : U ≠ V)
    {c : Set S} (hc : c ∈ N.curves) : Disjoint c V :=
  (h.mem_curves_or_subset hc).elim
    (fun hc => disjoint_left.2 fun _ hx hxV => (mem_region.1 (subset_region hV hxV)).2 c hc hx)
    fun hc => ((eq_or_disjoint hV h.isCutComponent).resolve_left hUV).mono_left hc

/-- The other pieces are pieces of the finer marking. -/
theorem isCutComponent_of_ne (h : IsCutIn U N M) (hV : IsCutComponent I M.curves V)
    (hUV : U ≠ V) : IsCutComponent I N.curves V :=
  (isCutComponent_iff_of_subset hV Subset.rfl h.curves_subset
    (fun _ hc => .inr (h.disjoint_of_ne hV hUV hc)) Subset.rfl).2 hV

/-- The points of the finer marking on its cuts off another piece. -/
theorem mem_points_of_mem (h : IsCutIn U N M) (h' : IsCutIn V N' M) (hUV : U ≠ V) {c : Set S}
    (hc : c ∈ N.curves) {p : S} (hp : p ∈ N'.points) (hpc : p ∈ c) : p ∈ N.points :=
  (h.points.superset (h'.points.subset
    ⟨hp, disjoint_left.1 (h.disjoint_of_ne h'.isCutComponent hUV hc) hpc⟩)).1

/-- The cuts of both markings are disjoint, with a point on each. -/
theorem isCutSystem_union (h : IsCutIn U N M) (h' : IsCutIn V N' M) (hUV : U ≠ V) :
    IsCutSystem I (N.curves ∪ N'.curves) (N.points ∪ N'.points) where
  finite := N.finite_curves.union N'.finite_curves
  isSimpleClosedCurve c hc := hc.elim (N.isSimpleClosedCurve c) (N'.isSimpleClosedCurve c)
  pairwise_disjoint := by
    have key : ∀ c ∈ N.curves, ∀ d ∈ N'.curves, c ≠ d → Disjoint c d := fun c hc d hd hcd =>
      (h'.mem_curves_or_subset hd).elim
        (fun hd => N.pairwise_disjoint hc (h.curves_subset hd) hcd)
        fun hd => (h.disjoint_of_ne h'.isCutComponent hUV hc).mono_right hd
    rintro c (hc | hc) d (hd | hd) hcd
    exacts [N.pairwise_disjoint hc hd hcd, key c hc d hd hcd, (key d hd c hc hcd.symm).symm,
      N'.pairwise_disjoint hc hd hcd]
  disjoint_boundary c hc := hc.elim (N.disjoint_boundary c) (N'.disjoint_boundary c)
  points_subset := union_subset (N.points_subset.trans (sUnion_mono subset_union_left))
    (N'.points_subset.trans (sUnion_mono subset_union_right))
  existsUnique_point := by
    rintro c (hc | hc)
    · obtain ⟨p, hp, hu⟩ := N.existsUnique_point c hc
      exact ⟨p, ⟨.inl hp.1, hp.2⟩, fun q hq => hu q
        ⟨hq.1.elim id fun h₁ => h.mem_points_of_mem h' hUV hc h₁ hq.2, hq.2⟩⟩
    · obtain ⟨p, hp, hu⟩ := N'.existsUnique_point c hc
      exact ⟨p, ⟨.inr hp.1, hp.2⟩, fun q hq => hu q
        ⟨hq.1.elim (fun h₁ => h'.mem_points_of_mem h hUV.symm hc h₁ hq.2) id, hq.2⟩⟩

/-- The points of both markings off the second piece. -/
theorem points_union_sdiff (h : IsCutIn U N M) (h' : IsCutIn V N' M) (hUV : U ≠ V) :
    (N.points ∪ N'.points) \ V = N.points := by
  ext p
  constructor
  · rintro ⟨hp | hp, hpV⟩
    exacts [hp, (h.points.superset (h'.points.subset ⟨hp, hpV⟩)).1]
  · intro hp
    obtain ⟨c, hc, hpc⟩ := N.points_subset hp
    exact ⟨.inl hp, disjoint_left.1 (h.disjoint_of_ne h'.isCutComponent hUV hc) hpc⟩

/-- The edges of both markings off the piece. -/
theorem mem_edges_iff (h : IsCutIn U N M) {A : Set S} (hA : ¬ (A ∩ U).Nonempty) :
    A ∈ N.edges ↔ A ∈ M.edges :=
  ⟨fun hN => (h.edges.subset ⟨hN, fun hx => hA hx.2⟩).1,
    fun hM => (h.edges.superset ⟨hM, fun hx => hA hx.2⟩).1⟩

variable [T2Space S]

/-- **Cuts in different pieces.**  There is a marking with both cuts, and in each of the two pieces
it has the edges of the marking with a cut there. -/
theorem exists_common (h : IsCutIn U N M) (h' : IsCutIn V N' M) (hUV : U ≠ V) :
    ∃ K : Marking X, IsCutIn V K N ∧ IsCutIn U K N' ∧
      K.curves = N.curves ∪ N'.curves ∧ K.points = N.points ∪ N'.points ∧
      seamsIn K.edges U ⊆ N.edges ∧ seamsIn K.edges V ⊆ N'.edges ∧
      K.distinguished \ seamsIn K.distinguished U =
        N'.distinguished \ seamsIn N'.distinguished U := by
  classical
  have hU := h.isCutComponent
  have hV := h'.isCutComponent
  have hUo : IsOpen U := (isCutSystem M).isOpen_piece Subset.rfl hU
  have hdis : Disjoint V U := (eq_or_disjoint hU hV).resolve_left hUV.symm
  have hin : ∀ W, W ⊆ U → (IsCutComponent I (N.curves ∪ N'.curves) W ↔
      IsCutComponent I N.curves W) := fun W hW =>
    isCutComponent_iff_of_subset hU h.curves_subset subset_union_left
      (fun c hc => hc.imp_right fun hc => h'.disjoint_of_ne hU hUV.symm hc) hW
  have hout : ∀ W, Disjoint W U → (IsCutComponent I (N.curves ∪ N'.curves) W ↔
      IsCutComponent I N'.curves W) := fun W hW => by
    have key : ∀ C, M.curves ⊆ C → IsCutComponent I C W →
        (IsCutComponent I (N.curves ∪ N'.curves) W ↔ IsCutComponent I N'.curves W) := by
      intro C hC hWC
      obtain ⟨W₀, hW₀, hWW₀⟩ := exists_subset_isCutComponent hC hWC
      obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hWC).nonempty
      have hne : U ≠ W₀ := fun e => disjoint_left.1 hW hx (e ▸ hWW₀ hx)
      exact isCutComponent_iff_of_subset hW₀ h'.curves_subset subset_union_right
        (fun c hc => hc.symm.imp_right fun hc => h.disjoint_of_ne hW₀ hne hc) hWW₀
    exact ⟨fun hW' => (key _ (h'.curves_subset.trans subset_union_right) hW').1 hW',
      fun hW' => (key _ h'.curves_subset hW').2 hW'⟩
  have hor : ∀ C, M.curves ⊆ C → ∀ W, IsCutComponent I C W → W ⊆ U ∨ Disjoint W U :=
    fun C hC W hW => subset_or_disjoint_of_subset hC hU hW
  have hsub := h'.curves_subset.trans (subset_union_right (s := N.curves))
  obtain ⟨K, hKc, hKp, hK⟩ := exists_marking_of_pieceStars (X := X) (h.isCutSystem_union h' hUV)
    (fun W => if W ⊆ U then seamsIn N.edges W else seamsIn N'.edges W)
    (fun W => if W ⊆ U then seamsIn N.distinguished W else seamsIn N'.distinguished W)
    fun W hW => by
      by_cases hWU : W ⊆ U
      · simp only [if_pos hWU]
        exact (isPieceStar N ((hin W hWU).1 hW)).of_disjoint isOpen_empty (disjoint_empty _) hW
          (fun c hc => .inl (.inl hc)) fun p hp => .inl (.inl hp)
      · simp only [if_neg hWU]
        exact (isPieceStar N' ((hout W ((hor _ hsub W hW).resolve_left hWU)).1 hW)).of_disjoint
          isOpen_empty (disjoint_empty _) hW (fun c hc => .inl (.inr hc)) fun p hp => .inl (.inr hp)
  have hoff : ∀ (L : Marking X) (W A : Set S), IsCutComponent I L.curves W → Disjoint W U →
      A ∈ seamsIn L.edges W → ¬ (A ∩ U).Nonempty := fun L W A hW hWU hA =>
    not_nonempty_iff_eq_empty.2 (disjoint_iff_inter_eq_empty.1
      (disjoint_of_mem_seamsIn hW hA hUo hWU))
  have key : ∀ F F₁ F₂ : Set (Set S), F ⊆ K.edges → F₁ ⊆ N.edges → F₂ ⊆ N'.edges →
      (∀ W, IsCutComponent I (N.curves ∪ N'.curves) W →
        seamsIn F W = if W ⊆ U then seamsIn F₁ W else seamsIn F₂ W) →
      F = seamsIn F₁ U ∪ (F₂ \ seamsIn F₂ U) := by
    intro F F₁ F₂ hF hF₁ hF₂ hs
    ext A
    constructor
    · intro hA
      obtain ⟨W, hW, hAW⟩ := exists_piece_of_mem_edges K (hF hA)
      have hAF : A ∈ seamsIn F W := ⟨hA, hAW.2⟩
      rw [hs W (hKc ▸ hW)] at hAF
      by_cases hWU : W ⊆ U
      · rw [if_pos hWU] at hAF
        exact .inl ⟨hAF.1, hAF.2.mono (inter_subset_inter_right _ hWU)⟩
      · rw [if_neg hWU] at hAF
        exact .inr ⟨hAF.1, fun hx =>
          hoff K W A hW ((hor _ hsub W (hKc ▸ hW)).resolve_left hWU) hAW hx.2⟩
    · rintro (⟨hA, hAU⟩ | ⟨hA, hAU⟩)
      · obtain ⟨W, hW, hAW⟩ := exists_piece_of_mem_edges N (hF₁ hA)
        have hWU := (hor _ h.curves_subset W hW).resolve_right fun hWU => hoff N W A hW hWU hAW hAU
        have := hs W ((hin W hWU).2 hW)
        rw [if_pos hWU] at this
        exact (this.superset ⟨hA, hAW.2⟩).1
      · obtain ⟨W, hW, hAW⟩ := exists_piece_of_mem_edges N' (hF₂ hA)
        have hWU : ¬ W ⊆ U := fun hWU => hAU ⟨hA, hAW.2.mono (inter_subset_inter_right _ hWU)⟩
        have := hs W ((hout W ((hor _ h'.curves_subset W hW).resolve_left hWU)).2 hW)
        rw [if_neg hWU] at this
        exact (this.superset ⟨hA, hAW.2⟩).1
  have he := key K.edges N.edges N'.edges Subset.rfl Subset.rfl Subset.rfl fun W hW => (hK W hW).1
  have hd := key _ _ _ K.distinguished_subset N.distinguished_subset N'.distinguished_subset
    fun W hW => (hK W hW).2
  refine ⟨K, ⟨h.isCutComponent_of_ne hV hUV, ?_, ?_, ?_⟩,
    ⟨h'.isCutComponent_of_ne hU hUV.symm, ?_, ?_, ?_⟩, hKc, hKp, ?_, ?_, ?_⟩
  · obtain ⟨c, hcV, hc⟩ := h'.curves
    exact ⟨c, hcV, by rw [hKc, hc, union_insert, union_eq_left.2 h.curves_subset]⟩
  · rw [hKp, h.points_union_sdiff h' hUV]
  · ext A
    have h₁ := h.mem_edges_iff (A := A)
    have h₂ := h'.mem_edges_iff (A := A)
    simp only [he, seamsIn, mem_sdiff, mem_union, mem_ofPred_eq]
    tauto
  · obtain ⟨c, hcU, hc⟩ := h.curves
    exact ⟨c, hcU, by rw [hKc, hc, insert_union, union_eq_right.2 h'.curves_subset]⟩
  · rw [hKp, union_comm, h'.points_union_sdiff h hUV.symm]
  · ext A
    simp only [he, seamsIn, mem_sdiff, mem_union, mem_ofPred_eq]
    tauto
  · rintro A ⟨hA, hAU⟩
    rcases he.subset hA with hA | hA
    exacts [hA.1, absurd ⟨hA.1, hAU⟩ hA.2]
  · rintro A ⟨hA, x, hxA, hxV⟩
    rcases he.subset hA with ⟨hA, y, hyA, hyU⟩ | hA
    · exact absurd hyU (disjoint_left.1 (disjoint_of_mem_seamsIn (h.isCutComponent_of_ne hV hUV)
        ⟨hA, x, hxA, hxV⟩ hUo hdis) hyA)
    · exact hA.1
  · ext A
    simp only [hd, seamsIn, mem_sdiff, mem_union, mem_ofPred_eq]
    tauto

omit [T2Space S] in
/-- **A cut in a closed sphere** may be removed. -/
theorem isFMove (h : IsCutIn U N M) (hU : IsOfType U 0 0 0)
    (hd : N.distinguished \ seamsIn N.distinguished U =
      M.distinguished \ seamsIn M.distinguished U) : IsFMove N M := by
  obtain ⟨c, hcU, hc⟩ := h.curves
  have hM : ∀ d ∈ M.curves, ¬ d ⊆ U := fun d hd hdU => by
    obtain ⟨x, hx⟩ := (M.isSimpleClosedCurve d hd).isConnected.nonempty
    exact (mem_region.1 (subset_region h.isCutComponent (hdU hx))).2 d hd hx
  refine .inr ⟨U, c, hU, ⟨⟨M.curves, h.curves_subset, h.isCutComponent⟩,
    ⟨M.curves, Subset.rfl, h.isCutComponent⟩, ?_, ?_, h.edges, hd⟩, ?_, ?_⟩
  · ext d
    simp only [hc, mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨rfl | hd, hdU⟩
      exacts [absurd hcU hdU, ⟨hd, hdU⟩]
    · exact fun hd => ⟨.inr hd.1, hd.2⟩
  · rw [← h.points, sdiff_sdiff, union_self]
  · ext d
    simp only [hc, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hd, hdU⟩
      exacts [rfl, absurd hdU (hM d hd)]
    · rintro rfl
      exact ⟨.inl rfl, hcU⟩
  · exact eq_empty_of_forall_notMem fun d hd => hM d hd.1 hd.2

end IsCutIn

namespace IsDrawnCut

variable {R R' b b' r r' : ℝ} {a a' : Finset ℂ} {φ φ' : ℂ → S}

/-- The new cut lies in the piece of the chart. -/
theorem isCutIn (h : IsDrawnCut R a φ b r N M) : IsCutIn (φ '' openHoledDisc R a) N M where
  isCutComponent := h.isLowerChart.isPieceChart.2.2.1
  curves := ⟨_, image_mono h.isRoundCut.subset, h.curves⟩
  points := by
    rw [h.points, insert_sdiff_of_mem _ (mem_image_of_mem φ (h.isRoundCut.subset ?_))]
    · refine sdiff_eq_left.2 (disjoint_left.2 fun p hp hpU => ?_)
      obtain ⟨c, hc, hpc⟩ := M.points_subset hp
      exact (mem_region.1 (subset_region h.isLowerChart.isPieceChart.2.2.1 hpU)).2 c hc hpc
    · simp [abs_of_pos h.isRoundCut.pos]
  edges := h.edges_sdiff

variable [T2Space S]

/-- A drawn cut may be added after a cut in another piece. -/
theorem of_isCutIn (h : IsDrawnCut R a φ b r N M) (h' : IsCutIn V N' M)
    (hV : φ '' openHoledDisc R a ≠ V) (hK : IsCutIn (φ '' openHoledDisc R a) K N')
    (hc : K.curves = N.curves ∪ N'.curves) (hp : K.points = N.points ∪ N'.points)
    (he : seamsIn K.edges (φ '' openHoledDisc R a) ⊆ N.edges) : IsDrawnCut R a φ b r K N' where
  isLowerChart :=
    { isRowDisc := h.isLowerChart.isRowDisc
      isPieceChart := by
        obtain ⟨h₁, h₂, -, h₄, h₅, h₆⟩ := h.isLowerChart.isPieceChart
        exact ⟨h₁, h₂, hK.isCutComponent, h₄, fun C hC => ⟨(h₅ C hC).1,
          (h₅ C hC).2.imp_left fun hM => h'.curves_subset hM⟩, h₆.mono_right
            (union_subset_union_left _ fun p hp => (h'.points.superset hp).1)⟩
      edges := fun A hA => h.isLowerChart.edges A ⟨(h'.mem_edges_iff
        (not_nonempty_iff_eq_empty.2 (disjoint_iff_inter_eq_empty.1 (disjoint_of_mem_seamsIn
          hK.isCutComponent hA ((isCutSystem M).isOpen_piece Subset.rfl h'.isCutComponent)
            ((eq_or_disjoint h'.isCutComponent h.isCutIn.isCutComponent).resolve_left hV))))).1
              hA.1, hA.2⟩ }
  isRoundCut := h.isRoundCut
  curves := by rw [hc, h.curves, insert_union, union_eq_right.2 h'.curves_subset]
  points := by
    rw [hp, h.points, insert_union,
      union_eq_right.2 fun p hp => (h'.points.superset hp).1]
  edges_sdiff := hK.edges
  edges A hA := h.edges A ⟨he hA, hA.2⟩

/-- **Round circles in different pieces** may be drawn together. -/
theorem exists_common_of_ne (h : IsDrawnCut R a φ b r N M) (h' : IsDrawnCut R' a' φ' b' r' N' M)
    (hU : φ '' openHoledDisc R a ≠ φ' '' openHoledDisc R' a') :
    ∃ K : Marking X, IsDrawnCut R' a' φ' b' r' K N ∧ IsDrawnCut R a φ b r K N' := by
  obtain ⟨K, h₁, h₂, hc, hp, he, he', -⟩ := h.isCutIn.exists_common h'.isCutIn hU
  exact ⟨K, h'.of_isCutIn h.isCutIn hU.symm h₁ (hc.trans (union_comm _ _))
    (hp.trans (union_comm _ _)) he', h.of_isCutIn h'.isCutIn hU h₂ hc hp he⟩

/-- **A round circle and a cut in a closed sphere** may be drawn together. -/
theorem exists_common_of_sphere (h : IsDrawnCut R a φ b r N M) (h' : IsCutIn V N' M)
    (hU : φ '' openHoledDisc R a ≠ V) (hV : IsOfType V 0 0 0) :
    ∃ K : Marking X, IsDrawnCut R a φ b r K N' ∧ IsFMove K N := by
  obtain ⟨K, h₁, h₂, hc, hp, -, he, hd⟩ := h'.exists_common h.isCutIn hU.symm
  exact ⟨K, h.of_isCutIn h' hU h₁ (hc.trans (union_comm _ _)) (hp.trans (union_comm _ _)) he,
    h₂.isFMove hV hd⟩

end IsDrawnCut

end FurtherTheorems.MaximalMarkings
