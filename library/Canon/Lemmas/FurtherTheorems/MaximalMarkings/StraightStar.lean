/-
Stars drawn below a row of holes, made straight.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Legs
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Moves
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Same
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ZMoves

/-!
# Drawn stars made straight

The elementary moves are read off from charts which draw the edges of a marking anywhere in the
closed lower half of a disc with a row of holes.  An isotopy of the piece makes the edges straight,
so that they form the standard graph of the chart.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnBelow.exists_isotopy`: a drawn star becomes straight.
* `FurtherTheorems.MaximalMarkings.exists_isDrawnBelow`: a straight star is drawn after a change of its
  distinguished edge.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {C : Set (Set S)} {P : Set S} {M : Marking X} {R : ℝ} {a : Finset ℂ}
  {φ : ℂ → S}

/-- A piece drawn without cuts contains none. -/
theorem IsDrawnBelow.sep_curves {D : Set (Set ℂ)} (h : IsDrawnBelow M R a ∅ D φ) :
    {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc R a} = M.curves :=
  sep_eq_self_iff_mem_true.2 fun _ hc hU => (h.2.2.2.1.subset ⟨hc, hU⟩).elim fun _ hs => hs.1

/-- A chart which draws a marking without cuts inside is a chart of a piece. -/
theorem IsDrawnBelow.isPieceChart {D : Set (Set ℂ)} (h : IsDrawnBelow M R a ∅ D φ) :
    IsPieceChart X M.curves (M.points ∪ X.markedPoints) R a φ := by
  simpa only [h.sep_curves] using h.2.1

/-- The cuts miss a piece drawn without cuts. -/
theorem IsDrawnBelow.disjoint {D : Set (Set ℂ)} (h : IsDrawnBelow M R a ∅ D φ) {c : Set S}
    (hc : c ∈ M.curves) : Disjoint c (φ '' openHoledDisc R a) :=
  disjoint_right.2 fun _ hx => (mem_region.1 (subset_region h.isPieceChart.2.2.1 hx)).2 c hc

/-- The points of a marking lie outside a piece drawn without cuts. -/
theorem IsDrawnBelow.points_sdiff {D : Set (Set ℂ)} (h : IsDrawnBelow M R a ∅ D φ) :
    M.points \ φ '' openHoledDisc R a = M.points :=
  sdiff_eq_left.2 <| disjoint_left.2 fun _ hx =>
    let ⟨_, hc, hxc⟩ := M.points_subset hx
    disjoint_left.1 (h.disjoint hc) hxc

/-- A chart which draws a marking without cuts inside draws its edges below. -/
theorem IsDrawnBelow.isLowerChart {D : Set (Set ℂ)} (h : IsDrawnBelow M R a ∅ D φ) :
    IsLowerChart M R a φ :=
  have ⟨_, _, ha, hd, _, hv, hv', _⟩ := h.1
  ⟨⟨half_lt_of_vertex hv hv', ha, hd⟩, h.isPieceChart,
    fun A hA => (h.2.2.2.2 A hA).imp fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩

/-- The distinguished edge is drawn from the outer circle. -/
theorem IsDrawnBelow.exists_isRoot (h : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ) :
    ∃ A, seamsIn M.distinguished (φ '' openHoledDisc R a) = {A} ∧ IsRoot R a φ A := by
  obtain ⟨L, -, -, he⟩ := h.isLowerChart.exists_isLowerStar
  obtain h₀ | ⟨A, hA⟩ := exists_seamsIn_distinguished M h.isPieceChart.2.2.1
  · exact (notMem_empty _ ((he.symm.trans h₀).subset (mem_image_of_mem _
      (mem_insert (-R * Complex.I) _)))).elim
  · have hA' := hA.superset rfl
    obtain ⟨s, hs, hsc, hse, hsd⟩ := h.2.2.2.2 A ⟨M.distinguished_subset hA'.1, hA'.2⟩
    exact ⟨A, hA, s, hs, hsc, hsd.1 hA'.1, hse⟩

/-- A circle goes to the cut which it meets. -/
theorem image_circle_eq (hC : IsCutSystem I C P) {V : Set S} (hφ : IsPieceChart X C V R a φ)
    {K : Set ℂ} (hK : K ∈ circles R a) {z : ℂ} (hz : z ∈ K) {c : Set S} (hc : c ∈ C)
    (hzc : φ z ∈ c) : φ '' K = c := by
  rcases (hφ.2.2.2.2.1 K hK).2 with h | ⟨x, -, h⟩
  · exact hC.pairwise_disjoint.eq h hc
      (not_disjoint_iff.2 ⟨φ z, mem_image_of_mem φ hz, hzc⟩)
  · exact (disjoint_left.1 (hC.disjoint_boundary c hc) hzc
      (connectedComponentIn_subset _ _ (h.subset (mem_image_of_mem φ hz)))).elim

/-- In a chart of a trinion in which the graph is straight, the edge to the outer circle may be made
the distinguished one. -/
theorem exists_isDrawnBelow {G D : Set (Set ℂ)} (hφ : M.IsPantsChart G D φ) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧ N.edges = M.edges ∧
      N.EdgesAgreeOff (φ '' openHoledDisc 2 pantsHoles) M ∧
      IsDrawnBelow N 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} φ := by
  obtain ⟨⟨D₀, hG⟩, hφ, he, -⟩ := hφ
  have hU := hφ.2.2.1
  obtain ⟨N, hc, hp, hNe, hNd, h⟩ := exists_exchange M hU
    (.inl ⟨2, pantsHoles, G, D₀, φ, hG, hφ, rfl, rfl, rfl⟩)
  have hs : ∀ V, IsCutComponent I M.curves V → seamsIn N.edges V = seamsIn M.edges V := by
    intro V hV
    by_cases e : V = φ '' openHoledDisc 2 pantsHoles
    · rw [e, hNe, he]
    · exact (h V hV e).1
  have hd : ∀ U, IsCutComponent I M.curves U → U ⊆ φ '' openHoledDisc 2 pantsHoles ∨
      Disjoint U (φ '' openHoledDisc 2 pantsHoles) := fun V hV =>
    (eq_or_disjoint hU hV).imp_left Eq.subset
  refine ⟨N, hc, hp, subset_antisymm (fun A hA => ?_) fun A hA => ?_,
    edgesAgreeOff_of_stars (hc ▸ hd) hd fun V hV => ⟨hc ▸ Iff.rfl, fun hV' => h V (hc ▸ hV') ?_⟩,
    by simpa using isDrawnBelow_of_star hG (hc ▸ hp ▸ hφ) hNe hNd⟩
  · obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges N hA
    exact ((hs U (hc ▸ hU)).subset hAU).1
  · obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA
    exact ((hs U hU).superset hAU).1
  · rintro rfl
    exact (isConnected_of_isCutComponent hV').nonempty.ne_empty (disjoint_self.1 hV)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M : Marking X} {R : ℝ} {a : Finset ℂ} {G D : Set (Set ℂ)} {φ : ℂ → S}

omit [T2Space S] in
/-- A marking is isotopic to its image under an isotopy. -/
theorem equiv_image_of_isIsotopy {k : homeoGroup X.orientation (∅ : Set S)} (hk : IsIsotopy k) :
    M ≈ image k M :=
  ⟨⟨k, homeoGroup_le_fixing k.2⟩, Homeomorph.mem_isotopicToOne.2 hk, isImage_image k M⟩

/-- A star drawn below a row of holes becomes straight by an isotopy which is constant outside the
piece. -/
theorem IsDrawnBelow.exists_isotopy (h : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ)
    (hG : IsStandardGraph R a G D) :
    ∃ k : homeoGroup X.orientation (∅ : Set S), IsIsotopy k ∧
      (∀ x ∉ φ '' openHoledDisc R a, (k : S ≃ₜ S) x = x) ∧
      (image k M).curves = M.curves ∧ (image k M).points = M.points ∧
      (image k M).EdgesAgreeOff (φ '' openHoledDisc R a) M ∧
      seamsIn (image k M).edges (φ '' openHoledDisc R a) = (fun s => φ '' s) '' G ∧
      seamsIn (image k M).distinguished (φ '' openHoledDisc R a) = (fun s => φ '' s) '' D := by
  have hφ := h.isPieceChart
  obtain ⟨ha, hd, v, hv, hv', rfl, rfl⟩ := hG
  have hlow := h.isLowerChart
  have hrow := hlow.isRowDisc
  obtain ⟨A, p, hA, he⟩ := hlow.exists_isLowerStar
  obtain ⟨u, hu, hus⟩ := hA.exists_isotopicThrough hrow (hrow.isLowerStar hv hv')
  have hU := hφ.2.2.1
  obtain ⟨k, hk, hfix, hkφ⟩ := exists_pushHomeo_of_isOpen
    ((isCutSystem M).isOpen_piece Subset.rfl hU) hφ hu
  have himg : ∀ w ∈ vertices R a, (k : S ≃ₜ S) '' (φ '' A w) = φ '' segment ℝ v w := fun w hw => by
    rw [← hus w hw, ← image_comp, ← image_comp]
    exact image_congr fun z hz => hkφ z (hA.subset_lowerHalf hrow hw hz).1
  obtain ⟨hkc, hkp⟩ := curves_image_of_piece k hU hfix
  obtain ⟨hoff, hke, hkd⟩ := edges_image_of_fixing (M := M) k hfix
  refine ⟨k, hk, hfix, hkc, hkp, hoff, ?_, ?_⟩
  · rw [hke, he, image_image, image_image]
    exact image_congr himg
  · obtain ⟨B, hB, hBr⟩ := h.exists_isRoot
    rw [hkd, hB, ← hlow.image_eq_of_isRoot hA he (M.distinguished_subset (hB.superset rfl).1) hBr,
      image_singleton, image_singleton, himg _ (mem_insert _ _)]

end FurtherTheorems.MaximalMarkings
