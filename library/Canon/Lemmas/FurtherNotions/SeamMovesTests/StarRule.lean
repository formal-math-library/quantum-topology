/-
The choice of the distinguished edges in an associativity move of markings by stars.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Distinguished
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ZMoves
import Canon.Lemmas.FurtherNotions.SeamMoves
import Canon.Lemmas.FurtherNotions.SeamMovesTests.LegoGraph

/-!
# The distinguished edges of an associativity move of markings by stars

In an associativity move of markings by stars the distinguished edges run to the cut.  Any other
rule gives the same move up to Z-moves, which change the distinguished edges.

## Main result

* `FurtherNotions.SeamMoves.exists_zMoves_iff_of_rule`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory
open Surface hiding Marking MarkingClass
open FurtherTheorems.MaximalMarkings
open BordismPresentation.Markings (region mem_region subset_region region_anti eq_or_disjoint
  subset_of_isPreconnected isConnected_of_isCutComponent mem_openHoledDisc_or_mem_circle)

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Marking X} {U V c : Set S}

/-- In each piece next to the only cut of a subsurface an edge runs to its marked point. -/
theorem exists_edge_to_cut (hU : IsCutComponent I (M.curves \ {c}) U) (hc : c ∈ M.curves)
    (hcU : c ⊆ U) {p : S} (hp : p ∈ M.points) (hpc : p ∈ c) (hV : IsCutComponent I M.curves V)
    (hVU : V ⊆ U) : ∃ A ∈ seamsIn M.edges V, p ∈ A := by
  have := X.t2Space
  have hVo := (isCutSystem M).isOpen_piece Subset.rfl hV
  have hd : ∀ x ∈ c, x ∉ V := fun x hx h => (mem_region.1 (subset_region hV h)).2 c hc hx
  -- the cut meets the closure of the piece
  obtain ⟨y, hyV, hyc⟩ : (closure V ∩ c).Nonempty := by
    by_contra hcV
    refine hd p hpc ((isConnected_of_isCutComponent hU).isPreconnected
      |>.subset_of_closure_inter_subset hVo ?_ ?_ (hcU hpc))
    · exact (isConnected_of_isCutComponent hV).nonempty.mono fun x hx => ⟨hVU hx, hx⟩
    rintro x ⟨hxV, hxU⟩
    have hx : x ∈ region I M.curves := mem_region.2 ⟨(mem_region.1 (subset_region hU hxU)).1,
      fun d hd' hxd => by
        by_cases e : d = c
        · exact hcV ⟨x, hxV, e ▸ hxd⟩
        · exact (mem_region.1 (subset_region hU hxU)).2 d ⟨hd', e⟩ hxd⟩
    have hW : IsCutComponent I M.curves (connectedComponentIn (region I M.curves) x) := ⟨x, hx, rfl⟩
    obtain ⟨w, hwW, hwV⟩ := mem_closure_iff.1 hxV _ ((isCutSystem M).isOpen_piece Subset.rfl hW)
      (mem_connectedComponentIn hx)
    exact (eq_or_disjoint hW hV).resolve_right (not_disjoint_iff.2 ⟨w, hwV, hwW⟩) ▸
      mem_connectedComponentIn hx
  rcases isPieceStar M hV with ⟨R, a, G, D, φ, hG, hφ, rfl, he, -⟩ | ⟨hT, -⟩
  · -- a circle of a chart of the piece goes onto the cut, so its lowest point to the marked one
    obtain ⟨z, hz, rfl⟩ := closure_minimal
      (image_mono (BordismPresentation.openHoledDisc_subset R a))
      ((BordismPresentation.isCompact_holedDisc R a).image_of_continuousOn hφ.1).isClosed hyV
    obtain ⟨K, hK, hzK⟩ := (mem_openHoledDisc_or_mem_circle hz).resolve_left fun h =>
      hd _ hyc (mem_image_of_mem φ h)
    obtain ⟨-, -, v, hv, -, rfl, -⟩ := hG
    obtain ⟨w, hw, hwK⟩ := exists_vertex_mem ((norm_nonneg v).trans hv.le) hK
    have hwc : φ w ∈ c := (image_circle_eq hφ hc hK hzK hyc).subset (mem_image_of_mem φ hwK)
    have hwp := (hφ.2.2.2.2.2 hw).resolve_right fun h =>
      disjoint_left.1 (M.disjoint_boundary c hc) hwc (X.markedPoints_subset h)
    exact ⟨_, he.superset (mem_image_of_mem _ (mem_image_of_mem _ hw)),
      w, right_mem_segment ℝ v w, (M.existsUnique_point c hc).unique ⟨hwp, hwc⟩ ⟨hp, hpc⟩⟩
  · have := hT.compactSpace
    exact (hd y hyc ((isCompact_iff_compactSpace.2 this).isClosed.closure_eq ▸ hyV)).elim

/-- **The distinguished edges of a subsurface may be chosen**, one in each of its pieces. -/
theorem exists_distinguished (hU : M.IsAdapted U) {Q : Set S → Prop}
    (hQ : ∀ V, IsCutComponent I M.curves V → V ⊆ U → ∃ A ∈ seamsIn M.edges V, Q A) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧ N.edges = M.edges ∧
      N.EdgesAgreeOff U M ∧ ∀ A ∈ seamsIn N.distinguished U, Q A := by
  classical
  have := X.t2Space
  obtain ⟨C, hC, hU⟩ := hU
  have hUo := (isCutSystem M).isOpen_piece hC hU
  have hV : ∀ V, IsCutComponent I M.curves V → (V ∩ U).Nonempty → V ⊆ U := fun V hV =>
    subset_of_isPreconnected hU (isConnected_of_isCutComponent hV).isPreconnected
      ((subset_region hV).trans (region_anti hC))
  choose! A hA hQA using hQ
  obtain ⟨N, hc, hp, hN⟩ := exists_marking_of_pieceStars (isCutSystem M) (seamsIn M.edges)
    (fun V => if V ⊆ U then {A V} else seamsIn M.distinguished V) fun V hV => by
      split_ifs with h
      exacts [(isPieceStar M hV).exchange (hA V hV h), isPieceStar M hV]
  have he : N.edges = M.edges := edges_eq_of_stars hc fun V hV => (hN V (hc ▸ hV)).1
  have hor : ∀ V, IsCutComponent I M.curves V → V ⊆ U ∨ Disjoint V U := fun V h =>
    or_iff_not_imp_right.2 fun hd => hV V h (not_disjoint_iff_nonempty_inter.1 hd)
  refine ⟨N, hc, hp, he, edgesAgreeOff_of_stars (hc ▸ hor) hor fun V hd => ⟨hc ▸ Iff.rfl,
    fun h => ⟨by rw [he], ?_⟩⟩, fun B hB => ?_⟩
  · rw [(hN V (hc ▸ h)).2, if_neg fun hVU =>
      (isConnected_of_isCutComponent h).nonempty.ne_empty (disjoint_self.1 (hd.mono_right hVU))]
  · obtain ⟨V, h, hBV⟩ := exists_piece_of_mem_edges N (N.distinguished_subset hB.1)
    rw [hc] at h
    obtain ⟨x, hxB, hxU⟩ := hB.2
    obtain ⟨w, hwU, hwV⟩ := mem_closure_iff.1
      (((isPieceStar M h).edges.2 B (he ▸ hBV)).2 hxB) U hUo hxU
    have hVU := hV V h ⟨w, hwV, hwU⟩
    have hB' := (hN V h).2.subset ⟨hB.1, hBV.2⟩
    rw [if_pos hVU] at hB'
    exact hB' ▸ hQA V h hVU

/-- Z-moves lead to an associativity move with any rule `P` which allows an edge in each piece. -/
theorem exists_zMoves {P : (ℂ → S) → ℂ → Set S → Prop} {φ : ℂ → S}
    (h : ∀ N b, (N = M ∧ b = -1 ∨ N = M' ∧ b = 1) →
      IsPieceChart X (N.curves \ {φ '' sphere b 2}) (N.points ∪ X.markedPoints) 4 {-2, 0, 2} φ ∧
      φ '' sphere b 2 ∈ N.curves ∧ φ (b - 2 * Complex.I) ∈ N.points ∧
      (∀ A ∈ N.edges, Disjoint A (φ '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im}))) ∧
      ∀ V, IsCutComponent I N.curves V → V ⊆ φ '' openHoledDisc 4 {-2, 0, 2} →
        ∃ A ∈ seamsIn N.edges V, P φ b A)
    (ho : Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) M M') :
    ∃ N N' : Marking X, Relation.ReflTransGen IsZMove M N ∧ IsAssociativityMoveBy P N N' ∧
      Relation.ReflTransGen IsZMove N' M' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h M (-1) (.inl ⟨rfl, rfl⟩)
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h M' 1 (.inr ⟨rfl, rfl⟩)
  obtain ⟨N, hc, hp, he, hN, hd⟩ := exists_distinguished ho.1 h5
  obtain ⟨N', hc', hp', he', hN', hd'⟩ := exists_distinguished ho.2.1 h5'
  refine ⟨N, N', reflTransGen_isZMove hc.symm hp.symm he.symm, ⟨φ, ?_, ?_⟩,
    reflTransGen_isZMove hc' hp' he'⟩
  · rintro L b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hc ▸ hp ▸ h1, hc ▸ h2, hp ▸ h3, he ▸ h4, hd⟩
    · exact ⟨hc' ▸ hp' ▸ h1', hc' ▸ h2', hp' ▸ h3', he' ▸ h4', hd'⟩
  · obtain ⟨⟨C, hC, hU⟩, ⟨C', hC', hU'⟩, hcut, hpt, hE, hD⟩ := ho
    exact ⟨⟨C, hc ▸ hC, hU⟩, ⟨C', hc' ▸ hC', hU'⟩, by rw [hc, hc', hcut], by rw [hp, hp', hpt],
      hN.1.trans (hE.trans hN'.1.symm), hN.2.trans (hD.trans hN'.2.symm)⟩

/-- **The rule for the distinguished edges does not matter for stars**, up to Z-moves, which change
the distinguished edges.  Let `P` be another rule which allows an edge in each pair of pants.  Then
two markings are joined by an associativity move, with Z-moves before and after it, if and only if
they are with the rule `P`. -/
theorem exists_zMoves_iff_of_rule {P : (ℂ → S) → ℂ → Set S → Prop}
    (hP : ∀ (M : Marking X) φ b V, HasCutAt M φ b → IsCutComponent I M.curves V →
      V ⊆ φ '' openHoledDisc 4 {-2, 0, 2} → ∃ A ∈ seamsIn M.edges V, P φ b A) :
    (∃ N N' : Marking X, Relation.ReflTransGen IsZMove M N ∧ IsAssociativityMove N N' ∧
      Relation.ReflTransGen IsZMove N' M') ↔
    ∃ N N' : Marking X, Relation.ReflTransGen IsZMove M N ∧ IsAssociativityMoveBy P N N' ∧
      Relation.ReflTransGen IsZMove N' M' := by
  constructor
  · rintro ⟨N, N', hN, ⟨φ, h, h', ho⟩, hN'⟩
    obtain ⟨L, L', hL, hLL', hL'⟩ := exists_zMoves (P := P) (φ := φ) (fun K b hK => by
      have hK : HasCutAt K φ b := by
        rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h, h']
      exact ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, fun V => hP K φ b V hK⟩) ho
    exact ⟨L, L', hN.trans hL, hLL', hL'.trans hN'⟩
  · rintro ⟨N, N', hN, ⟨φ, h, ho⟩, hN'⟩
    obtain ⟨L, L', hL, ⟨ψ, hψ, hoL⟩, hL'⟩ := exists_zMoves
      (P := fun φ b A => φ (b - 2 * Complex.I) ∈ A) (φ := φ) (fun K b hK => by
        obtain ⟨h1, h2, h3, h4, -⟩ := h K b hK
        exact ⟨h1, h2, h3, h4, fun V hV hVU => exists_edge_to_cut h1.2.2.1 h2
          (image_mono (sphere_subset_openHoledDisc (hK.imp And.right And.right))) h3
          (mem_image_of_mem φ (by simp [mem_sphere_iff_norm])) hV hVU⟩) ho
    exact ⟨L, L', hN.trans hL, ⟨ψ, hψ L _ (.inl ⟨rfl, rfl⟩), hψ L' _ (.inr ⟨rfl, rfl⟩), hoL⟩,
      hL'.trans hN'⟩

end FurtherNotions.SeamMoves
