/-
Joined maximal markings are joined in the complex of the elementary moves.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.AnnulusStars
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ZMoves
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# From moves to paths in the complex of maximal markings

The vertices of the complex of maximal markings are isotopy classes and its edges are the elementary
moves.  A half twist and an S-move may leave any edge of the trinion distinguished, while the edges
of the complex fix it.  Z-moves make up for this.  So joined markings are joined by a path.

## Main results

* `FurtherTheorems.MaximalMarkings.isMaximal_iff`: maximal markings by the types of their pieces.
* `FurtherTheorems.MaximalMarkings.IsJoined.reachable`: joined markings are joined by a path.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N : Marking X}

/-- A marking is maximal when all its pieces are spheres with at most three holes. -/
theorem isMaximal_iff : IsMaximal M ↔
    ∀ U : Set S, IsCutComponent I M.curves U → ∃ n ≤ 3, IsOfType U 0 0 n := by
  refine forall₂_congr fun U hU => ⟨?_, ?_⟩
  · rintro (⟨R, a, G, D, φ, ha, hG, hφ, rfl, -⟩ | ⟨h, -⟩)
    · exact ⟨a.card + 1, by omega, isOfType_of_isStandardGraph hG hφ⟩
    · exact ⟨0, by omega, h⟩
  · rintro ⟨n, hn, h⟩
    rcases isPieceStar M hU with ⟨R, a, G, D, φ, hG, hφ, rfl, h'⟩ | h'
    · have := ((isOfType_of_isStandardGraph hG hφ).type_unique h).2.2
      exact .inl ⟨R, a, G, D, φ, by omega, hG, hφ, rfl, h'⟩
    · exact .inr h'

/-- Whether a marking is maximal depends only on its cuts. -/
theorem IsMaximal.of_curves_eq (hM : IsMaximal M) (h : M.curves = N.curves) : IsMaximal N :=
  isMaximal_iff.2 (h ▸ isMaximal_iff.1 hM)

/-- The class of a maximal marking. -/
def IsMaximal.toClass (hM : IsMaximal M) : MaximalMarkingClass X :=
  ⟨⟦M⟧, M, rfl, isMaximal_iff.1 hM⟩

/-- Every vertex of the complex is the class of a maximal marking. -/
theorem exists_toClass (a : MaximalMarkingClass X) : ∃ M, ∃ hM : IsMaximal M, hM.toClass = a := by
  obtain ⟨_, M, rfl, hM⟩ := a
  exact ⟨M, isMaximal_iff.2 hM, rfl⟩

/-- **The first edge of a trinion may be distinguished.**  For each chart of a trinion in which the
graph is standard, a change of the distinguished edge makes it the one to the outer circle. -/
theorem IsMaximal.exists_isDrawnBelow (hM : IsMaximal M) {G D : Set (Set ℂ)} {φ : ℂ → S}
    (hφ : M.IsPantsChart G D φ) : ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧
      N.edges = M.edges ∧ N.EdgesAgreeOff (φ '' openHoledDisc 2 pantsHoles) M ∧
      IsDrawnBelow N 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} φ := by
  obtain ⟨⟨D₀, hG⟩, hφ, he, -⟩ := hφ
  have hU := hφ.2.2.1
  obtain ⟨N, -, hc, hp, hNe, hNd, h⟩ := hM.exists_exchange hU
    (.inl ⟨2, pantsHoles, G, D₀, φ, Finset.card_le_two, hG, hφ, rfl, rfl, rfl⟩)
  have hN : AgreeOff (φ '' openHoledDisc 2 pantsHoles) N M := ⟨hc, hp, fun V hV => h V (hc ▸ hV)⟩
  refine ⟨N, hc, hp, edges_eq_of_stars hc fun V hV => ?_, hN.edgesAgreeOff (hc ▸ hU), ?_⟩
  · by_cases e : V = φ '' openHoledDisc 2 pantsHoles
    · rw [e, hNe, he]
    · exact (h V (hc ▸ hV) e).1
  · simpa using isDrawnBelow_of_star hG (hc ▸ hp ▸ hφ) hNe hNd

variable [FiniteDimensional ℝ E] [T2Space S]

/-- An elementary move between maximal markings joins their classes. -/
theorem reachable_of_move (hM : IsMaximal M) (hN : IsMaximal N)
    (h : (IsZMove M N ∨ IsFMove M N ∨ IsAMove M N) ∨ IsBMove M N ∨ IsSMove M N) :
    (SimpleGraph.fromEdgeSet (moves X)).Reachable hM.toClass hN.toClass := by
  by_cases e : hM.toClass = hN.toClass
  · rw [e]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2
      ⟨h.imp (fun h => ⟨_, _, rfl, M, N, h, rfl, rfl⟩) fun h => ⟨_, _, rfl, M, N, h, rfl, rfl⟩, e⟩)

/-- A change of distinguished edges leads to a path. -/
theorem reachable_of_edges_eq (hM : IsMaximal M) (hN : IsMaximal N) (hc : M.curves = N.curves)
    (hp : M.points = N.points) (he : M.edges = N.edges) :
    (SimpleGraph.fromEdgeSet (moves X)).Reachable hM.toClass hN.toClass := by
  have h := reflTransGen_isZMove hc hp he
  clear hc hp he
  induction h with
  | refl => exact .refl _
  | @tail K N _ h ih =>
    have hK : IsMaximal K := hN.of_curves_eq h.1.symm
    exact (ih hK).trans (reachable_of_move hK hN (.inl (.inl h)))

/-- A half twist leads to a path, whatever edge is distinguished. -/
theorem reachable_of_isBraidingMove (hM : IsMaximal M) (hN : IsMaximal N)
    (h : M.IsBraidingMove N) :
    (SimpleGraph.fromEdgeSet (moves X)).Reachable hM.toClass hN.toClass := by
  obtain ⟨hc, hp, G, D, φ, hφN, hφM, hMN⟩ := h
  have hU := hφN.2.1.2.2.1
  obtain ⟨M', hMc, hMp, hMe, hMM', hM'⟩ := hM.exists_isDrawnBelow hφM
  obtain ⟨N', hNc, hNp, hNe, hNN', hN'⟩ := hN.exists_isDrawnBelow hφN
  rw [image_comp, halfTwist_image_open] at hMM'
  refine (reachable_of_edges_eq hM (hM.of_curves_eq hMc.symm) hMc.symm hMp.symm hMe.symm).trans
    ((reachable_of_move _ (hN.of_curves_eq hNc.symm) (.inr (.inl ⟨φ, ?_, hM', hN'⟩))).trans
      (reachable_of_edges_eq _ hN hNc hNp hNe))
  exact ⟨⟨_, (hMc.trans hc).superset, hU⟩, ⟨_, hNc.superset, hU⟩, by rw [hMc, hNc, hc],
    by rw [hMp, hNp, hp], (hMM'.1.trans hMN.1).trans hNN'.1.symm,
    (hMM'.2.trans hMN.2).trans hNN'.2.symm⟩

/-- An S-move leads to a path, whatever edge is distinguished. -/
theorem reachable_of_isSMove (hM : IsMaximal M) (hN : IsMaximal N) (h : M.IsSMove N) :
    (SimpleGraph.fromEdgeSet (moves X)).Reachable hM.toClass hN.toClass := by
  obtain ⟨c, hc, G, D, φ, hφ, hl, hr, s, t, hs, ht, hNM⟩ := h
  obtain ⟨M', hMc, hMp, hMe, -, hM'⟩ := hM.exists_isDrawnBelow hφ
  have hM₁ := hM.of_curves_eq hMc.symm
  obtain rfl : N = image (s * t * s)⁻¹ M := eq_image _ hNM.symm
  refine (reachable_of_edges_eq hM hM₁ hMc.symm hMp.symm hMe.symm).trans
    ((reachable_of_move hM₁ (hM₁.image (s * t * s)⁻¹) (.inr (.inr ⟨c, hMc.superset hc, φ, hM',
      hl.subset (mem_image_of_mem φ ?_), hr.subset (mem_image_of_mem φ ?_), s, t, hs, ht,
      ?_⟩))).trans (reachable_of_edges_eq _ hN ?_ ?_ ?_))
  · simp [leftPoint, sub_eq_add_neg, add_comm (-1 : ℂ)]
  · simp [rightPoint]
  · simpa using (isImage_image (s * t * s)⁻¹ M').symm
  · rw [curves_image, curves_image, hMc]
  · rw [points_image, points_image, hMp]
  · rw [edges_image, edges_image, hMe]

variable (X) in
/-- The maximal markings whose classes are joined by a path are related, and this relation contains
the elementary moves. -/
theorem isMoveRelation_reachable : IsMoveRelation fun M N : Marking X =>
    ∃ (hM : IsMaximal M) (hN : IsMaximal N),
      (SimpleGraph.fromEdgeSet (moves X)).Reachable hM.toClass hN.toClass where
  symm := fun ⟨hM, hN, h⟩ => ⟨hN, hM, h.symm⟩
  trans := fun ⟨hM, _, h⟩ ⟨_, hN, h'⟩ => ⟨hM, hN, h.trans h'⟩
  isotopy := fun {M N} hM h => by
    obtain ⟨k, hk, hMN⟩ := id h
    let k' : homeoGroup X.orientation (∅ : Set S) :=
      ⟨k, mem_homeoGroup_of_isotopic (Homeomorph.mem_isotopicToOne.1 hk)⟩
    obtain rfl : N = image k' M := eq_image k' hMN
    have e : hM.toClass = (hM.image k').toClass := Subtype.ext (Quotient.sound h)
    exact ⟨hM, hM.image k', e ▸ .refl _⟩
  distinguished hM hN hc hp he := ⟨hM, hN, reachable_of_edges_eq hM hN hc hp he⟩
  removal hM hN h := ⟨hM, hN, reachable_of_move hM hN (.inl (.inr (.inl h)))⟩
  braiding hM hN h := ⟨hM, hN, reachable_of_isBraidingMove hM hN h⟩
  fusion hM hN h := ⟨hM, hN, reachable_of_move hM hN (.inl (.inr (.inr h)))⟩
  sMove hM hN h := ⟨hM, hN, reachable_of_isSMove hM hN h⟩

/-- **Joined maximal markings are joined by a path** in the complex of the elementary moves. -/
theorem IsJoined.reachable (hM : IsMaximal M) (hN : IsMaximal N) (h : IsJoined M N) :
    (SimpleGraph.fromEdgeSet (moves X)).Reachable hM.toClass hN.toClass :=
  (h _ (isMoveRelation_reachable X)).2.2

end FurtherTheorems.MaximalMarkings
