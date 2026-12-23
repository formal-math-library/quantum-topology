/-
Changing the distinguished edges of a marking by Z-moves.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.FinitePieces
import Canon.FurtherTheorems.MaximalMarkings

/-!
# Z-moves

A marking has one distinguished edge in each piece, unless the piece is a closed sphere.  So two
markings which differ only in their distinguished edges are joined by Z-moves, one for each piece.

## Main results

* `FurtherTheorems.MaximalMarkings.reflTransGen_isZMove`: changing distinguished edges by Z-moves.
* `FurtherTheorems.MaximalMarkings.IsSame.subdivides`: the same for classes of markings.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {U V : Set S} {M N : Marking X}

/-- Markings with the same edges in each piece have the same edges. -/
theorem edges_eq_of_stars (hc : M.curves = N.curves)
    (h : ∀ U, IsCutComponent I M.curves U → seamsIn M.edges U = seamsIn N.edges U) :
    M.edges = N.edges := by
  refine subset_antisymm (fun A hA => ?_) fun A hA => ?_
  · obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA
    exact ((h U hU).subset hAU).1
  · obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges N hA
    exact ((h U (hc ▸ hU)).superset hAU).1

/-- A piece with edges has one distinguished edge. -/
theorem exists_seamsIn_distinguished (M : Marking X) (hU : IsCutComponent I M.curves U) :
    seamsIn M.edges U = ∅ ∨ ∃ A, seamsIn M.distinguished U = {A} := by
  rcases isPieceStar M hU with ⟨R, a, G, D, φ, hG, -, -, -, hd⟩ | ⟨-, he, -⟩
  · obtain ⟨-, -, v, -, -, -, rfl⟩ := hG
    exact .inr ⟨_, hd.trans image_singleton⟩
  · exact .inl he

/-- **The distinguished edge of one piece may be exchanged** for the one of a marking with the same
edges. -/
theorem exists_zMove (hc : M.curves = N.curves) (hp : M.points = N.points) (he : M.edges = N.edges)
    (hU : IsCutComponent I M.curves U) : ∃ L : Marking X, L.curves = M.curves ∧
      L.points = M.points ∧ L.edges = M.edges ∧
      seamsIn L.distinguished U = seamsIn N.distinguished U ∧
      (∀ V, IsCutComponent I M.curves V → V ≠ U →
        seamsIn L.distinguished V = seamsIn M.distinguished V) ∧ (M = L ∨ IsZMove M L) := by
  have := X.t2Space
  obtain ⟨L, hLc, hLp, hLe, hLd, hL⟩ :=
    exists_exchange M hU (hc ▸ hp ▸ isPieceStar N (hc ▸ hU) : IsPieceStar X M.curves M.points U _ _)
  have hLM : L.edges = M.edges := edges_eq_of_stars hLc fun V hV => by
    by_cases e : V = U
    · rw [e, hLe, he]
    · exact (hL V (hLc ▸ hV) e).1
  refine ⟨L, hLc, hLp, hLM, hLd, fun V hV e => (hL V hV e).2, ?_⟩
  by_cases hMN : seamsIn M.distinguished U = seamsIn N.distinguished U
  · refine .inl (eq_of_stars hLc.symm hLp.symm fun V hV => ⟨by rw [hLM], ?_⟩)
    by_cases e : V = U
    · rw [e, hLd, hMN]
    · exact (hL V hV e).2.symm
  have hD : ∀ {L : Marking X}, seamsIn L.distinguished U ⊆ seamsIn L.edges U := fun {L} A hA =>
    ⟨L.distinguished_subset hA.1, hA.2⟩
  obtain ⟨A, hA⟩ : ∃ A, seamsIn M.distinguished U = {A} :=
    (exists_seamsIn_distinguished M hU).resolve_left fun h =>
      hMN ((subset_empty_iff.1 (h ▸ hD)).trans (subset_empty_iff.1 (h ▸ he ▸ hD)).symm)
  obtain ⟨B, hB⟩ : ∃ B, seamsIn N.distinguished U = {B} :=
    (exists_seamsIn_distinguished N (hc ▸ hU)).resolve_left fun h =>
      hMN ((subset_empty_iff.1 (h ▸ he ▸ hD)).trans (subset_empty_iff.1 (h ▸ hD)).symm)
  have hAM : A ∈ seamsIn M.distinguished U := hA ▸ rfl
  have hBL : B ∈ seamsIn L.distinguished U := hLd ▸ hB ▸ rfl
  refine .inr ⟨hLc.symm, hLp.symm, hLM.symm, A, hAM.1, B, fun h => hMN ?_, ?_⟩
  · rw [hA, hB, show B = A from hA.subset ⟨h, hBL.2⟩]
  ext K
  refine ⟨fun hK => ?_, ?_⟩
  · obtain ⟨V, hV, -, hKV⟩ := exists_piece_of_mem_edges L (L.distinguished_subset hK)
    rw [hLc] at hV
    by_cases e : V = U
    · exact .inl ((hLd.trans hB).subset ⟨hK, e ▸ hKV⟩)
    · refine .inr ⟨((hL V hV e).2.subset ⟨hK, hKV⟩).1, ?_⟩
      rintro rfl
      exact e (((isPieceStar M hU).inter_nonempty_iff (isCutSystem M) hU hV (hD hAM)).1 hKV).symm
  · rintro (rfl | ⟨hK, hKA⟩)
    · exact hBL.1
    · obtain ⟨V, hV, -, hKV⟩ := exists_piece_of_mem_edges M (M.distinguished_subset hK)
      exact ((hL V hV fun e => hKA (hA.subset ⟨hK, e ▸ hKV⟩)).2.superset ⟨hK, hKV⟩).1

/-- **Z-moves change the distinguished edges.**  Markings with the same cuts, points and edges are
joined by Z-moves. -/
theorem reflTransGen_isZMove (hc : M.curves = N.curves) (hp : M.points = N.points)
    (he : M.edges = N.edges) : Relation.ReflTransGen IsZMove M N := by
  have key : ∀ F : Set (Set S), F.Finite → ∀ M : Marking X, M.curves = N.curves →
      M.points = N.points → M.edges = N.edges → (∀ V, IsCutComponent I M.curves V → V ∉ F →
        seamsIn M.distinguished V = seamsIn N.distinguished V) →
      Relation.ReflTransGen IsZMove M N := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty =>
      intro M hc hp he h
      rw [eq_of_stars hc hp fun V hV => ⟨by rw [he], h V hV (notMem_empty V)⟩]
    | @insert U F _ _ ih =>
      intro M hc hp he h
      by_cases hU : IsCutComponent I M.curves U
      · obtain ⟨L, hLc, hLp, hLe, hLU, hLV, hL⟩ := exists_zMove hc hp he hU
        have hLN := ih L (hLc.trans hc) (hLp.trans hp) (hLe.trans he) fun V hV hVF => by
          by_cases e : V = U
          · exact e ▸ hLU
          · exact (hLV V (hLc ▸ hV) e).trans (h V (hLc ▸ hV) fun h' => h'.elim e hVF)
        rcases hL with rfl | hL
        · exact hLN
        · exact .head hL hLN
      · exact ih M hc hp he fun V hV hVF => h V hV fun h' => h'.elim (fun e => hU (e ▸ hV)) hVF
  exact key _ ((isCutSystem M).finite_pieces X) M hc hp he fun V hV h' => (h' hV).elim

/-- A sequence of F-moves and Z-moves leads from the first class of markings to the second. -/
def Subdivides : MarkingClass X → MarkingClass X → Prop :=
  Relation.ReflTransGen (Relation.Map (fun M M' : Marking X => IsFMove M M' ∨ IsZMove M M')
    (⟦·⟧) (⟦·⟧))

/-- A Z-move keeps a marking up to its distinguished edges. -/
theorem IsZMove.isSame (h : IsZMove M N) : IsSame M N :=
  ⟨M, Setoid.refl M, h.1, h.2.1, h.2.2.1⟩

/-- Z-moves and isotopies lead from a marking to one with the same edges. -/
theorem IsSame.subdivides (h : IsSame N M) : Subdivides ⟦N⟧ (⟦M⟧ : MarkingClass X) := by
  obtain ⟨N', h, hc, hp, he⟩ := h
  exact Quotient.sound h ▸ (reflTransGen_isZMove hc hp he).lift
    (fun L : Marking X => (⟦L⟧ : MarkingClass X)) fun L L' hL => ⟨L, L', .inr hL, rfl, rfl⟩

end FurtherTheorems.MaximalMarkings
