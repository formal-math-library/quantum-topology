/-
Markings by stars, put together from stars in the pieces.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.FurtherTheory.GraphMarking.Legs
import Canon.Lemmas.FurtherTheory.GraphMarking.Star
import Canon.Surface.GraphMarking.Moves

/-!
# Markings by stars and their pieces

A marking is given by its cuts, their points, and a star with a distinguished edge in each piece.
It is maximal when every piece is a sphere with at most three holes.  This file takes markings
apart into the stars of their pieces and puts them together again.

## Main definitions

* `FurtherTheorems.MaximalMarkings.IsCutSystem`: the cuts and points of a marking.
* `FurtherTheorems.MaximalMarkings.IsPieceStar`: the star of a piece.
* `FurtherTheorems.MaximalMarkings.IsStar`: the star of a piece with at most three boundary circles.
* `FurtherTheorems.MaximalMarkings.IsMaximal`: every piece has at most three boundary circles.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_marking_of_pieceStars`,
  `FurtherTheorems.MaximalMarkings.exists_marking`: stars in the pieces make up a marking.
* `FurtherTheorems.MaximalMarkings.IsMaximal.exists_exchange`: one star may be exchanged.
* `FurtherTheorems.MaximalMarkings.eq_of_stars`: a marking is determined by them.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P U V : Set S} {G D : Set (Set S)} {M N : Marking X}

/-- Finitely many disjoint simple closed curves in the interior with a point on each. -/
structure IsCutSystem (I : ModelWithCorners ℝ E H) (C : Set (Set S)) (P : Set S) : Prop where
  finite : C.Finite
  isSimpleClosedCurve : ∀ c ∈ C, IsSimpleClosedCurve c
  pairwise_disjoint : C.Pairwise Disjoint
  disjoint_boundary : ∀ c ∈ C, Disjoint c (I.boundary S)
  points_subset : P ⊆ ⋃₀ C
  existsUnique_point : ∀ c ∈ C, ∃! p, p ∈ P ∧ p ∈ c

/-- The cuts and points of a marking. -/
theorem isCutSystem (M : Marking X) : IsCutSystem I M.curves M.points :=
  ⟨M.finite_curves, M.isSimpleClosedCurve, M.pairwise_disjoint, M.disjoint_boundary,
    M.points_subset, M.existsUnique_point⟩

/-- The curves of a cut system leave an open part of the interior. -/
theorem IsCutSystem.isOpen_region [T2Space S] (h : IsCutSystem I C P) {C' : Set (Set S)}
    (hC' : C' ⊆ C) : IsOpen (region I C') := by
  refine ((ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).union
    ?_).isOpen_compl
  rw [sUnion_eq_biUnion]
  refine (h.finite.subset hC').isClosed_biUnion fun c hc => ?_
  obtain ⟨γ, hγ, rfl⟩ := h.isSimpleClosedCurve c (hC' hc)
  exact (isCompact_range hγ.continuous).isClosed

/-- The pieces of a cut system are open. -/
theorem IsCutSystem.isOpen_piece [T2Space S] (h : IsCutSystem I C P) {C' : Set (Set S)}
    (hC' : C' ⊆ C) (hU : IsCutComponent I C' U) : IsOpen U := by
  obtain ⟨x, -, rfl⟩ := hU
  have := locallyConnectedSpace I S
  exact (h.isOpen_region hC').connectedComponentIn

/-- `G`, with the distinguished edges `D`, is the star of a piece `U`, cut off by the curves of `C`
with the points of `P`; on a closed sphere it is empty. -/
def IsPieceStar (X : ESurface I S) (C : Set (Set S)) (P U : Set S) (G D : Set (Set S)) : Prop :=
  (∃ R a G₀ D₀, ∃ φ : ℂ → S, IsStandardGraph R a G₀ D₀ ∧
      IsPieceChart X C (P ∪ X.markedPoints) R a φ ∧ φ '' openHoledDisc R a = U ∧
      G = (fun s => φ '' s) '' G₀ ∧ D = (fun s => φ '' s) '' D₀) ∨
    IsOfType U 0 0 0 ∧ G = ∅ ∧ D = ∅

/-- `G`, with the distinguished edges `D`, is the star of a piece `U` with at most three boundary
circles, cut off by the curves of `C` with the points of `P`; on a closed sphere it is empty. -/
def IsStar (X : ESurface I S) (C : Set (Set S)) (P U : Set S) (G D : Set (Set S)) : Prop :=
  (∃ R a G₀ D₀, ∃ φ : ℂ → S, a.card ≤ 2 ∧ IsStandardGraph R a G₀ D₀ ∧
      IsPieceChart X C (P ∪ X.markedPoints) R a φ ∧ φ '' openHoledDisc R a = U ∧
      G = (fun s => φ '' s) '' G₀ ∧ D = (fun s => φ '' s) '' D₀) ∨
    IsOfType U 0 0 0 ∧ G = ∅ ∧ D = ∅

/-- A star of a piece with at most three boundary circles is a star. -/
theorem IsStar.isPieceStar (h : IsStar X C P U G D) : IsPieceStar X C P U G D :=
  h.imp_left fun ⟨R, a, G₀, D₀, φ, _, h⟩ => ⟨R, a, G₀, D₀, φ, h⟩

/-- A marking is maximal when each of its pieces is a sphere with at most three holes. -/
def IsMaximal (M : Marking X) : Prop :=
  ∀ U, IsCutComponent I M.curves U →
    IsStar X M.curves M.points U (seamsIn M.edges U) (seamsIn M.distinguished U)

/-- A leg of a star lies in the closure of its part inside the disc with holes. -/
theorem segment_subset_closure {R : ℝ} {a : Finset ℂ} {v p : ℂ}
    (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (hv : ‖v‖ < R) (hv' : v.im < -1 / 2)
    (hp : p ∈ vertices R a) :
    segment ℝ v p ⊆ closure (segment ℝ v p ∩ openHoledDisc R a) := by
  have hvp : v ≠ p := fun e =>
    (vertex_bounds ha (half_lt_of_vertex hv hv') hp).2.2 (e ▸ vertex_mem ha hv hv')
  have hsub : openSegment ℝ v p ⊆ segment ℝ v p ∩ openHoledDisc R a := fun z hz =>
    ⟨openSegment_subset_segment ℝ v p hz, segment_sdiff_subset ha hv hv' hp
      ⟨openSegment_subset_segment ℝ v p hz, fun e => hvp (right_mem_openSegment_iff.1 (e ▸ hz))⟩⟩
  exact (segment_subset_closure_openSegment).trans (closure_mono hsub)

/-- The edges of a standard graph lie in the closure of the piece in which they are drawn. -/
theorem image_subset_closure {R : ℝ} {a : Finset ℂ} {G₀ D₀ : Set (Set ℂ)} {W : Set S} {φ : ℂ → S}
    (hG : IsStandardGraph R a G₀ D₀) (hφ : IsPieceChart X C W R a φ) {s : Set ℂ} (hs : s ∈ G₀) :
    φ '' s ⊆ closure (φ '' openHoledDisc R a) := by
  have hs' := (hG.edge hs).1
  obtain ⟨ha, -, v, hv, hv', rfl, -⟩ := hG
  obtain ⟨p, hp, rfl⟩ := hs
  rintro _ ⟨z, hz, rfl⟩
  exact closure_mono (image_mono inter_subset_right)
    (((hφ.1 z (hs' hz)).mono (inter_subset_left.trans hs')).mem_closure_image
      (segment_subset_closure ha hv hv' hp hz))

/-- The edges of the star of a piece enter it and lie in its closure, and the distinguished ones
are among them. -/
theorem IsPieceStar.edges (h : IsPieceStar X C P U G D) :
    D ⊆ G ∧ ∀ A ∈ G, (A ∩ U).Nonempty ∧ A ⊆ closure U := by
  rcases h with ⟨R, a, G₀, D₀, φ, hG, hφ, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · refine ⟨image_mono hG.ncard_eq.2.2, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, hzo⟩ := (hG.edge hs).2
    exact ⟨⟨φ z, mem_image_of_mem _ hz, mem_image_of_mem _ hzo⟩, image_subset_closure hG hφ hs⟩
  · exact ⟨Subset.rfl, fun A hA => hA.elim⟩

/-- An edge of the star of a piece enters no other piece. -/
theorem IsPieceStar.inter_nonempty_iff [T2Space S] (h : IsPieceStar X C P U G D)
    (hC : IsCutSystem I C P) (hU : IsCutComponent I C U) (hV : IsCutComponent I C V) {A : Set S}
    (hA : A ∈ G) :
    (A ∩ V).Nonempty ↔ U = V := by
  refine ⟨?_, fun e => e ▸ (h.edges.2 A hA).1⟩
  rintro ⟨x, hxA, hxV⟩
  refine (eq_or_disjoint hV hU).resolve_right fun hd => ?_
  exact disjoint_left.1 (hd.closure_left (hC.isOpen_piece Subset.rfl hV))
    ((h.edges.2 A hA).2 hxA) hxV

/-- An edge of the star of a piece with at most three boundary circles enters no other piece. -/
theorem IsStar.inter_nonempty_iff [T2Space S] (h : IsStar X C P U G D) (hC : IsCutSystem I C P)
    (hU : IsCutComponent I C U) (hV : IsCutComponent I C V) {A : Set S} (hA : A ∈ G) :
    (A ∩ V).Nonempty ↔ U = V :=
  h.isPieceStar.inter_nonempty_iff hC hU hV hA

/-- The edges of the stars of all pieces which meet a piece are those of its star. -/
theorem seamsIn_iUnion [T2Space S] (hC : IsCutSystem I C P) {G D G' : Set S → Set (Set S)}
    (h : ∀ U, IsCutComponent I C U → IsPieceStar X C P U (G U) (D U))
    (hG' : ∀ U, IsCutComponent I C U → G' U ⊆ G U) (hV : IsCutComponent I C V) :
    seamsIn (⋃ U ∈ {U | IsCutComponent I C U}, G' U) V = G' V := by
  refine subset_antisymm ?_ fun A hA =>
    ⟨mem_iUnion₂.2 ⟨V, hV, hA⟩, ((h V hV).edges.2 A (hG' V hV hA)).1⟩
  rintro A ⟨hA, hne⟩
  obtain ⟨U, hU, hAU⟩ := mem_iUnion₂.1 hA
  obtain rfl := ((h U hU).inter_nonempty_iff hC hU hV (hG' U hU hAU)).1 hne
  exact hAU

/-- **Stars in the pieces make up a marking.** -/
theorem exists_marking_of_pieceStars (hC : IsCutSystem I C P) (G D : Set S → Set (Set S))
    (h : ∀ U, IsCutComponent I C U → IsPieceStar X C P U (G U) (D U)) :
    ∃ M : Marking X, M.curves = C ∧ M.points = P ∧
      ∀ U, IsCutComponent I C U → seamsIn M.edges U = G U ∧ seamsIn M.distinguished U = D U := by
  have := X.t2Space
  have hG : ∀ V, IsCutComponent I C V →
      seamsIn (⋃ U ∈ {U | IsCutComponent I C U}, G U) V = G V := fun V hV =>
    seamsIn_iUnion hC h (fun _ _ => Subset.rfl) hV
  have hD : ∀ V, IsCutComponent I C V →
      seamsIn (⋃ U ∈ {U | IsCutComponent I C U}, D U) V = D V := fun V hV =>
    seamsIn_iUnion hC h (fun U hU => (h U hU).edges.1) hV
  let M : Marking X :=
    { curves := C
      points := P
      edges := ⋃ U ∈ {U | IsCutComponent I C U}, G U
      distinguished := ⋃ U ∈ {U | IsCutComponent I C U}, D U
      finite_curves := hC.finite
      isSimpleClosedCurve := hC.isSimpleClosedCurve
      pairwise_disjoint := hC.pairwise_disjoint
      disjoint_boundary := hC.disjoint_boundary
      points_subset := hC.points_subset
      existsUnique_point := hC.existsUnique_point
      distinguished_subset := iUnion₂_mono fun U hU => (h U hU).edges.1
      edge_meets := fun A hA => by
        obtain ⟨U, hU, hAU⟩ := mem_iUnion₂.1 hA
        exact ((h U hU).edges.2 A hAU).1.mono (inter_subset_inter_right _ (subset_region hU))
      exists_chart := fun x hx => by
        have hU : IsCutComponent I C (connectedComponentIn (I.boundary S ∪ ⋃₀ C)ᶜ x) :=
          ⟨x, hx, rfl⟩
        rcases h _ hU with ⟨R, a, G₀, D₀, φ, hG₀, hφ, hφU, he, hd⟩ | ⟨hT, he, -⟩
        · refine Or.inl ⟨R, a, G₀, D₀, φ, hG₀, hφ, ?_, ?_, ?_⟩
          · rw [hφU]
            exact mem_connectedComponentIn hx
          · rw [hφU, hG _ hU, he]
          · rw [hφU, hD _ hU, hd]
        · exact Or.inr ⟨hT, (hG _ hU).trans he⟩ }
  exact ⟨M, rfl, rfl, fun U hU => ⟨hG U hU, hD U hU⟩⟩

/-- **Stars in the pieces make up a maximal marking** if these have at most three boundary
circles. -/
theorem exists_marking (hC : IsCutSystem I C P) (G D : Set S → Set (Set S))
    (h : ∀ U, IsCutComponent I C U → IsStar X C P U (G U) (D U)) :
    ∃ M : Marking X, IsMaximal M ∧ M.curves = C ∧ M.points = P ∧
      ∀ U, IsCutComponent I C U → seamsIn M.edges U = G U ∧ seamsIn M.distinguished U = D U := by
  obtain ⟨M, rfl, rfl, hM⟩ := exists_marking_of_pieceStars hC G D fun U hU => (h U hU).isPieceStar
  exact ⟨M, fun U hU => (hM U hU).1 ▸ (hM U hU).2 ▸ h U hU, rfl, rfl, hM⟩

/-- The edges of a marking in a piece are a star. -/
theorem isPieceStar (M : Marking X) (hU : IsCutComponent I M.curves U) :
    IsPieceStar X M.curves M.points U (seamsIn M.edges U) (seamsIn M.distinguished U) := by
  obtain ⟨x, hx, rfl⟩ := hU
  rcases M.exists_chart x hx with ⟨R, a, G, D, φ, hG, hφ, hxφ, hGe, hDe⟩ | ⟨h, he⟩
  · obtain ⟨y, hy, hyφ⟩ := hφ.2.2.1
    rw [hyφ] at hxφ
    rw [← connectedComponentIn_eq hxφ, ← hyφ]
    exact Or.inl ⟨R, a, G, D, φ, hG, hφ, rfl, hGe, hDe⟩
  · exact Or.inr ⟨h, he, subset_empty_iff.1 fun A hA => he ▸ ⟨M.distinguished_subset hA.1, hA.2⟩⟩

/-- **One star may be exchanged.** -/
theorem exists_exchange (M : Marking X) (hU : IsCutComponent I M.curves U)
    (hs : IsPieceStar X M.curves M.points U G D) : ∃ N : Marking X, N.curves = M.curves ∧
      N.points = M.points ∧ seamsIn N.edges U = G ∧ seamsIn N.distinguished U = D ∧
      ∀ V, IsCutComponent I M.curves V → V ≠ U → seamsIn N.edges V = seamsIn M.edges V ∧
        seamsIn N.distinguished V = seamsIn M.distinguished V := by
  classical
  obtain ⟨N, hc, hp, hNs⟩ := exists_marking_of_pieceStars (isCutSystem M)
    (fun V => if V = U then G else seamsIn M.edges V)
    (fun V => if V = U then D else seamsIn M.distinguished V) fun V hV => by
      by_cases h : V = U
      · simpa [h] using hs
      · simpa [h] using isPieceStar M hV
  exact ⟨N, hc, hp, by simpa using (hNs U hU).1, by simpa using (hNs U hU).2,
    fun V hV hne => by simpa [hne] using hNs V hV⟩

/-- **One star may be exchanged** in a maximal marking. -/
theorem IsMaximal.exists_exchange (hM : IsMaximal M) (hU : IsCutComponent I M.curves U)
    (hs : IsStar X M.curves M.points U G D) : ∃ N : Marking X, IsMaximal N ∧ N.curves = M.curves ∧
      N.points = M.points ∧ seamsIn N.edges U = G ∧ seamsIn N.distinguished U = D ∧
      ∀ V, IsCutComponent I M.curves V → V ≠ U → seamsIn N.edges V = seamsIn M.edges V ∧
        seamsIn N.distinguished V = seamsIn M.distinguished V := by
  obtain ⟨N, hc, hp, he, hd, h⟩ := MaximalMarkings.exists_exchange M hU hs.isPieceStar
  refine ⟨N, fun V hV => ?_, hc, hp, he, hd, h⟩
  rw [hc] at hV ⊢
  rw [hp]
  by_cases hVU : V = U
  · subst hVU
    rwa [he, hd]
  · rw [(h V hV hVU).1, (h V hV hVU).2]
    exact hM V hV

/-- Every edge of a marking enters a piece. -/
theorem exists_piece_of_mem_edges (M : Marking X) {A : Set S} (hA : A ∈ M.edges) :
    ∃ U, IsCutComponent I M.curves U ∧ A ∈ seamsIn M.edges U := by
  obtain ⟨x, hxA, hx⟩ := M.edge_meets A hA
  exact ⟨_, ⟨x, hx, rfl⟩, hA, x, hxA, mem_connectedComponentIn hx⟩

/-- **A marking is determined by its stars.** -/
theorem eq_of_stars (hc : M.curves = N.curves) (hp : M.points = N.points)
    (h : ∀ U, IsCutComponent I M.curves U → seamsIn M.edges U = seamsIn N.edges U ∧
      seamsIn M.distinguished U = seamsIn N.distinguished U) : M = N := by
  have key : ∀ {M N : Marking X}, M.curves = N.curves → (∀ U, IsCutComponent I M.curves U →
      seamsIn M.edges U = seamsIn N.edges U ∧
        seamsIn M.distinguished U = seamsIn N.distinguished U) →
      M.edges ⊆ N.edges ∧ M.distinguished ⊆ N.distinguished := by
    refine fun {M N} hc h => ⟨fun A hA => ?_, fun A hA => ?_⟩
    · obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA
      exact ((h U hU).1.subset hAU).1
    · obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M (M.distinguished_subset hA)
      exact ((h U hU).2.subset ⟨hA, hAU.2⟩).1
  have h₁ := key hc h
  have h₂ := key hc.symm fun U hU => ⟨(h U (hc ▸ hU)).1.symm, (h U (hc ▸ hU)).2.symm⟩
  exact Marking.ext hc hp (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)

/-- Markings with the same stars in the pieces outside a set made of pieces agree off it. -/
theorem edgesAgreeOff_of_stars {O : Set S}
    (hMO : ∀ U, IsCutComponent I M.curves U → U ⊆ O ∨ Disjoint U O)
    (hNO : ∀ U, IsCutComponent I N.curves U → U ⊆ O ∨ Disjoint U O)
    (h : ∀ U, Disjoint U O → (IsCutComponent I M.curves U ↔ IsCutComponent I N.curves U) ∧
      (IsCutComponent I M.curves U → seamsIn M.edges U = seamsIn N.edges U ∧
        seamsIn M.distinguished U = seamsIn N.distinguished U)) :
    M.EdgesAgreeOff O N := by
  have key : ∀ {M N : Marking X}, (∀ U, IsCutComponent I M.curves U → U ⊆ O ∨ Disjoint U O) →
      (∀ U, Disjoint U O → (IsCutComponent I M.curves U ↔ IsCutComponent I N.curves U) ∧
        (IsCutComponent I M.curves U → seamsIn M.edges U = seamsIn N.edges U ∧
          seamsIn M.distinguished U = seamsIn N.distinguished U)) →
      M.edges \ seamsIn M.edges O ⊆ N.edges \ seamsIn N.edges O ∧
        M.distinguished \ seamsIn M.distinguished O ⊆
          N.distinguished \ seamsIn N.distinguished O := by
    intro M N hMO h
    have hA : ∀ A ∈ M.edges, ¬ (A ∩ O).Nonempty → ∃ U, IsCutComponent I M.curves U ∧
        (A ∩ U).Nonempty ∧ Disjoint U O := fun A hA hAO => by
      obtain ⟨U, hU, -, hne⟩ := exists_piece_of_mem_edges M hA
      exact ⟨U, hU, hne, (hMO U hU).resolve_left fun hs =>
        hAO (hne.mono (inter_subset_inter_right _ hs))⟩
    refine ⟨fun A ⟨hAM, hAO⟩ => ?_, fun A ⟨hAM, hAO⟩ => ?_⟩
    · obtain ⟨U, hU, hne, hd⟩ := hA A hAM fun hx => hAO ⟨hAM, hx⟩
      exact ⟨(((h U hd).2 hU).1.subset ⟨hAM, hne⟩).1, fun hx => hAO ⟨hAM, hx.2⟩⟩
    · obtain ⟨U, hU, hne, hd⟩ := hA A (M.distinguished_subset hAM) fun hx => hAO ⟨hAM, hx⟩
      exact ⟨(((h U hd).2 hU).2.subset ⟨hAM, hne⟩).1, fun hx => hAO ⟨hAM, hx.2⟩⟩
  have h₁ := key hMO h
  have h₂ := key hNO fun U hd => ⟨(h U hd).1.symm, fun hU =>
    ⟨((h U hd).2 ((h U hd).1.2 hU)).1.symm, ((h U hd).2 ((h U hd).1.2 hU)).2.symm⟩⟩
  exact ⟨h₁.1.antisymm h₂.1, h₁.2.antisymm h₂.2⟩

end FurtherTheorems.MaximalMarkings
