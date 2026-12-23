/-
Refinements of markings by one cut, compared in pairs.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnFusion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.CutPositions
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.MoveCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Refinements

/-!
# Pairs of refinements of a marking

A refinement by one cut is a proper step when the cut leaves at least three boundary circles on both
sides.  In a piece with `p + 1` boundary circles the possible cuts are the diagonals of a polygon
with `p + 1` sides.  Two diagonals which cross are compared through a third one.  In a quadrangle
there is none; there an A-move exchanges the two.

## Main result

* `FurtherTheorems.MaximalMarkings.isRefinement`: the steps fulfil the conditions of the abstract
  induction.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory Relation
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N N' : Marking X} {φ φ' : ℂ → S} {i j i' j' : ℕ} {R R' : ℝ}
  {a a' : Finset ℂ} {U : Set S}

/-- The piece of a chart which draws the edges below. -/
theorem IsLowerChart.isOfType (h : IsLowerChart M R a φ) :
    IsOfType (φ '' openHoledDisc R a) 0 0 (a.card + 1) :=
  Marking.isOfType_image (by linarith [h.isRowDisc.half_lt]) (fun z hz => (h.isRowDisc.mem z hz).2)
    h.isRowDisc.pairwise h.isPieceChart

/-- A piece which is not a closed sphere has a chart which draws the edges below. -/
theorem exists_isLowerChart (M : Marking X) (hU : IsCutComponent I M.curves U) :
    IsOfType U 0 0 0 ∨ ∃ R a φ, IsLowerChart M R a φ ∧ φ '' openHoledDisc R a = U := by
  obtain ⟨R, a, G, D, φ, hG, hφ, rfl, he, -⟩ | ⟨h, -⟩ := isPieceStar M hU
  · obtain ⟨ha, hd, v, hv, hv', rfl, -⟩ := hG
    have hR : 1 / 2 < R := by linarith [neg_le_of_abs_le (Complex.abs_im_le_norm v)]
    refine .inr ⟨R, a, φ, ⟨⟨hR, ha, hd⟩, hφ, ?_⟩, rfl⟩
    rw [he, image_image]
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨segment ℝ v p, subset_inter ?_ ((convex_halfSpace_im_le 0).segment_subset ?_ ?_),
      (convex_segment v p).isPreconnected, rfl⟩
    · exact (segment_subset_closure ha hv hv' hp).trans (closure_minimal
        (inter_subset_right.trans (BordismPresentation.openHoledDisc_subset R a))
          (BordismPresentation.isCompact_holedDisc R a).isClosed)
    · exact (hv'.trans (by norm_num)).le
    · obtain rfl | ⟨z, hz, rfl⟩ := hp
      · simp; linarith
      · simp [(ha z hz).1]
  · exact .inl h

/-- A piece with more than three boundary circles has a chart from a disc with at least three holes
which draws the edges below. -/
theorem exists_isLowerChart_of_forall (hU : IsCutComponent I M.curves U)
    (hn : ∀ n ≤ 3, ¬ IsOfType U 0 0 n) :
    ∃ R a φ, IsLowerChart M R a φ ∧ φ '' openHoledDisc R a = U ∧ 3 ≤ a.card := by
  obtain h | ⟨R, a, φ, hφ, rfl⟩ := exists_isLowerChart M hU
  · exact absurd h (hn 0 (by norm_num))
  · exact ⟨R, a, φ, hφ, rfl, by_contra fun ha => hn _ (by omega) hφ.isOfType⟩

/-- A cut in a closed sphere does not change the size. -/
theorem IsCutIn.size_eq [T2Space S] (h : IsCutIn U N M) (hU : IsOfType U 0 0 0) :
    size N = size M := by
  obtain ⟨c, hcU, hc⟩ := h.curves
  exact size_eq_of_sphere h.isCutComponent hU hcU hc

/-- A marking which is not maximal has a piece with more than three boundary circles. -/
theorem exists_piece_of_size_ne_zero (h : size M ≠ 0) :
    ∃ U, IsCutComponent I M.curves U ∧ ∀ n ≤ 3, ¬ IsOfType U 0 0 n := by
  rw [Ne, size_eq_zero_iff] at h
  push Not at h
  exact h

/-- Such a marking has a chart from a disc with at least three holes which draws the edges below. -/
theorem exists_isLowerChart_of_size_ne_zero (h : size M ≠ 0) :
    ∃ R a φ, IsLowerChart M R a φ ∧ 3 ≤ a.card := by
  obtain ⟨U, hU, hn⟩ := exists_piece_of_size_ne_zero h
  obtain ⟨R, a, φ, hφ, -, ha⟩ := exists_isLowerChart_of_forall hU hn
  exact ⟨R, a, φ, hφ, ha⟩

variable [FiniteDimensional ℝ E]

/-- Maximal markings which agree or are exchanged by an A-move, up to isotopies and the
distinguished edges. -/
def IsExchange (P Q : Marking X) : Prop :=
  IsSame P Q ∨ ∃ K K', IsSame P K ∧ IsSame Q K' ∧ (IsAMove K K' ∨ IsAMove K' K)

/-- Markings with a common proper refinement, or maximal ones which an A-move exchanges. -/
def IsLinked (P Q : Marking X) : Prop :=
  (∃ L, IsProper Refines size L P ∧ IsProper Refines size L Q) ∨
    size P = 0 ∧ size Q = 0 ∧ IsExchange P Q

/-- Being linked is symmetric. -/
theorem IsLinked.symm (h : IsLinked N N') : IsLinked N' N := by
  obtain ⟨L, h₁, h₂⟩ | ⟨h₁, h₂, h₃ | ⟨K, K', h₃, h₄, h₅⟩⟩ := h
  exacts [.inl ⟨L, h₂, h₁⟩, .inr ⟨h₂, h₁, .inl h₃.symm⟩,
    .inr ⟨h₂, h₁, .inr ⟨K', K, h₄, h₃, h₅.symm⟩⟩]

/-- A cut with at least three boundary circles on both sides is a proper step. -/
theorem HasCutAt.isProper (h : HasCutAt M R a φ i j N) (hj : 2 ≤ j) (hj' : j < a.card) :
    IsProper Refines size N M :=
  ⟨h.refines, by have := h.size_add; omega⟩

/-- Markings which are the same are linked. -/
theorem IsSame.isLinked (h : IsSame N N') : IsLinked N N' := by
  by_cases h0 : size N = 0
  · exact .inr ⟨h0, size_eq_of_isSame h ▸ h0, .inl h⟩
  · obtain ⟨R, a, φ, hφ, ha⟩ := exists_isLowerChart_of_size_ne_zero h0
    obtain ⟨L, hL⟩ := hφ.exists_hasCutAt (i := 0) (j := 2) (by omega)
    have := hL.isProper le_rfl ha
    exact .inl ⟨L, this, this.1.congr (.refl L) h.symm, size_eq_of_isSame h ▸ this.2⟩

variable [T2Space S]

/-- A refinement by one step has a round cut or a cut in a closed sphere. -/
theorem Refines.exists_cut (h : Refines N M) : (∃ R a φ i j, HasCutAt M R a φ i j N) ∨
    ∃ (U : Set S) (N' : Marking X), IsSame N N' ∧ IsOfType U 0 0 0 ∧ IsCutIn U N' M := by
  obtain ⟨N₁, M₁, h₁, h₂, h₃⟩ := h
  obtain ⟨N₂, h₄, ⟨R, a, φ, b, r, h₅⟩ | ⟨U, hU, h₅⟩⟩ := h₂.exists_cut h₃
  · exact .inl ⟨R, a, φ, _, _, b, r, N₂, h₅, h₁.trans h₄, rfl, rfl⟩
  · exact .inr ⟨U, N₂, h₁.trans h₄, hU, h₅⟩

/-- All proper steps are of this kind. -/
theorem IsProper.exists_hasCutAt (h : IsProper Refines size N M) :
    ∃ R a φ i j, HasCutAt M R a φ i j N ∧ 2 ≤ j ∧ j < a.card := by
  obtain ⟨R, a, φ, i, j, hN⟩ | ⟨U, N', e, hU, h'⟩ := h.1.exists_cut
  · have := hN.size_add
    have := hN.add_le
    have := h.2
    exact ⟨R, a, φ, i, j, hN, by omega, by omega⟩
  · exact absurd (size_eq_of_isSame e ▸ h'.size_eq hU) h.2.ne

/-- Two cuts in one chart, with at least three boundary circles on both sides. -/
theorem HasCutAt.exists_isLinked_of_le (hN : HasCutAt M R a φ i j N)
    (hN' : HasCutAt M R a φ i' j' N') (h₁ : 2 ≤ j) (h₂ : j < a.card) (h₁' : 2 ≤ j')
    (h₂' : j' < a.card) (h : i ≤ i') :
    ∃ D, IsProper Refines size D M ∧ IsLinked N D ∧ IsLinked D N' := by
  have hle := hN.add_le
  have hle' := hN'.add_le
  have nested : ∀ {i j i' j' : ℕ} {N N' : Marking X}, HasCutAt M R a φ i j N →
      HasCutAt M R a φ i' j' N' → i ≤ i' → i' + j' ≤ i + j → 2 ≤ j' → j' < j → j < a.card →
      IsLinked N N' := fun hN hN' h₁ h₂ h₃ h₄ h₅ => by
    obtain ⟨K, hK, hK', h, h'⟩ := hN.exists_nested hN' h₁ h₂
    exact .inl ⟨K, ⟨hK, h h₃ h₄⟩, hK', h' h₄ h₅⟩
  have disj : ∀ {i j i' j' : ℕ} {N N' : Marking X}, HasCutAt M R a φ i j N →
      HasCutAt M R a φ i' j' N' → i + j ≤ i' → 2 ≤ j → 2 ≤ j' →
      IsLinked N N' := fun hN hN' h₁ h₂ h₃ => by
    obtain ⟨K, hK, hK', h, h'⟩ := hN.exists_disjoint hN' h₁
    exact .inl ⟨K, ⟨hK, h h₃⟩, hK', h' h₂⟩
  by_cases e : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := e
    exact ⟨N', hN'.isProper h₁' h₂', (hN.isSame hN').isLinked, (IsSame.refl N').isLinked⟩
  by_cases h₃ : i' + j' ≤ i + j
  · exact ⟨N', hN'.isProper h₁' h₂', nested hN hN' h h₃ h₁' (by omega) h₂,
      (IsSame.refl N').isLinked⟩
  by_cases h₄ : i = i'
  · exact ⟨N', hN'.isProper h₁' h₂', (nested hN' hN h₄.ge (by omega) h₁ (by omega) h₂').symm,
      (IsSame.refl N').isLinked⟩
  by_cases h₅ : i + j ≤ i'
  · exact ⟨N', hN'.isProper h₁' h₂', disj hN hN' h₅ h₁ h₁', (IsSame.refl N').isLinked⟩
  have third : ∀ {k l : ℕ}, k + l ≤ a.card → ∃ D, HasCutAt M R a φ k l D := fun h =>
    hN.isLowerChart.exists_hasCutAt h
  by_cases h₆ : i + 2 ≤ i'
  · obtain ⟨D, hD⟩ := third (k := i) (l := i' - i) (by omega)
    exact ⟨D, hD.isProper (by omega) (by omega),
      nested hN hD le_rfl (by omega) (by omega) (by omega) h₂,
      disj hD hN' (by omega) (by omega) h₁'⟩
  by_cases h₇ : i' + 2 ≤ i + j
  · obtain ⟨D, hD⟩ := third (k := i') (l := i + j - i') (by omega)
    exact ⟨D, hD.isProper (by omega) (by omega),
      nested hN hD h (by omega) (by omega) (by omega) h₂,
      (nested hN' hD le_rfl (by omega) (by omega) (by omega) h₂').symm⟩
  by_cases h₈ : i + j + 2 ≤ i' + j'
  · obtain ⟨D, hD⟩ := third (k := i + j) (l := i' + j' - (i + j)) (by omega)
    exact ⟨D, hD.isProper (by omega) (by omega), disj hN hD le_rfl h₁ (by omega),
      (nested hN' hD (by omega) (by omega) (by omega) (by omega) h₂').symm⟩
  by_cases h₉ : i' + j' < i + a.card
  · obtain ⟨D, hD⟩ := third (k := i) (l := i' + j' - i) (by omega)
    exact ⟨D, hD.isProper (by omega) (by omega),
      (nested hD hN le_rfl (by omega) h₁ (by omega) (by omega)).symm,
      nested hD hN' h (by omega) h₁' (by omega) (by omega)⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : i' = 1 := by omega
  obtain rfl : j = 2 := by omega
  obtain rfl : j' = 2 := by omega
  have ha : a.card = 3 := by omega
  have hs := hN.size_add
  have hs' := hN'.size_add
  have h1 := hN'.isProper le_rfl h₂'
  obtain ⟨b, r, N₁, hd, e, hl, hi⟩ := id hN
  obtain ⟨b', r', N₁', hd', e', hl', hi'⟩ := id hN'
  by_cases h0 : size N = 0
  · have h0' : size N' = 0 := by omega
    obtain ⟨K, K', hK, hK', hA⟩ := hd.exists_isAMove hd' ha (Finset.card_eq_zero.1 hl) hi hl' hi'
    exact ⟨N', h1, .inr ⟨h0, h0', .inr ⟨K, K', e.trans hK, e'.trans hK', .inl hA⟩⟩,
      (IsSame.refl N').isLinked⟩
  · obtain ⟨W, hW, hn⟩ := exists_piece_of_size_ne_zero (size_eq_of_isSame e ▸ h0)
    have hφ := hd.isLowerChart.isPieceChart
    have hU : IsCutComponent I M.curves W ∧ W ≠ φ '' openHoledDisc R a := by
      rcases (hd.isRoundCut.isCutComponent_iff hφ).1 (hd.curves ▸ hW) with hW | rfl | rfl
      · exact hW
      · exact absurd (hd.isRoundCut.isOfType_inner hφ) (hn _ (by omega))
      · have := hd.isRoundCut.card_add_card
        exact absurd (hd.isRoundCut.isOfType_outer hφ) (hn _ (by omega))
    obtain ⟨R₂, a₂, φ₂, hφ₂, rfl, ha₂⟩ := exists_isLowerChart_of_forall hU.1 hn
    obtain ⟨D, hD⟩ := hφ₂.exists_hasCutAt (i := 0) (j := 2) (by omega)
    obtain ⟨K, hK, hK', h₃, h₄⟩ := hN.exists_of_ne hD hU.2.symm
    obtain ⟨K', hL, hL', h₅, h₆⟩ := hN'.exists_of_ne hD hU.2.symm
    exact ⟨D, hD.isProper le_rfl ha₂, .inl ⟨K, ⟨hK, h₃ le_rfl ha₂⟩, hK', h₄ le_rfl h₂⟩,
      .inl ⟨K', ⟨hL', h₆ le_rfl h₂'⟩, hL, h₅ le_rfl ha₂⟩⟩

/-- **Two proper steps are linked**, through a third one if their cuts cross. -/
theorem IsProper.exists_isLinked (hN : IsProper Refines size N M)
    (hN' : IsProper Refines size N' M) :
    ∃ D, IsProper Refines size D M ∧ IsLinked N D ∧ IsLinked D N' := by
  obtain ⟨R, a, φ, i, j, h, h₁, h₂⟩ := hN.exists_hasCutAt
  obtain ⟨R', a', φ', i', j', h', h₁', h₂'⟩ := hN'.exists_hasCutAt
  by_cases hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a'
  · obtain ⟨k, l, h''⟩ := h'.exists_hasCutAt h.isLowerChart hU.symm
    have hs := h''.size_add
    have hle := h''.add_le
    have := hN'.2
    obtain hik | hik := le_total i k
    · exact h.exists_isLinked_of_le h'' h₁ h₂ (by omega) (by omega) hik
    · obtain ⟨D, hD, hD₁, hD₂⟩ := h''.exists_isLinked_of_le h (by omega) (by omega) h₁ h₂ hik
      exact ⟨D, hD, hD₂.symm, hD₁.symm⟩
  · obtain ⟨K, hK, hK', h₃, h₄⟩ := h.exists_of_ne h' hU
    exact ⟨N', hN', .inl ⟨K, ⟨hK, h₃ h₁' h₂'⟩, hK', h₄ h₁ h₂⟩, (IsSame.refl N').isLinked⟩

/-- **A way round a step which is not proper**: another step and a common refinement. -/
theorem Refines.exists_detour (h : Refines N M) (h0 : size N ≠ 0) (hlt : ¬ size N < size M) :
    ∃ M' L, Refines M' M ∧ Refines L M' ∧ IsProper Refines size L N ∧
      (size M' < size M ∨ size L = 0 ∧ size M' = 0 ∧ size M = 0) := by
  by_cases hM : size M = 0
  · obtain ⟨R, a, φ, i, j, hN⟩ | ⟨U, N₁, e, hU, h'⟩ := h.exists_cut
    · obtain ⟨n, hn, hT⟩ := size_eq_zero_iff.1 hM _ hN.isLowerChart.isPieceChart.2.2.1
      have ha := (hN.isLowerChart.isOfType.type_unique hT).2.2
      have hs := hN.size_add
      have hle := hN.add_le
      obtain rfl : j = 0 := by omega
      obtain ⟨M', hM'⟩ := hN.isLowerChart.exists_hasCutAt (i := i - 1) (j := 1) (by omega)
      have hs' := hM'.size_add
      obtain ⟨L, hL, hL', -, h₂⟩ := hM'.exists_nested hN (by omega) (by omega)
      have := h₂ one_pos (by omega)
      exact ⟨M', L, hM'.refines, hL, ⟨hL', this⟩, .inr ⟨by omega, by omega, hM⟩⟩
    · exact absurd ((size_eq_of_isSame e).trans (h'.size_eq hU) |>.trans hM) h0
  obtain ⟨R', a', φ', hφ', ha'⟩ := exists_isLowerChart_of_size_ne_zero hM
  obtain ⟨M', hM'⟩ := hφ'.exists_hasCutAt (i := 0) (j := 2) (by omega)
  have hp := hM'.isProper le_rfl ha'
  obtain ⟨R, a, φ, i, j, hN⟩ | ⟨U, N₁, e, hU, h'⟩ := h.exists_cut
  · by_cases hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a'
    · obtain ⟨i', j', hN'⟩ := hN.exists_hasCutAt hφ' hU
      have hs := hN'.size_add
      have hle := hN'.add_le
      by_cases hj : 2 ≤ j'
      · obtain rfl : i' = 0 := by omega
        obtain ⟨L, hL, hL', h₁, -⟩ := hN'.exists_nested hM' le_rfl (by omega)
        exact ⟨M', L, hp.1, hL', ⟨hL, h₁ le_rfl (by omega)⟩, .inl hp.2⟩
      by_cases hi : 2 ≤ i'
      · obtain ⟨L, hL, hL', -, h₁⟩ := hM'.exists_disjoint hN' hi
        exact ⟨M', L, hp.1, hL, ⟨hL', h₁ le_rfl⟩, .inl hp.2⟩
      · obtain ⟨L, hL, hL', -, h₁⟩ := hM'.exists_nested hN' (Nat.zero_le _) (by omega)
        exact ⟨M', L, hp.1, hL, ⟨hL', h₁ (by omega) (by omega)⟩, .inl hp.2⟩
    · obtain ⟨L, hL, hL', h₁, -⟩ := hN.exists_of_ne hM' hU
      exact ⟨M', L, hp.1, hL', ⟨hL, h₁ le_rfl ha'⟩, .inl hp.2⟩
  · obtain ⟨b, r, M₁, hd, e', -, hi⟩ := hM'
    have hne : φ' '' openHoledDisc R' a' ≠ U := fun e =>
      absurd ((e ▸ hφ'.isOfType).type_unique hU).2.2 (by omega)
    obtain ⟨L, hL, hL'⟩ := hd.exists_common_of_sphere h' hne hU
    have := hd.isRoundCut.card_add_card
    exact ⟨M', L, hp.1, (Refines.of_isFMove hL').congr (.refl L) e',
      ⟨hL.refines.congr (.refl L) e, size_eq_of_isSame e ▸ hL.size_lt hi.ge (by omega)⟩, .inl hp.2⟩

variable (X) in
/-- **Subdivisions of markings** fulfil the conditions of the abstract induction. -/
theorem isRefinement : IsRefinement (Refines (X := X)) IsExchange size where
  exists_proper M hM := by
    obtain ⟨R, a, φ, hφ, ha⟩ := exists_isLowerChart_of_size_ne_zero hM
    obtain ⟨N, hN⟩ := hφ.exists_hasCutAt (i := 0) (j := 2) (by omega)
    exact ⟨N, hN.isProper le_rfl ha⟩
  proper M N N' hN hN' := by
    obtain ⟨D, hD, h₁, h₂⟩ := hN.exists_isLinked hN'
    exact (ReflTransGen.single ⟨hD, h₁⟩).tail ⟨hN', h₂⟩
  improper M N h := by
    by_cases hN0 : size N = 0
    · exact .inl hN0
    by_cases hlt : size N < size M
    · exact .inr (.inl hlt)
    exact .inr (.inr (h.exists_detour hN0 hlt))

end FurtherTheorems.MaximalMarkings
