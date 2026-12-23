/-
All maximal markings of a surface are joined.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Componentwise
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.PieceCount
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Removal
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.SameCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Sides
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Stable
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.SurfaceType
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Torus
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# All maximal markings are joined

A cut between two pieces, one of them a disc or an annulus, may be removed.  When no such cut is
left in a connected surface, the pieces are pairs of pants, or there is only one.  The type of the
surface decides which: the numbers of pieces and cuts follow from it.

## Main result

* `FurtherTheorems.MaximalMarkings.isJoined`
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M N : Marking X} {U : Set S} {g n : ℕ}

/-- A marking is reduced when each disc or annulus among its pieces lies on both sides of the cuts
which it touches. -/
def IsReduced (M : Marking X) : Prop :=
  ∀ c ∈ M.curves, ∀ U V, IsCutComponent I M.curves U → IsCutComponent I M.curves V →
    c ⊆ closure U → c ⊆ closure V → ∀ k ≤ 1,
      HasHoles X M.curves (M.points ∪ X.markedPoints) U k → V = U

/-- **Reduction.**  Every maximal marking is joined to a reduced one. -/
theorem exists_isReduced (hM : IsMaximal M) : ∃ N, IsMaximal N ∧ IsReduced N ∧ IsJoined M N := by
  induction h : M.curves.ncard using Nat.strong_induction_on generalizing M with
  | _ k ih =>
    by_cases hr : IsReduced M
    · exact ⟨M, hM, hr, isMoveRelation_isJoined.isotopy hM (Setoid.refl M)⟩
    simp only [IsReduced, not_forall] at hr
    obtain ⟨c, hc, U, V, hU, hV, hcU, hcV, k, hk, hUk, hVU⟩ := hr
    obtain ⟨x, -, hx⟩ := (M.existsUnique_point c hc).exists
    obtain ⟨L, hL, hLc, -, hML⟩ :=
      exists_removal hM hc hU hV (Ne.symm hVU) ⟨x, hx, hcU hx⟩ ⟨x, hx, hcV hx⟩ hk hUk
    obtain ⟨N, hN, hNr, hLN⟩ := ih _ (h ▸ hLc ▸ ncard_sdiff_singleton_lt_of_mem hc M.finite_curves)
      hL rfl
    exact ⟨N, hN, hNr, isMoveRelation_isJoined.trans hML hLN⟩

omit [FiniteDimensional ℝ E] in
/-- The pieces of a reduced marking of a connected surface are pairs of pants, or there is only
one piece. -/
theorem IsReduced.pieces [PreconnectedSpace S] (hr : IsReduced M) (hM : IsMaximal M) :
    (∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 3) ∨
      ∃ U : Set S, ∃ k ≤ 2, IsOfType U 0 0 k ∧ ∀ V, IsCutComponent I M.curves V ↔ V = U := by
  refine or_iff_not_imp_left.2 fun h3 => ?_
  simp only [not_forall] at h3
  obtain ⟨U, hU, hU3⟩ := h3
  have hC := isCutSystem M
  have hsingle : ∀ k ≤ 2, IsOfType U 0 0 k → (∀ c ∈ M.curves, ∀ V, IsCutComponent I M.curves V →
      c ⊆ closure U → c ⊆ closure V → V = U) → ∃ U : Set S, ∃ k ≤ 2, IsOfType U 0 0 k ∧
        ∀ V, IsCutComponent I M.curves V ↔ V = U := fun k hk hUk h =>
    ⟨U, k, hk, hUk, fun V => ⟨fun hV => hC.eq_of_sides X hU h hV, fun e => e ▸ hU⟩⟩
  obtain ⟨R, a, G, D, φ, ha, ⟨h1, h2, v, hv, hv', -⟩, hφ, rfl, -⟩ | ⟨hU0, -⟩ := hM U hU
  · have ht := FurtherTheory.Marking.isOfType_image ((norm_nonneg v).trans_lt hv)
      (fun z hz => (h1 z hz).2) h2 hφ
    have ha1 : a.card ≤ 1 := by
      by_contra h
      exact hU3 (by rwa [show a.card = 2 by omega] at ht)
    exact hsingle _ (by omega) ht fun c hc V hV hcU hcV => hr c hc _ V hU hV hcU hcV
      _ ha1 ⟨R, a, φ, half_lt_of_vertex hv hv', h1, h2, rfl, hφ, rfl⟩
  · have := hU0.compactSpace
    have hcl : closure U = U := (isCompact_iff_compactSpace.2 this).isClosed.closure_eq
    refine hsingle 0 (by omega) hU0 fun c hc V hV hcU => ?_
    obtain ⟨x, -, hx⟩ := (hC.existsUnique_point c hc).exists
    exact absurd hx ((mem_region.1 (subset_region hU (hcl.le (hcU hx)))).2 c hc)

omit [FiniteDimensional ℝ E] in
/-- The numbers of cuts and of boundary circles of the pieces. -/
theorem IsReduced.count [ConnectedSpace S] (hr : IsReduced M) (hM : IsMaximal M)
    (hS : IsOfType S g n 0) :
    2 < 2 * g + n ∧ (∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 3) ∨
      2 * g + n ≤ 2 ∧ M.curves.ncard = g ∧
        ∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 (2 * g + n) := by
  obtain ⟨J, hJ, U, h, k, hUi, hUc, hUt, hk, hh⟩ := (isCutSystem M).exists_pieces X hS
  rcases hr.pieces hM with h3 | ⟨V, m, hm, hVt, hV⟩
  · refine .inl ⟨?_, h3⟩
    have ht : ∀ j, h j = 0 ∧ k j = 3 := fun j => by
      obtain ⟨e, -, e'⟩ := (hUt j).type_unique (h3 _ ((hUc _).2 ⟨j, rfl⟩))
      exact ⟨e, e'⟩
    obtain ⟨x, hx⟩ := (I.dense_interior (M := S)).nonempty
    simp only [ht, Finset.sum_const, Finset.card_univ, Nat.cast_zero, sub_zero, smul_eq_mul,
      nsmul_eq_mul, mul_one] at hk hh
    by_contra hgn
    have hJ0 : Fintype.card J = 0 := by omega
    have hC0 : M.curves = ∅ := (ncard_eq_zero M.finite_curves).1 (by omega)
    obtain ⟨j, -⟩ := (hUc _).1 ⟨x, by
      rwa [hC0, sUnion_empty, union_empty, ModelWithCorners.compl_boundary], rfl⟩
    exact (Fintype.card_eq_zero_iff.1 hJ0).false j
  · obtain ⟨j, hj⟩ := (hUc V).1 ((hV V).2 rfl)
    have hone : ∀ i, i = j := fun i => hUi (((hV _).1 ((hUc _).2 ⟨i, rfl⟩)).trans hj.symm)
    rw [Fintype.sum_eq_single j fun i hi => absurd (hone i) hi] at hk hh
    obtain ⟨h0, -, hkm⟩ := (hUt j).type_unique (hj ▸ hVt)
    rw [h0] at hh
    refine .inr ⟨by omega, by omega, fun W hW => ?_⟩
    obtain rfl := (hV W).1 hW
    rwa [show 2 * g + n = m by omega]

/-- All maximal markings of a connected surface are joined. -/
theorem isJoined_of_connectedSpace [ConnectedSpace S] (hM : IsMaximal M) (hN : IsMaximal N) :
    IsJoined M N := by
  have := X.compactSpace
  obtain ⟨g, n, hS⟩ := exists_isOfType_of_compactSpace X.orientation X.finrank_eq_two
  obtain ⟨M', hM', hMr, hMM⟩ := exists_isReduced hM
  obtain ⟨N', hN', hNr, hNN⟩ := exists_isReduced hN
  refine isMoveRelation_isJoined.trans hMM (isMoveRelation_isJoined.trans ?_
    (isMoveRelation_isJoined.symm hNN))
  rcases hMr.count hM' hS with ⟨h, hMp⟩ | ⟨h, hMc, hMp⟩ <;>
    rcases hNr.count hN' hS with ⟨h', hNp⟩ | ⟨h', hNc, hNp⟩
  · exact isJoined_of_isPants hS hM' hN' hMp hNp
  · omega
  · omega
  · obtain rfl | ⟨rfl, rfl⟩ : g = 0 ∨ g = 1 ∧ n = 0 := by omega
    · exact isJoined_of_curves hM' hN' (((ncard_eq_zero M'.finite_curves).1 hMc).trans
        ((ncard_eq_zero N'.finite_curves).1 hNc).symm)
    · obtain ⟨c, hc⟩ := ncard_eq_one.1 hMc
      obtain ⟨d, hd⟩ := ncard_eq_one.1 hNc
      exact isJoined_of_torus hS hM' hN' hc hd hMp hNp

/-- **All maximal markings are joined.** -/
theorem isJoined (hM : IsMaximal M) (hN : IsMaximal N) : IsJoined M N := by
  refine isJoined_of_components (fun K hK hKc R R' hR hR' => ?_) hM hN
  have := isConnected_iff_connectedSpace.1 hKc
  exact isJoined_of_connectedSpace hR hR'

end FurtherTheorems.MaximalMarkings
