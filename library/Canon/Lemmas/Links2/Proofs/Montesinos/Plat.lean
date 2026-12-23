import Canon.Bridge.Proofs.Montesinos.Small.Phase
import Canon.Lemmas.Links2.Proofs.Braid.StrandCable
import Canon.Lemmas.Links2.Proofs.Montesinos.RationalWord
import Canon.Lemmas.Links2.Proofs.SlicedTangle.RowMoves
import Canon.Lemmas.Links2.Proofs.SlicedTangle.RowSlices
import Canon.Published2.Plat

/-!
# Half plats and the Hilden subgroup on four strands

The proofs put braids of four strands on two minima, `Canon.UnorientedWord.platOf`, and collect the
braids that change no such tangle in `Canon.UnorientedWord.platStabiliser`. Officially the braids of
`2n` strands are put on `n` minima, `Plat.halfPlat`, and the braids that do not change the row of
minima form the Hilden subgroup, `Plat.hildenSubgroup`. For `n = 2` both are the same.

The proofs compare tangles by `Canon.UnorientedWord.Same`, which also joins the words of one
picture. So a braid of `platStabiliser` is seen to lie in the Hilden subgroup by an invariant: the
determinant of the closed tangle shows that its slope is zero.

## Main results

* `Published2.Links.Plat.wordSlices_halfPlat`: braids on two minima.
* `Published2.Links.Plat.map_hildenSubgroup`: the braids that do not change two minima.
-/

namespace Published2.Links.Plat

open Canon Canon.UnorientedWord

section HalfPlat

open UnorientedLifts

/-- The slices of the rows of a braid word on four strands are its crossings. -/
private theorem wordSlices_braidRows (w : BraidWord 4) :
    wordSlices (Plat.braidRows (N := 4) w) = letters w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [show Plat.braidRows (N := 4) (x :: w) = [Diagram.Sliced.pad x.1 (2 - x.1)
      [if x.2 then .crossPos else .crossNeg]] ++ Plat.braidRows (N := 4) w from rfl,
      wordSlices_append, ih, wordSlices_singleton, rowSlices_pad]
    cases h : x.2 <;>
      simp [letters, h, rowSlices, pieceSlices, UnorientedSlice.whisker, Diagram.simpleEnds]

/-- **Braids on two minima are half plats.** For every braid word on four strands the word of slices
that draws it on two minima for the proofs consists of the slices of its official half plat. -/
theorem wordSlices_halfPlat (w : BraidWord 4) :
    wordSlices (Plat.halfPlat (n := 2) w).1 = platOf w := by
  change wordSlices (Plat.braidRows (N := 4) w ++ _) = _
  rw [wordSlices_append, wordSlices_braidRows]
  rfl

end HalfPlat

section Generators

open RowIsotopy Diagram Diagram.Sliced

private theorem split : Same 0 4 [[.min, .min]] [[.min, .id, .id], [.min]] ∧
    Same 0 4 [[.min, .min]] [[.id, .id, .min], [.min]] :=
  ⟨Same.of_regular (regularEq_split 0 0 [.min] [.min]),
    Same.of_regular (regularEq_split' 0 0 [.min] [.min])⟩

private theorem slideMin' (o : Bool) :
    Same 1 3 [[cross o, .id], [.id, cross o], [.min, .id]] [[.id, .min]] :=
  .trans (w' := [[cross o, .id], [cross (!o), .id], [.id, .min]])
    (Same.inside (by simpa using (Same.turnMin (!o)).symm :
      Same 1 3 [[.id, cross o], [.min, .id]] [[cross (!o), .id], [.id, .min]])
      [[cross o, .id]] [] 0 0)
    ((Same.second o).inside [] [[.id, .min]] 0 1)

/-- Either minimum may be turned over. -/
private theorem kink : Same 0 4 [[.crossPos, .id, .id], [.min, .min]] [[.min, .min]] ∧
    Same 0 4 [[.id, .id, .crossPos], [.min, .min]] [[.min, .min]] := by
  constructor
  · refine .trans (w' := [[.crossPos, .id, .id], [.min, .id, .id], [.min]])
      (split.1.inside [[.crossPos, .id, .id]] [] 0 0) ?_
    exact .trans ((Same.curlMin true).inside [] [[.min]] 0 2) split.1.symm
  · refine .trans (w' := [[.id, .id, .crossPos], [.id, .id, .min], [.min]])
      (split.2.inside [[.id, .id, .crossPos]] [] 0 0) ?_
    exact .trans ((Same.curlMin true).inside [] [[.min]] 2 0) split.2.symm

/-- A minimum passes in front of the other one. -/
private theorem exchange : Same 0 4 [[.id, .crossPos, .id], [.crossPos, .id, .id],
    [.id, .id, .crossPos], [.id, .crossPos, .id], [.min, .min]] [[.min, .min]] := by
  refine .trans (w' := [[.id, .crossPos, .id], [.crossPos, .id, .id], [.id, .id, .crossPos],
    [.id, .crossPos, .id], [.min, .id, .id], [.min]]) (split.1.inside [[.id, .crossPos, .id],
    [.crossPos, .id, .id], [.id, .id, .crossPos], [.id, .crossPos, .id]] [] 0 0) ?_
  refine .trans (w' := [[.id, .crossPos, .id], [.id, .id, .crossPos], [.crossPos, .id, .id],
    [.id, .crossPos, .id], [.min, .id, .id], [.min]])
    ((Same.exchange [.crossPos] [.crossPos]).inside
      [[.id, .crossPos, .id]] [[.id, .crossPos, .id], [.min, .id, .id], [.min]] 0 0) ?_
  refine .trans (w' := [[.id, .crossPos, .id], [.id, .id, .crossPos], [.id, .min, .id], [.min]])
    ((slideMin' true).inside [[.id, .crossPos, .id], [.id, .id, .crossPos]] [[.min]] 0 1) ?_
  exact .trans ((slideMin' true).inside [] [[.min]] 1 0) split.2.symm

/-- A leg of the first minimum turns once around the second one. -/
private theorem turn : Same 0 4 [[.id, .crossPos, .id], [.id, .id, .crossPos],
    [.id, .id, .crossPos], [.id, .crossPos, .id], [.min, .min]] [[.min, .min]] := by
  refine .trans (w' := [[.id, .crossPos, .id], [.id, .id, .crossPos], [.id, .id, .crossPos],
    [.id, .crossPos, .id], [.id, .id, .min], [.min]]) (split.2.inside [[.id, .crossPos, .id],
    [.id, .id, .crossPos], [.id, .id, .crossPos], [.id, .crossPos, .id]] [] 0 0) ?_
  refine .trans (w' := [[.id, .crossPos, .id], [.id, .id, .crossPos], [.id, .min, .id], [.min]])
    ((Same.slideMin true).inside [[.id, .crossPos, .id], [.id, .id, .crossPos]] [[.min]] 1 0) ?_
  exact .trans ((slideMin' true).inside [] [[.min]] 1 0) split.2.symm

end Generators

section Slope

open UnorientedVirtualTangleDiagram

/-- When two isotopic words draw the codes of tangles, the numerator closures of the codes are
Reidemeister equivalent. -/
theorem reidemeisterEquiv_of_same {T T' : UnorientedVirtualTangleDiagram 4}
    {A A' : List UnorientedSlice} (hA : DrawsTangle T A) (hA' : DrawsTangle T' A')
    (h : Same 4 A A') : T.numeratorClosure.ReidemeisterEquiv T'.numeratorClosure := by
  obtain ⟨w, hw⟩ := exists_lift (isPath_closeWord hA.1)
  obtain ⟨L, hL⟩ := LinkDiagram.IsPlanar.exists_represents (SlicedTangle.isPlanar_linkDiagram w)
  obtain ⟨w', L', hw', hL', hiso⟩ := (h.closeWord.draws L).1 ⟨w, L, hw, hL, fun _ => false, by
    rw [Link.reverseComponents_false]
    exact Link.isIsotopic_refl _⟩
  have key {T : UnorientedVirtualTangleDiagram 4} {D : LinkDiagram} {L : Link}
      (hi : T.numeratorClosure.IsIso D.toUnorientedDiagram) (hL : D.Represents L) :
      T.numeratorClosure.Represents L :=
    ⟨D, hi.symm, fun _ => false, by rwa [Link.reverseComponents_false]⟩
  exact (key (hA.isIso_linkDiagram w hw) hL).reidemeisterEquiv
    (key (hA'.isIso_linkDiagram w' hw') hL') hiso

/-- A rational tangle that is isotopic to two minima side by side has the slope zero. -/
theorem eq_zero_of_isRational {q p : ℤ} {A : List UnorientedSlice} (h : IsRational (q, p) A)
    (h₀ : Same 4 A (platOf [])) : p = 0 := by
  obtain ⟨a, ha⟩ := TangleWord.exists_hasValue p q
  obtain ⟨B, hB, hr⟩ := exists_drawsTangle_rationalTangleAux true a
  have hf := TangleWord.fraction_eq_or (TangleWord.isCoprime_of_isRational h) ha
  have hr' : IsRational (q, p) B := by
    rcases hf with e | e <;> rw [e] at hr
    · exact hr
    · simpa using hr.neg
  have hB₀ := (same_addWord_right_zero hB.1).trans ((hr'.same h).trans h₀)
  have := RowBracket.natAbs_eq_of_related (RowBracket.related_of_reidemeisterEquiv (ls := [a])
    (ls' := []) (reidemeisterEquiv_of_same (hB.addWord drawsTangle_zero) drawsTangle_zero hB₀))
  rcases hf with e | e <;> simpa [RowBracket.rowFraction, e, eq_comm] using this

end Slope

open BraidGroup

/-- **The braids that do not change two minima form the Hilden subgroup.** The official Hilden
subgroup on four strands is the subgroup `Canon.UnorientedWord.platStabiliser` of the proofs, under
the isomorphism of the two braid groups that keeps the Artin generators. -/
theorem map_hildenSubgroup :
    (Plat.hildenSubgroup 2).map (Bridge.Braid.groupEquiv 4).toMonoidHom = platStabiliser := by
  set K : Subgroup (BraidGroup 4) :=
    (Plat.hildenSubgroup 2).map (Bridge.Braid.groupEquiv 4).toMonoidHom
  have hle : K ≤ platStabiliser := by
    rintro _ ⟨_, ⟨w, rfl, h⟩, rfl⟩
    have h' := UnorientedLifts.liftsFrom_of_isIsotopic h
    rw [wordSlices_halfPlat, wordSlices_halfPlat] at h'
    exact (StrandCable.groupEquiv_mk (N := 4) w).symm ▸ ofWord_mem_platStabiliser
      (same_of_lifts (isPath_platOf _) (isPath_platOf _) (UnorientedLifts.lifts_iff.2 h'.1)
        (UnorientedLifts.lifts_iff.2 h'.2))
  have hmem {w : BraidWord 4}
      (h : RowIsotopy.Same 0 4 (Plat.halfPlat (n := 2) w).1 [[.min, .min]]) : ofWord w ∈ K :=
    ⟨_, ⟨w, rfl, h.2.2⟩, StrandCable.groupEquiv_mk (N := 4) w⟩
  have h₀ : σ 0 ∈ K := by simpa [ofWord] using hmem (w := [(0, true)]) kink.1
  have h₂ : σ 2 ∈ K := by simpa [ofWord] using hmem (w := [(2, true)]) kink.2
  have h₃ : σ 1 * σ 0 * σ 2 * σ 1 ∈ K := by
    simpa [ofWord, mul_assoc] using
      hmem (w := [(1, true), (0, true), (2, true), (1, true)]) exchange
  have h₄ : σ 1 * σ 2 * σ 2 * σ 1 ∈ K := by
    simpa [ofWord, mul_assoc] using hmem (w := [(1, true), (2, true), (2, true), (1, true)]) turn
  have htop : Subgroup.closure ({σ 0, σ 1, σ 2} : Set (BraidGroup 4)) = ⊤ := by
    rw [← show Subgroup.closure (Set.range (σ : Fin (4 - 1) → BraidGroup 4)) = ⊤ from
      PresentedGroup.closure_range_of _]
    congr 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have e₁ : (σ 0 * σ 1 * σ 0 : BraidGroup 4) = σ 1 * σ 0 * σ 1 := σ_braid rfl
  have e₂ : (σ 1 * σ 2 * σ 1 : BraidGroup 4) = σ 2 * σ 1 * σ 2 := σ_braid rfl
  have e₃ : (σ 0 * σ 2 : BraidGroup 4) = σ 2 * σ 0 := σ_comm (by decide)
  obtain ⟨L, hL, hLK, hx, -⟩ := PlatStabiliser.exists_normal_le e₁ e₂ e₃ htop h₀ h₂ h₃ h₄
  refine le_antisymm hle fun x hxs => ?_
  -- up to the normal subgroup the braid is a word in the first two generators
  obtain ⟨v, hv⟩ : ∃ v, (braidHom v)⁻¹ * x ∈ L := by
    let R := ((QuotientGroup.mk' L).comp braidHom).range.comap (QuotientGroup.mk' L)
    have hR : ⊤ ≤ R := by
      rw [← htop, Subgroup.closure_le]
      rintro _ (rfl | rfl | rfl)
      · exact ⟨.of 0, by simp [braidHom]⟩
      · exact ⟨.of 1, by simp [braidHom]⟩
      · refine ⟨.of 0, QuotientGroup.eq.2 ?_⟩
        simpa [braidHom, mul_assoc] using hL.conj_mem _ (inv_mem hx) (σ 0)⁻¹
    obtain ⟨v, hv⟩ := hR (Subgroup.mem_top x)
    exact ⟨v, QuotientGroup.eq.1 hv⟩
  obtain ⟨u, hu⟩ := ofWord_surjective (braidHom v)
  have hvs : braidHom v ∈ platStabiliser := by
    simpa using mul_mem hxs (inv_mem (hle (hLK hv)))
  have hsame : Same 4 (platOf u) (platOf []) := hvs u [] (hu.trans (one_mul _).symm)
  have hp := eq_zero_of_isRational (q := (column (matrixHom v)).1) (p := (column (matrixHom v)).2)
    ⟨v, u, hu, .refl _ _, .inl rfl⟩ hsame
  have hvK : braidHom v ∈ K := PlatStabiliser.lift_mem_of_apply_eq_zero (φ := matrixHom) e₁ e₂ e₃
    htop h₀ h₂ h₃ h₄ (by simp [matrixHom, ModularGroup.coe_T]) (by simp [matrixHom, lowerShear]) hp
  simpa using mul_mem hvK (hLK hv)

end Published2.Links.Plat
