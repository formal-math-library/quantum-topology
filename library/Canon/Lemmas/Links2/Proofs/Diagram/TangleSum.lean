/-
Sums of tangle diagrams with four ends in the two parts of the library, for all summands.
-/
import Canon.Bridge.Proofs.Diagram.TangleSumCode
import Canon.Lemmas.Diagram.TangleSumCycle

/-!
# Sums of tangle diagrams with four ends

The proofs add codes of tangle diagrams with four ends by
`Canon.UnorientedVirtualTangleDiagram.sum`; the official sum is `Diagram.tangleSum`.  Read as an
unoriented code, the official sum is the sum of the codes of its summands, for all summands.

Both sums join two pairs of ends.  An arc of the left summand between its right ends and an arc of
the right summand between its left ends form a component without crossings, and both sums count it.

## Main results

* `sum_eq_cutPairs`: the edges and free circles of a sum of unoriented codes, by cutting out the
  pairs that are joined.
* `isIso_sum_tangleSum`: the two sums agree.
-/

namespace Published2.Links.TangleSum

open Sum Diagram Canon.UnorientedVirtualTangleDiagram
open TangleB.PD (boundaryEquiv)

variable (U V : Canon.UnorientedVirtualTangleDiagram 4)

/-- The places of a sum of codes, among those of the summands. -/
def place (x : (U.sum V).Place) : U.Place ⊕ V.Place :=
  (juxtaposeEquiv U.numCrossings V.numCrossings 4 4).symm
    (Sum.map id sumOrder.symm (keepEnds (b := 6) _ (keepEnds (b := 4) _ x)))

/-- The pairs of ends that a sum of codes joins. -/
abbrev joins : List ((U.Place ⊕ V.Place) × (U.Place ⊕ V.Place)) :=
  [(inl (inr 2), inr (inr 3)), (inl (inr 1), inr (inr 0))]

/-- The edges and free circles of a sum of codes, by cutting out the pairs of ends that are
joined. -/
theorem sum_eq_cutPairs :
    (∀ x, cutPairs (Sum.map U.edge V.edge) (joins U V) (place U V x) =
      place U V ((U.sum V).edge x)) ∧
    (U.sum V).numFreeCircles = U.numFreeCircles + V.numFreeCircles +
      cutCount (Sum.map U.edge V.edge) (joins U V) := by
  set P := (U.juxtapose V).renumberEnds sumOrder with hP
  set J := P.joinLastEnds (b := 6) with hJ
  let ψ : U.Place ⊕ V.Place → P.Place :=
    fun z => Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z)
  have hψ : Function.Injective ψ := fun y z h => (juxtaposeEquiv _ _ 4 4).injective
    ((Sum.map_injective.2 ⟨Function.injective_id, sumOrder.injective⟩) h)
  have hplace : ∀ x, ψ (place U V x) = keepEnds (b := 6) _ (keepEnds (b := 4) _ x) := by
    intro x
    show Sum.map id sumOrder ((juxtaposeEquiv _ _ 4 4) ((juxtaposeEquiv _ _ 4 4).symm _)) = _
    rw [Equiv.apply_symm_apply, Sum.map_map]
    simp
    rfl
  have hedge : ∀ z, P.edge (ψ z) = ψ (Sum.map U.edge V.edge z) := by
    intro z
    show Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 (Sum.map U.edge V.edge
      ((juxtaposeEquiv _ _ 4 4).symm (Sum.map id sumOrder.symm
        (Sum.map id sumOrder (juxtaposeEquiv _ _ 4 4 z)))))) = _
    rw [Sum.map_map]
    simp
    rfl
  obtain ⟨hc, hk⟩ := cutPairs_semiconj hψ (joins U V) hedge
  have hjoins : (joins U V).map (Prod.map ψ ψ) = [(inr 6, inr 7), (inr 4, inr 5)] := rfl
  rw [hjoins] at hc hk
  have hJedge : ∀ y, detach P.edge (inr 6) (inr 7) (keepEnds (b := 6) _ y) =
      keepEnds (b := 6) _ (J.edge y) := fun y =>
    (keepEnds_edge_joinLastEnds_eq_detach (b := 6) P y).symm
  have hkeep : ∀ {b : ℕ}, Function.Injective
      (keepEnds (b := b) (U.numCrossings + V.numCrossings)) := by
    rintro b (y | i) (z | j) h
    · exact congrArg inl (Sum.inl_injective h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg inr (Fin.castAdd_injective _ _ (Sum.inr_injective h))
  have hsum : ∀ x, detach (detach P.edge (inr 6) (inr 7)) (inr 4) (inr 5)
      (keepEnds (b := 6) _ (keepEnds (b := 4) _ x)) =
      keepEnds (b := 6) _ (keepEnds (b := 4) _ ((U.sum V).edge x)) := fun x =>
    (detach_semiconj (hkeep (b := 6)) hJedge (inr 4) (inr 5) (keepEnds (b := 4) _ x)).trans
      (congrArg _ (keepEnds_edge_joinLastEnds_eq_detach (b := 4) J x).symm)
  refine ⟨fun x => hψ ?_, ?_⟩
  · rw [← hc, hplace, hplace]
    exact hsum x
  · rw [← hk]
    show U.numFreeCircles + V.numFreeCircles + (if P.edge (inr 6) = inr 7 then 1 else 0) +
      (if J.edge (inr 4) = inr 5 then 1 else 0) = _
    simp only [cutCount, Nat.add_zero, Nat.add_assoc]
    refine congrArg _ (congrArg _ (congrArg _ (if_congr ?_ rfl rfl)))
    exact (hkeep (b := 6)).eq_iff.symm.trans (Iff.of_eq (congrArg (· = _) (hJedge (inr 4)).symm))

variable {U V} {S T : TangleB.PD 2 2}

/-- The place of a slot of the left summand. -/
theorem place_castAdd (c : Fin U.numCrossings) (s : Fin 4) :
    place U V (inl (Fin.castAdd V.numCrossings c, s)) = inl (inl (c, s)) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  simp [juxtaposeEquiv, keepEnds]
  rfl

/-- The place of a slot of the right summand. -/
theorem place_natAdd (c : Fin V.numCrossings) (s : Fin 4) :
    place U V (inl (Fin.natAdd U.numCrossings c, s)) = inr (inl (c, s)) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  simp [juxtaposeEquiv, keepEnds]
  rfl

/-- A crossing of the left summand, as a crossing of the official sum. -/
theorem sumIncl_castAdd {m n : ℕ} (c : Fin m) (i : ZMod 4) :
    sumIncl m n (inl (Fin.castAdd n c, i)) = inl (inl (c, i)) := by simp [sumIncl]

/-- A crossing of the right summand, as a crossing of the official sum. -/
theorem sumIncl_natAdd {m n : ℕ} (c : Fin n) (i : ZMod 4) :
    sumIncl m n (inl (Fin.natAdd m c, i)) = inr (inl (c, i)) := by simp [sumIncl]

/-- **The two sums of tangle diagrams with four ends agree**: read as an unoriented code, the
official sum of two diagrams is the sum of their codes. -/
theorem isIso_sum_tangleSum (hU : U.IsIso S.toUnoriented) (hV : V.IsIso T.toUnoriented) :
    (U.sum V).IsIso (tangleSum S T).toUnoriented := by
  obtain ⟨hfU, eU, rU, hedgeU⟩ := Canon.UnorientedVirtualTangleDiagram.isIso_iff.1 hU
  obtain ⟨hfV, eV, rV, hedgeV⟩ := Canon.UnorientedVirtualTangleDiagram.isIso_iff.1 hV
  set D := tangleSum S T
  let e : Fin (U.sum V).numCrossings ≃ Fin D.numCrossings :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr eU eV).trans finSumFinEquiv)
  let r : Fin (U.sum V).numCrossings → Bool := Fin.addCases (motive := fun _ => Bool) rU rV
  let gU : U.Place → S.Dart := fun z => S.placeMap (placeEquiv (D' := S.toUnoriented) eU rU z)
  let gV : V.Place → T.Dart := fun z => T.placeMap (placeEquiv (D' := T.toUnoriented) eV rV z)
  have hg : Function.Injective (Sum.map gU gV) := Sum.map_injective.2
    ⟨S.placeMap.injective.comp (placeEquiv (D' := S.toUnoriented) eU rU).injective,
      T.placeMap.injective.comp (placeEquiv (D' := T.toUnoriented) eV rV).injective⟩
  have hgedge : ∀ z, Sum.map S.edge T.edge (Sum.map gU gV z) =
      Sum.map gU gV (Sum.map U.edge V.edge z) := by
    rintro (z | z)
    · exact congrArg inl ((congrArg S.placeMap (hedgeU z)).trans
        (S.placeMap_edge_toUnoriented _)).symm
    · exact congrArg inr ((congrArg T.placeMap (hedgeV z)).trans
        (T.placeMap_edge_toUnoriented _)).symm
  obtain ⟨hc, hk⟩ := cutPairs_semiconj hg (joins U V) hgedge
  have ends : (boundaryEquiv 2 2).symm 0 = endSW ∧ (boundaryEquiv 2 2).symm 1 = endSE ∧
      (boundaryEquiv 2 2).symm 2 = endNE ∧ (boundaryEquiv 2 2).symm 3 = endNW := by decide
  have hjoins : (joins U V).map (Prod.map (Sum.map gU gV) (Sum.map gU gV)) =
      joinPairs S.numCrossings T.numCrossings := by
    show [(inl (inr ((boundaryEquiv 2 2).symm 2)), inr (inr ((boundaryEquiv 2 2).symm 3))),
      (inl (inr ((boundaryEquiv 2 2).symm 1)), inr (inr ((boundaryEquiv 2 2).symm 0)))] = _
    rw [ends.1, ends.2.1, ends.2.2.1, ends.2.2.2]
  rw [hjoins] at hc hk
  obtain ⟨hs, hsl⟩ := sum_eq_cutPairs U V
  obtain ⟨ht, htl⟩ := tangleSum_eq_cutPairs S T
  have hincl : ∀ x, sumIncl S.numCrossings T.numCrossings
      (D.placeMap (placeEquiv (D' := D.toUnoriented) e r x)) =
        Sum.map gU gV (place U V x) := by
    have hslot : ∀ (c : Fin (U.sum V).numCrossings) (s : Fin 4) (c' : Fin D.numCrossings)
        (t : Bool) (u : ZMod 4), e c = c' → r c = t → D.slotShift c' = u →
        D.placeMap (placeEquiv (D' := D.toUnoriented) e r (inl (c, s))) =
          inl (c', (fun v : ZMod 4 => v + u) (s + if t then (2 : Fin 4) else 0)) := by
      rintro c s _ _ _ rfl rfl rfl
      rfl
    rintro (⟨c, s⟩ | i)
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) c
      · have hck : e (Fin.castAdd V.numCrossings k) = Fin.castAdd T.numCrossings (eU k) :=
          (congrArg finSumFinEquiv (congrArg (Sum.map eU eV)
            (finSumFinEquiv_symm_apply_castAdd k))).trans (finSumFinEquiv_apply_left _)
        have hsh : D.slotShift (Fin.castAdd T.numCrossings (eU k)) = S.slotShift (eU k) := by
          show (if (if h : (eU k).val < S.numCrossings then S.oddOver ⟨(eU k).val, h⟩ else _)
            then (0 : ZMod 4) else 1) = _
          rw [dif_pos (show (eU k).val < S.numCrossings from (eU k).isLt)]
          rfl
        refine (congrArg _ (hslot _ s _ _ _ hck
          (Fin.addCases_left (motive := fun _ => Bool) (left := rU) (right := rV) k) hsh)).trans
          (Eq.trans ?_ (congrArg (Sum.map gU gV) (place_castAdd k s)).symm)
        exact sumIncl_castAdd (eU k) _
      · have hck : e (Fin.natAdd U.numCrossings k) = Fin.natAdd S.numCrossings (eV k) :=
          (congrArg finSumFinEquiv (congrArg (Sum.map eU eV)
            (finSumFinEquiv_symm_apply_natAdd k))).trans (finSumFinEquiv_apply_right _)
        have hsh : D.slotShift (Fin.natAdd S.numCrossings (eV k)) = T.slotShift (eV k) := by
          show (if (if h : S.numCrossings + (eV k).val < S.numCrossings then
            S.oddOver ⟨_, h⟩ else T.oddOver ⟨S.numCrossings + (eV k).val - S.numCrossings, _⟩)
              then (0 : ZMod 4) else 1) = _
          rw [dif_neg (by omega)]
          congr 2
          exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left _ _))
        refine (congrArg _ (hslot _ s _ _ _ hck
          (Fin.addCases_right (motive := fun _ => Bool) (left := rU) (right := rV) k) hsh)).trans
          (Eq.trans ?_ (congrArg (Sum.map gU gV) (place_natAdd k s)).symm)
        exact sumIncl_natAdd (eV k) _
    · show sumIncl S.numCrossings T.numCrossings (inr ((boundaryEquiv 2 2).symm i)) = _
      fin_cases i
      · exact (congrArg (fun x => sumIncl S.numCrossings T.numCrossings (inr x)) ends.1).trans
          (congrArg (fun x => inl (inr x)) ends.1.symm)
      · exact (congrArg (fun x => sumIncl S.numCrossings T.numCrossings (inr x)) ends.2.1).trans
          (congrArg (fun x => inr (inr x)) ends.2.1.symm)
      · exact (congrArg (fun x => sumIncl S.numCrossings T.numCrossings (inr x)) ends.2.2.1).trans
          (congrArg (fun x => inr (inr x)) ends.2.2.1.symm)
      · exact (congrArg (fun x => sumIncl S.numCrossings T.numCrossings (inr x)) ends.2.2.2).trans
          (congrArg (fun x => inl (inr x)) ends.2.2.2.symm)
  refine Canon.UnorientedVirtualTangleDiagram.isIso_iff.2 ⟨?_, e, r, fun x => ?_⟩
  · show _ = D.loops
    rw [hsl, htl, hfU, hfV, ← hk]
    rfl
  · refine D.placeMap.injective (sumIncl_injective _ _ ?_)
    rw [hincl, ← hs, ← hc, ← hincl]
    exact (ht _).trans (congrArg _ (D.placeMap_edge_toUnoriented _).symm)

end Published2.Links.TangleSum
