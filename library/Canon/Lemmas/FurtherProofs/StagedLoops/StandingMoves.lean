/-
Reidemeister maps of a positive third move that keep the crossing of the standing strands.
-/
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveStandard
import Canon.Lemmas.FloerLinks.Sweep.WindowSteps
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingCrossing
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingCubes

/-!
# Third moves that keep the crossing of the standing strands

Between two diagrams that are the sides of the standard third move in the disc and agree outside
there are maps of the move in both directions that do not lower the degree at the crossing of the
standing strands, whether the moving strand is the top or the bottom one.  So they carry marks
there and outside and the dots of the pieces joined to the outside.

## Main results

* `FloerLinks.StagedLoops.exists_standingTables`: the pieces of the maps.
* `FloerLinks.StagedLoops.exists_isThirdMove`: they are the entries of a third move.
* `FloerLinks.ThirdMove.hasLocalMaps_side`: the standard move has maps in every surrounding.
* `FloerLinks.StagedLoops.exists_standingMoves`: the maps.
* `FloerLinks.StagedLoops.isCarried_of_standing`: they are carried.

This file contains lemmas and a helper definition only.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat
open FloerLinks.ThirdMove FloerLinks.Sweep

noncomputable section

namespace FloerLinks.StagedLoops

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- No piece lowers the degree at a crossing, that of `c` before and of `c'` after. -/
def IsRisingAt {D D' : DrawnDiagram} (m : ℕ) (c : Fin D.numCrossings) (c' : Fin D'.numCrossings)
    (t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) : Prop :=
  ∀ x y, D.crossingSign c * x ((c : ℕ) - m) < D'.crossingSign c' * y ((c' : ℕ) - m) → t x y = []

/-- **Pieces that do not lower the degree at a crossing** make maps that do not. -/
theorem isMonotone_of_isRisingAt {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {m : ℕ}
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} (hc : m ≤ (c : ℕ)) (hc' : m ≤ (c' : ℕ))
    {t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (ht : IsRisingAt m c c' t)
    {f : GradedChainMap N D D' d} (hf : IsLocalMapWith U m t f) :
    IsMonotone (crossingDegree D c) (crossingDegree D' c') f.component := by
  intro r r' hlt
  have val : ∀ {E : DrawnDiagram} (s : E.State) (b : Fin E.numCrossings), m ≤ (b : ℕ) →
      innerState E m s ((b : ℕ) - m) = s b := fun {E} s b hb => by
    have e : m + ((b : ℕ) - m) = b := by omega
    exact (dif_pos (e.trans_lt b.isLt)).trans
      (congrArg (fun b => (s b : ℕ)) (Fin.ext e : (⟨_, e.trans_lt b.isLt⟩ : Fin _) = b))
  by_cases h : SameOuter D D' m r r'
  · obtain ⟨W, -, e⟩ := (hf r r').2 h
    have nil := ht (innerState D m r) (innerState D' m r') (by
      rw [val r c hc, val r' c' hc']
      exact neg_lt_neg_iff.1 hlt)
    exact e.trans (Finset.sum_eq_zero fun k _ => (Nat.not_lt_zero k.1
      (lt_of_lt_of_eq k.2 ((congrArg List.length nil).trans List.length_nil))).elim)
  · exact (hf r r').1 h

set_option maxHeartbeats 1000000 in
-- the component at a pair of states is read through the identifications of both families
/-- **The pieces of maps between the cubes** that identify the corners without thick edges and send
no corner without a thick edge at the crossing `i` to one with one at `i'`. -/
theorem exists_standingTable {l l' : Bool} {i i' : Fin 3} {e : PlacedEntries N l l'}
    (he : ∀ x y, HasTerms fun P o => e P o x y)
    (hnone : ∀ P o, ∃ h, e P o .none .none = (stateCast N ℤ h).toLinearMap)
    (hkeep : ∀ P o x y, x.mask i = 0 → y.mask i' = 1 → e P o x y = 0) :
    ∃ t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N), IsIdentity (t 0 0) ∧
      (∀ x y, x i < y i' → t x y = []) ∧
      ∀ (P : Placed) (F F' : DrawnDiagram), AgreeOutside F F' disc P.m →
        ∀ (h : SameInside (side l) F disc 0 P.m) (hA : AgreeOutside F P.E disc P.m)
          (h' : SameInside (side l') F' disc 0 P.m) (hA' : AgreeOutside F' P.E disc P.m)
          (f : GradedChainMap N F F' 0),
        (∀ r r', f.component r r' = chainComponent hA.2.2.2.1 (splitSide h) hA'.2.2.2.1
          (splitSide h') (fun o => (familyIso h' hA' N o).toLinearMap ∘ₗ crossMap (e P o) ∘ₗ
            (familyIso h hA N o).symm.toLinearMap) r r') → IsLocalMapWith disc P.m t f := by
  classical
  choose R R' hR using exists_readTerms N
  choose L hL using fun x y => (he x y).2.2
  have hg : isWeb (stateWeb 0) = true := isWeb_stateWeb (by norm_num)
  refine ⟨fun a b => if a i < b i' then [] else
      if cornerOf a = .none ∧ cornerOf b = .none then [straightTerm N hg] else
        stackTerms (stackTerms (R l (cornerOf a)) (L (cornerOf a) (cornerOf b)))
          (R' l' (cornerOf b)), ⟨straightTerm N hg, ?_, ?_⟩, fun x y h => if_pos h,
    fun P F F' hF h hA h' hA' f hf => isLocalMapWith_conj h hA h' hA' hf fun o v v' => ?_⟩
  · exact isDiscs_straightPiece (N := N) (g := stateWeb 0)
      (IsSubdivision.refl (standardPlaced.web (fun _ => 0) hg)) (fun _ => ⟨rfl, rfl⟩)
      (standardPlaced.isClearOutside_web _ hg) rfl (standardPlaced.innerSegments_web _ hg)
  · exact (if_neg (lt_irrefl _)).trans
      (if_pos ⟨cornerOf_eq_none fun _ => rfl, cornerOf_eq_none fun _ => rfl⟩)
  have val : ∀ {l : Bool} {E : DrawnDiagram} (hs : SameInside (side l) E disc 0 P.m)
      (hA : AgreeOutside E P.E disc P.m) (v : Fin 3 → Fin 2) (i : Fin 3),
      innerState E P.m (sideState hs hA o v) i = v i := fun hs hA v i => by
    rw [innerState_splitSide, dif_pos i.isLt]
  simp only [val, cornerOf_innerState h hA, cornerOf_innerState h' hA']
  split_ifs with hlt hcase
  · have e₀ : v i = 0 := Fin.ext (by have := (v' i').isLt; simp; omega)
    have e₁ : v' i' = 1 := Fin.ext (by have := (v' i').isLt; simp; omega)
    rw [hkeep P o _ _ ((congrFun (mask_maskCorner v) i).trans e₀)
      ((congrFun (mask_maskCorner v') i').trans e₁), LinearMap.zero_comp, LinearMap.comp_zero]
    exact IsPieceSum.nil
  · exact isPieceSum_readComp_none h hA h' hA' hF hg (e := e P o) (hnone P o) hcase.1 hcase.2
  · obtain ⟨p₁, -, hsupp⟩ := hR l _ F P h hA o v rfl
    obtain ⟨-, p₂, -⟩ := hR l' _ F' P h' hA' o v' rfl
    exact isPieceSum_readComp h hA h' hA' p₁ (hL _ _ P o) p₂ hsupp

/-- **The pieces of the standard third move**, in both directions: they give equivalences whatever
lies outside, are the identity foam between the resolutions without thick edges, and do not lower
the degree at the crossing of the standing strands. -/
theorem exists_standingTables (N : ℕ) (top : Bool) :
    ∃ tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N),
      IsTangleEquivalence (side true) (side false) disc 0 tf tg ∧
      (IsIdentity (tf 0 0) ∧ IsIdentity (tg 0 0)) ∧
      (∀ x y, x (standingCrossing top true) < y (standingCrossing top false) → tf x y = []) ∧
      ∀ x y, x (standingCrossing top false) < y (standingCrossing top true) → tg x y = [] := by
  obtain ⟨e, e', he, he', hpair⟩ := exists_standingPair N top
  obtain ⟨tf, hf, hff, hfl⟩ := exists_standingTable (i := standingCrossing top true)
    (i' := standingCrossing top false) he (fun P o => ((hpair P).2 o).1.1)
    fun P o => by cases top <;> exact ((hpair P).2 o).2.1
  obtain ⟨tg, hg, hgf, hgl⟩ := exists_standingTable (i := standingCrossing top false)
    (i' := standingCrossing top true) he' (fun P o => ((hpair P).2 o).1.2)
    fun P o => by cases top <;> exact ((hpair P).2 o).2.2
  refine ⟨tf, tg, fun F F' n hF h₁ h₂ => ?_, ⟨hf, hg⟩, hff, hgf⟩
  obtain ⟨P, rfl, hA⟩ := exists_placed h₁ hF.2.2.2.2.2.1 hF.2.2.2.1
  have hA' := hF.symm.trans hA
  obtain ⟨f, g, hfg, hfc, hgc⟩ := exists_isHomotopyInverse_conj h₁ hA h₂ hA' hF (hpair P).1
  exact ⟨f, g, hfl P F F' hF h₁ hA h₂ hA' f hfc, hgl P F' F hF.symm h₂ hA' h₁ hA g hgc, hfg⟩

/-- The crossings of the standard sides are positive, so their degrees are minus the choices. -/
theorem isRisingAt_side {l l' : Bool} {E E' : DrawnDiagram} {m : ℕ}
    (hs : SameInside (side l) E disc 0 m) (hs' : SameInside (side l') E' disc 0 m) {i i' : Fin 3}
    {t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (ht : ∀ x y, x i < y i' → t x y = []) :
    IsRisingAt m (splitSide hs (.inr i)) (splitSide hs' (.inr i')) t := by
  intro x y hlt
  have sign : ∀ {l : Bool} {E : DrawnDiagram} (hs : SameInside (side l) E disc 0 m) (i : Fin 3),
      E.crossingSign (splitSide hs (.inr i)) = 1 := fun hs i => if_pos (node_side hs i).2
  rw [sign, sign, val_splitSide_inr, val_splitSide_inr, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, one_mul, one_mul] at hlt
  exact ht x y (Int.ofNat_lt.1 hlt)

/-- **The standard third move has pieces**, the top strand being the moving one. -/
theorem exists_isThirdMove (N : ℕ) : ∃ tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N),
    IsTangleEquivalence (side true) (side false) disc 0 tf tg ∧
      ∃ c c', IsThirdMove (side true) (side false) disc 0 c c' ∧ HasThirdEntries 0 c c' tf tg := by
  obtain ⟨tf, tg, ht, ⟨hf, hg⟩, hff, hgf⟩ := exists_standingTables N true
  have hs := sameInside_refl (side true) disc 0
  have hs' := sameInside_refl (side false) disc 0
  have e : ∀ i : ℕ, 0 + i = i := Nat.zero_add
  refine ⟨tf, tg, ht, splitSide hs (.inr (standingCrossing true true)),
    splitSide hs' (.inr (standingCrossing true false)), ⟨isMoveShape_side true,
    isMoveShape_side false, lieInSameLayers_side, isInternalCrossing_side (e _),
    isInternalCrossing_side (e _), ?_⟩, hf, hg, .inl (isRisingAt_side hs hs' hff),
    .inl (isRisingAt_side hs' hs hgf)⟩
  rw [meetsLater_side (e _), meetsLater_side (e _)]
  decide

/-- **The standard braid-like third move has maps in every surrounding**, in both directions. -/
theorem _root_.FloerLinks.ThirdMove.hasLocalMaps_side (N : ℕ) :
    MovePlacement.HasLocalMaps N (side true) (side false) disc ∧
      MovePlacement.HasLocalMaps N (side false) (side true) disc :=
  have ⟨_, _, ht, hm⟩ := exists_isThirdMove N
  MovePlacement.hasLocalMaps_of_isMoveMatrix agreeOutside_side ht (.inr (.inr (.inr (.inr hm))))

/-- **Maps that keep the crossing of the standing strands**, in both directions, whatever lies
outside. -/
theorem exists_standingMoves (N : ℕ) (top : Bool) {E E' : DrawnDiagram} {m : ℕ}
    (hAE : AgreeOutside E E' disc m) (hs : SameInside (side true) E disc 0 m)
    (hs' : SameInside (side false) E' disc 0 m) :
    ∃ (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0), f.IsHomotopyInverse g ∧
      (∃ tf, IsIdentity (tf 0 0) ∧ IsLocalMapWith disc m tf f) ∧
      TangleMaps.IsTangleMap disc m f ∧ TangleMaps.IsTangleMap disc m g ∧
      IsMonotone (crossingDegree E (splitSide hs (.inr (standingCrossing top true))))
        (crossingDegree E' (splitSide hs' (.inr (standingCrossing top false)))) f.component ∧
      IsMonotone (crossingDegree E' (splitSide hs' (.inr (standingCrossing top false))))
        (crossingDegree E (splitSide hs (.inr (standingCrossing top true)))) g.component := by
  obtain ⟨tf, tg, ht, ⟨hid, -⟩, hff, hgf⟩ := exists_standingTables N top
  obtain ⟨f, g, hf, hg, hfg⟩ := ht E E' m hAE hs hs'
  exact ⟨f, g, hfg, ⟨tf, hid, hf⟩,
    .of_sameInside hAE hs hs'
      (fun F F' n hF h h' => (ht F F' n hF h h').imp fun _ ⟨_, h, _⟩ => h) hf,
    .of_sameInside hAE.symm hs' hs
      (fun F' F n hF h' h => (ht.symm F' F n hF h' h).imp fun _ ⟨_, h, _⟩ => h) hg,
    isMonotone_of_isRisingAt (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (isRisingAt_side hs hs' hff) hf,
    isMonotone_of_isRisingAt (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (isRisingAt_side hs' hs hgf) hg⟩

variable {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {k : ℕ} {α P : Type*}

/-- **A map made of pieces that keeps one crossing inside is carried** when each mark is outside
or there at both ends, and each tracked piece is joined by passages to a piece outside. -/
theorem isCarried_of_standing {f : GradedChainMap N D D' d} (hf : TangleMaps.IsTangleMap U k f)
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (hc : IsMonotone (crossingDegree D c) (crossingDegree D' c') f.component)
    {m : α → Fin D.numCrossings} {m' : α → Fin D'.numCrossings} {π : P → D.Piece}
    {π' : P → D'.Piece}
    (hm : ∀ a, (m a : ℕ) = m' a ∧ (m a : ℕ) < k ∨ m a = c ∧ m' a = c')
    (hπ : ∀ p, ∃ q q', Relation.EqvGen (IsPassage m) (π p) q ∧ IsOuterPair D D' U q q' ∧
      Relation.EqvGen (IsPassage m') q' (π' p)) :
    IsCarried f m m' π π' := by
  obtain ⟨hA, tf, hf, -⟩ := hf
  obtain ⟨-, -, -, hD, hD', -⟩ := id hA
  choose q q' h₁ h₂ h₃ using hπ
  have hmark : ∀ a, IsMonotone (crossingDegree D (m a)) (crossingDegree D' (m' a))
      f.component := fun a => by
    rcases hm a with ⟨e, hlt⟩ | ⟨e, e'⟩
    · intro r r' hrr
      refine (hf r r').1 fun h => ?_
      rw [crossingDegree_eq_of_sameOuter hA h e hlt] at hrr
      exact lt_irrefl _ hrr
    · rw [e, e']
      exact hc
  have h : IsCarried f m m' q q' :=
    ⟨f, .refl f, isMarkedMap_componentEntries f hmark,
      fun p => slidesTo_of_isLocalMapWith hA hf (h₂ p)⟩
  exact h.move (fun p => slidesTo_of_passages hD (h₁ p))
    fun p => slidesTo_of_passages hD' (h₃ p)

end FloerLinks.StagedLoops
