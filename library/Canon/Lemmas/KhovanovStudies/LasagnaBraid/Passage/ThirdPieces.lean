/-
The pieces of the third moves of both signs of the crossing passed.
-/
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PassageMaps

/-!
# The pieces of all third moves

Between two switched sides that agree outside the disc the maps of the matched switched cubes are
made of pieces in the disc, one list for all surroundings.  The lists are the identity between the
resolutions without thick edges and keep or raise the degree at the crossing that the moving strand
passes.  So these maps are those of the third move, whatever its signs.

* `KhovanovStudies.LasagnaBraid.exists_switchedTable`: the list of a map of switched cubes.
* `KhovanovStudies.LasagnaBraid.exists_thirdTables`: the lists of both maps of a matching.
* `KhovanovStudies.LasagnaBraid.exists_isReidemeisterMap_of_isThirdMove`: they are maps of the move.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidCorner GlFoam.BraidModel FoamCat
open FloerLinks FloerLinks.ThirdMove FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ}

/-- The degree at a crossing of sign `s` falls when the choice there changes from `a` to `b`. -/
def IsFall (s : Bool) (a b : ℕ) : Prop :=
  s = false ∧ a < b ∨ s = true ∧ b < a

/-- **The list of a map of switched cubes** that is the identification at the smoothed corners and
does not lower the degree at the crossing `i` before and `j` after, in every surrounding. -/
theorem exists_switchedTable {l l' : Bool} (w w' : Fin 3 → Bool) {i j : Fin 3} (s : Bool)
    {Φ : ∀ (P : Placed) o, (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ]
      ∀ y, PlacedSpace P N l' o y}
    (hΦ : ∀ x y, HasTerms fun P o => cornerComponent (Φ P o) x y)
    (hnone : ∀ P o, ∃ e, cornerComponent (Φ P o) .none .none = (stateCast N ℤ e).toLinearMap)
    (hkeep : ∀ x y, IsFall s (x.mask i) (y.mask j) → ∀ P o, cornerComponent (Φ P o) x y = 0) :
    ∃ t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N), IsIdentity (t 0 0) ∧
      (∀ x y, IsFall s (x i) (y j) → t x y = []) ∧
      ∀ (P : Placed) {E E' : DrawnDiagram} (hs : SameInside (side l) E disc 0 P.m)
        (hA : AgreeOutside E P.E disc P.m) (hs' : SameInside (side l') E' disc 0 P.m)
        (hA' : AgreeOutside E' P.E disc P.m), AgreeOutside E E' disc P.m →
        ∀ F : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0,
          (∀ r r', F.component r r' = FoamCat.chainComponent (isUncoloured_switchedSide hA w)
            (switchedSplit hs w) (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')
            (fun o => (switchedIso hs' hA' w' N o).toLinearMap ∘ₗ
              crossMap (cornerComponent (Φ P o)) ∘ₗ (switchedIso hs hA w N o).symm.toLinearMap)
            r r') → IsLocalMapWith disc P.m t F := by
  classical
  choose R R' hR using exists_readTerms N
  choose L hL using fun x y => (hΦ x y).2.2
  have hg : isWeb (stateWeb 0) = true := isWeb_stateWeb (by norm_num)
  refine ⟨fun a b => if IsFall s (a i) (b j) then [] else
      if cornerOf a = .none ∧ cornerOf b = .none then [straightTerm N hg] else
        stackTerms (stackTerms (R l (cornerOf a)) (L (cornerOf a) (cornerOf b)))
          (R' l' (cornerOf b)), ⟨straightTerm N hg, ?_, ?_⟩, fun x y h => if_pos h,
    fun P E E' hs hA hs' hA' hAE F hF =>
      isLocalMapWith_switched hs hA w hs' hA' w' hF fun o v v' => ?_⟩
  · exact isDiscs_straightPiece (N := N) (g := stateWeb 0)
      (IsSubdivision.refl (standardPlaced.web (fun _ => 0) hg)) (fun _ => ⟨rfl, rfl⟩)
      (standardPlaced.isClearOutside_web _ hg) rfl (standardPlaced.innerSegments_web _ hg)
  · refine (if_neg ?_).trans
      (if_pos ⟨cornerOf_eq_none fun _ => rfl, cornerOf_eq_none fun _ => rfl⟩)
    rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact lt_irrefl _ h
  have val : ∀ {l : Bool} {E : DrawnDiagram} (hs : SameInside (side l) E disc 0 P.m)
      (hA : AgreeOutside E P.E disc P.m) (v : Fin 3 → Fin 2) (i : Fin 3),
      innerState E P.m (sideState hs hA o v) i = v i := fun hs hA v i => by
    rw [innerState_splitSide, dif_pos i.isLt]
  simp only [val, cornerOf_innerState hs hA, cornerOf_innerState hs' hA']
  split_ifs with hfall hcase
  · rw [hkeep _ _ (by simpa only [mask_maskCorner] using hfall) P o, LinearMap.zero_comp,
      LinearMap.comp_zero]
    exact IsPieceSum.nil
  · exact isPieceSum_switchedComp_none hs hA w hs' hA' w' hAE hg (e := cornerComponent (Φ P o))
      (hnone P o) hcase.1 hcase.2
  · obtain ⟨p₁, -, hsupp⟩ := hR l _ E P hs hA o v rfl
    obtain ⟨-, p₂, -⟩ := hR l' _ E' P hs' hA' o v' rfl
    exact isPieceSum_switchedComp hs hA w hs' hA' w' p₁ (hL _ _ P o) p₂ hsupp

/-- **The pieces of a third move.**  The moving strand is behind if `u`, and the crossing that it
passes, last before and first after, is negative if `s`.  The maps of the cubes are made of lists
that do not depend on what lies outside, are the identity between the resolutions without thick
edges and do not lower the degree at the crossing passed. -/
theorem exists_thirdTables (N : ℕ) (u s : Bool) :
    ∃ tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N), (IsIdentity (tf 0 0) ∧ IsIdentity (tg 0 0)) ∧
      (∀ x y, IsFall s (x 2) (y 0) → tf x y = []) ∧ (∀ x y, IsFall s (x 0) (y 2) → tg x y = []) ∧
      ∀ (P : Placed) {E E' : DrawnDiagram} (hs : SameInside (side true) E disc 0 P.m)
        (hA : AgreeOutside E P.E disc P.m) (hs' : SameInside (side false) E' disc 0 P.m)
        (hA' : AgreeOutside E' P.E disc P.m), AgreeOutside E E' disc P.m →
        ∃ (F : GradedChainMap N (switchedSide E P.m ![u, u, s]) (switchedSide E' P.m ![s, u, u]) 0)
          (G : GradedChainMap N (switchedSide E' P.m ![s, u, u]) (switchedSide E P.m ![u, u, s]) 0),
          F.IsHomotopyInverse G ∧ IsLocalMapWith disc P.m tf F ∧ IsLocalMapWith disc P.m tg G ∧
          (∀ o v v', F.component (switchedState hs hA ![u, u, s] o v)
              (switchedState hs' hA' ![s, u, u] o v') =
            (switchedRead hs' hA' ![s, u, u] N o v').symm.toLinearMap ∘ₗ
              cornerComponent ((placedMatch P N o).lastToFirstMap u s) (maskCorner v)
                (maskCorner v') ∘ₗ (switchedRead hs hA ![u, u, s] N o v).toLinearMap) ∧
          ∀ o v v', G.component (switchedState hs' hA' ![s, u, u] o v)
              (switchedState hs hA ![u, u, s] o v') =
            (switchedRead hs hA ![u, u, s] N o v').symm.toLinearMap ∘ₗ
              cornerComponent ((placedMatch P N o).symm.firstToLastMap u s) (maskCorner v)
                (maskCorner v') ∘ₗ (switchedRead hs' hA' ![s, u, u] N o v).toLinearMap := by
  have hμ := isPlacedMatch_placedMatch N
  have hsymm : ∀ {D : DrawnDiagram} {r r' : D.State} (e : r = r'),
      (stateCast N ℤ e).symm = stateCast N ℤ e.symm := by
    intro D r r' e
    subst e
    rfl
  obtain ⟨tf, hf, hff, hfl⟩ := exists_switchedTable (i := 2) (j := 0) ![u, u, s] ![s, u, u] s
    (Φ := fun P o => (placedMatch P N o).lastToFirstMap u s)
    (fun x y => (hμ.lastToFirstMap s u x y).2.1)
    (fun P o => ⟨congrArg (localState P.uncoloured P.split o) PairTurns.choice_eq.2.2, by
      rw [(placedMatch P N o).lastToFirstMap_component u s (x := .none) (y := .none) rfl,
        SplitMatch.lastToFirst, cornerComponent_crossMap]
      rfl⟩)
    fun x y h P o => (placedMatch P N o).lastToFirstMap_component_eq_zero u s h
  obtain ⟨tg, hg, hgf, hgl⟩ := exists_switchedTable (i := 0) (j := 2) ![s, u, u] ![u, u, s] s
    (Φ := fun P o => (placedMatch P N o).symm.firstToLastMap u s)
    (fun x y => (hμ.symm.firstToLastMap s u x y).2.1)
    (fun P o => ⟨(congrArg (localState P.uncoloured P.split o) PairTurns.choice_eq.2.2).symm, by
      rw [(placedMatch P N o).symm.firstToLastMap_component u s (x := .none) (y := .none) rfl,
        SplitMatch.firstToLast, cornerComponent_crossMap]
      exact congrArg LinearEquiv.toLinearMap
        (hsymm (congrArg (localState P.uncoloured P.split o) PairTurns.choice_eq.2.2))⟩)
    fun x y h P o => (placedMatch P N o).symm.firstToLastMap_component_eq_zero u s h
  refine ⟨tf, tg, ⟨hf, hg⟩, hff, hgf, fun P E E' hs hA hs' hA' hAE => ?_⟩
  have hP := hμ.isEquivalencePair_last s u P
  rw [← show (fun o => crossMap (cornerComponent ((placedMatch P N o).lastToFirstMap u s))) = _ from
      funext fun o => crossMap_cornerComponent _,
    ← show (fun o => crossMap (cornerComponent ((placedMatch P N o).symm.firstToLastMap u s))) = _
      from funext fun o => crossMap_cornerComponent _] at hP
  obtain ⟨F, G, hFG, hF, hG⟩ := exists_isHomotopyInverse_switched hs hA ![u, u, s]
    (fun o => (placedCube P N true o).toTwoWayCube)
    (fun o => placedCube_down P N true o) (fun o => placedCube_up P N true o) hs' hA' ![s, u, u]
    (fun o => (placedCube P N false o).toTwoWayCube)
    (fun o => placedCube_down P N false o) (fun o => placedCube_up P N false o) hAE
    (e := fun o => cornerComponent ((placedMatch P N o).lastToFirstMap u s))
    (e' := fun o => cornerComponent ((placedMatch P N o).symm.firstToLastMap u s)) hP
  exact ⟨F, G, hFG, hfl P hs hA hs' hA' hAE F hF, hgl P hs' hA' hs hA hAE.symm G hG,
    component_switched hs hA _ hs' hA' _ (Φ := fun o => (placedMatch P N o).lastToFirstMap u s) hF,
    component_switched hs' hA' _ hs hA _
      (Φ := fun o => (placedMatch P N o).symm.firstToLastMap u s) hG⟩

/-- A side switched at some of its crossings is a switched side. -/
theorem isSwitchedSide_switchedSide (l : Bool) (w : Fin 3 → Bool) :
    IsSwitchedSide l w (switchedSide (side l) 0 w) 0 := by
  have h : switchAt (switchedSide (side l) 0 w)
      (switchedPlaces (switchedSide (side l) 0 w) 0 w) = side l :=
    switchAt_switchAt (switchedPlaces (side l) 0 w)
  rw [IsSwitchedSide, h]
  exact sameInside_refl (side l) disc 0

/-- **The maps of the cubes are those of the third move** in every surrounding, if the two switched
sides are a third move that passes the last crossing before and the first one after. -/
theorem exists_isReidemeisterMap_of_isThirdMove (N : ℕ) {u s : Bool}
    {c : Fin (switchedSide (side true) 0 ![u, u, s]).numCrossings}
    {c' : Fin (switchedSide (side false) 0 ![s, u, u]).numCrossings}
    (hm : IsThirdMove (switchedSide (side true) 0 ![u, u, s])
      (switchedSide (side false) 0 ![s, u, u]) disc 0 c c') (hc : (c : ℕ) = 2) (hc' : (c' : ℕ) = 0)
    (P : Placed) {E E' : DrawnDiagram}
    (hs : SameInside (side true) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m)
    (hs' : SameInside (side false) E' disc 0 P.m) (hA' : AgreeOutside E' P.E disc P.m)
    (hAE : AgreeOutside E E' disc P.m) :
    ∃ (F : GradedChainMap N (switchedSide E P.m ![u, u, s]) (switchedSide E' P.m ![s, u, u]) 0)
      (G : GradedChainMap N (switchedSide E' P.m ![s, u, u]) (switchedSide E P.m ![u, u, s]) 0),
      F.IsHomotopyInverse G ∧ IsReidemeisterMap disc F ∧ IsReidemeisterMap disc G ∧
      (∀ r r', ¬SameOuter _ _ P.m r r' → F.component r r' = 0) ∧
      (∀ r r', ¬SameOuter _ _ P.m r r' → G.component r r' = 0) ∧
      (∀ o v v', F.component (switchedState hs hA ![u, u, s] o v)
          (switchedState hs' hA' ![s, u, u] o v') =
        (switchedRead hs' hA' ![s, u, u] N o v').symm.toLinearMap ∘ₗ
          cornerComponent ((placedMatch P N o).lastToFirstMap u s) (maskCorner v)
            (maskCorner v') ∘ₗ (switchedRead hs hA ![u, u, s] N o v).toLinearMap) ∧
      ∀ o v v', G.component (switchedState hs' hA' ![s, u, u] o v)
          (switchedState hs hA ![u, u, s] o v') =
        (switchedRead hs hA ![u, u, s] N o v').symm.toLinearMap ∘ₗ
          cornerComponent ((placedMatch P N o).symm.firstToLastMap u s) (maskCorner v)
            (maskCorner v') ∘ₗ (switchedRead hs' hA' ![s, u, u] N o v).toLinearMap := by
  obtain ⟨tf, tg, hid, hff, hgf, hmaps⟩ := exists_thirdTables N u s
  have hD := isSwitchedSide_switchedSide true ![u, u, s]
  have hD' := isSwitchedSide_switchedSide false ![s, u, u]
  have outer : ∀ {F F' : DrawnDiagram} {n : ℕ} (w w' : Fin 3 → Bool), AgreeOutside F F' disc n →
      AgreeOutside (switchAt F (switchedPlaces F n w)) (switchAt F' (switchedPlaces F' n w'))
        disc n := fun w w' h => agreeOutside_switchAt h fun _ _ e hlt =>
    iff_of_false (fun hc => absurd (le_of_mem_switchedPlaces hc) (by omega))
      fun hc => absurd (le_of_mem_switchedPlaces hc) (by omega)
  have inner : ∀ {l : Bool} {F : DrawnDiagram} (w : Fin 3 → Bool),
      SameInside (side l) F disc 0 P.m →
        SameInside (switchedSide (side l) 0 w) (switchedSide F P.m w) disc 0 P.m := fun w h =>
    sameInside_switchAt h fun c c' _ he => by
      simp only [switchedPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr fun i => and_congr_left fun _ => by omega
  have ht : IsTangleEquivalence (switchedSide (side true) 0 ![u, u, s])
      (switchedSide (side false) 0 ![s, u, u]) disc 0 tf tg := by
    intro F F' n hF h h'
    have k := hD.of_sameInside h
    have k' := hD'.of_sameInside h'
    have hAU := outer ![u, u, s] ![s, u, u] hF
    obtain ⟨Q, rfl, hQ⟩ := exists_placed (E := switchAt F (switchedPlaces F n ![u, u, s])) k
      hAU.2.2.2.2.2.1 hAU.2.2.2.1
    have key : ∃ f g, IsLocalMapWith disc Q.m tf f ∧ IsLocalMapWith disc Q.m tg g ∧
        f.IsHomotopyInverse g :=
      have ⟨f, g, hfg, hf, hg, _⟩ := hmaps Q k hQ k' (hAU.symm.trans hQ) hAU
      ⟨f, g, hf, hg, hfg⟩
    rwa [switchedSide_switchAt, switchedSide_switchAt] at key
  have sign : (switchedSide (side true) 0 ![u, u, s]).crossingSign c = if s then -1 else 1 :=
    hD.crossingSign (i := 2) (by omega)
  have sign' : (switchedSide (side false) 0 ![s, u, u]).crossingSign c' = if s then -1 else 1 :=
    hD'.crossingSign (i := 0) (by omega)
  have hmat : IsMoveMatrix (switchedSide (side true) 0 ![u, u, s])
      (switchedSide (side false) 0 ![s, u, u]) disc 0 tf tg := by
    refine .inr (.inr (.inr (.inr ⟨c, c', hm, hid.1, hid.2, .inl fun x y h => hff x y ?_,
      .inl fun x y h => hgf x y ?_⟩)))
    all_goals
      rw [sign, sign', hc, hc'] at h
      cases s
      · exact .inl ⟨rfl, by simpa using h⟩
      · exact .inr ⟨rfl, by simpa using h⟩
  obtain ⟨F, G, hFG, hF, hG, h₁, h₂⟩ := hmaps P hs hA hs' hA' hAE
  exact ⟨F, G, hFG, isReidemeisterMap_of_isMoveMatrix (inner _ hs) (inner _ hs')
      (outer _ _ agreeOutside_side) ht hmat (outer _ _ hAE) hF,
    isReidemeisterMap_of_isMoveMatrix (inner _ hs') (inner _ hs) (outer _ _ agreeOutside_side).symm
      ht.symm hmat.symm (outer _ _ hAE).symm hG, fun r r' => (hF r r').1, fun r r' => (hG r r').1,
    h₁, h₂⟩

end KhovanovStudies.LasagnaBraid

end
