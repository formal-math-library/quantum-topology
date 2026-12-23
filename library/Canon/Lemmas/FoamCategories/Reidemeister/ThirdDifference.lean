/-
The difference of two maps of a third move, whatever lies outside the disc.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdFamily
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdReading
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdThin
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdDirection

/-!
# The difference of two maps of a third move

A map of a third move has one list of pieces whatever lies outside the disc.  So the difference of
two of them, read among the five crossings of a placed diagram, is a family of maps between the
corners of two cubes, in all placed diagrams.

* `KhovanovStudies.LasagnaBraid.exists_placedMaps`: **a map of a third move exists whatever lies
  outside the disc**, made of the same pieces.
* `KhovanovStudies.LasagnaBraid.exists_isThirdDifference`: **the difference of two maps of a third
  move** in all placed diagrams; they are equal if it vanishes.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FoamCat
open FloerLinks FloerLinks.ThirdMove FurtherProofs.LasagnaBraid FloerLinks.StagedLoops

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {l l' : Bool} {P : Placed} {E E' : DrawnDiagram} {u s : Bool}

/-- **A side in the place of the five crossings.** -/
theorem exists_side (l : Bool) (P : Placed) :
    ∃ E, SameInside (side l) E disc 0 P.m ∧ AgreeOutside E P.E disc P.m := by
  obtain ⟨E, hA, hi⟩ := exists_insertion (agreeOutside_ambient l).symm P.inside
    (touchesRimAtEnds_side l) P.uncoloured P.fits
  exact ⟨E, hi, hA.symm⟩

/-- The switchings of a corner move its power of `q` as they move its degree. -/
theorem switchedShift_add_height (w : Fin 3 → Bool) (x : BraidCorner) :
    switchedShift N w x + x.height =
      switchedHeight w x + 2 * ∑ i, if w i then (N : ℤ) - 1 else 0 := by
  have h : x.height = -∑ i, ((x.mask i : Fin 2) : ℤ) := by
    revert x
    decide
  rw [h, switchedShift, switchedHeight, ← sub_eq_zero]
  simp only [Fin.sum_univ_three]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> simp <;> ring

/-- **A map of a third move exists whatever lies outside the disc**, made of the same pieces. -/
theorem exists_placedMaps (hs : SameInside (side l) E disc 0 P.m)
    (hs' : SameInside (side l') E' disc 0 P.m)
    {f : GradedChainMap N (switchedSide E P.m (switchedSigns u s l))
      (switchedSide E' P.m (switchedSigns u s l')) 0} (hf : IsReidemeisterMap disc f) :
    ∃ tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N), IsLocalMapWith disc P.m tf f ∧
      ∀ (Q : Placed) {X X' : DrawnDiagram}, SameInside (side l) X disc 0 Q.m →
        SameInside (side l') X' disc 0 Q.m → AgreeOutside X X' disc Q.m →
          ∃ F : GradedChainMap N (switchedSide X Q.m (switchedSigns u s l))
            (switchedSide X' Q.m (switchedSigns u s l')) 0,
              IsReidemeisterMap disc F ∧ IsLocalMapWith disc Q.m tf F := by
  obtain ⟨n, tf, tg, hA, hfl, ht, hm⟩ := hf
  obtain rfl : n = P.m :=
    (isThirdMove_of_isMoveMatrix (D := switchedSide E P.m (switchedSigns u s l))
      (D' := switchedSide E' P.m (switchedSigns u s l')) (numCrossings_side (E := E) hs)
      (numCrossings_side (E := E') hs') hm).1
  have inner : ∀ {l : Bool} {F X : DrawnDiagram} {m : ℕ} (w : Fin 3 → Bool),
      SameInside (side l) F disc 0 P.m → SameInside (side l) X disc 0 m →
        SameInside (switchedSide F P.m w) (switchedSide X m w) disc P.m m := fun w h h' =>
    sameInside_switchAt (TangleMaps.sameInside_trans (sameInside_symm h) h') fun c c' _ he => by
      simp only [switchedPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr fun i => and_congr_left fun _ => by omega
  refine ⟨tf, hfl, fun Q X X' h h' hXX => ?_⟩
  have hX := agreeOutside_switchedSide (P := Q) (switchedSigns u s l) (switchedSigns u s l') hXX
  obtain ⟨F, -, hF, -⟩ := ht _ _ Q.m hX (inner _ hs h) (inner _ hs' h')
  exact ⟨F, isReidemeisterMap_of_isMoveMatrix (inner _ hs h) (inner _ hs' h') hA ht hm hX hF, hF⟩

section Fields

variable (hs : SameInside (side l) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m)
  (hs' : SameInside (side l') E' disc 0 P.m) (hA' : AgreeOutside E' P.E disc P.m)
  {f : GradedChainMap N (switchedSide E P.m (switchedSigns u s l))
    (switchedSide E' P.m (switchedSigns u s l')) 0}
  (hf : ∀ r r', ¬SameOuter _ _ P.m r r' → f.component r r' = 0) (o : Fin P.m → Fin 2)
include hf

/-- It joins only corners of one homological degree. -/
theorem component_readMap_eq_zero {x y : BraidCorner}
    (h : switchedHeight (switchedSigns u s l) x ≠ switchedHeight (switchedSigns u s l') y) :
    cornerComponent (readMap hs hA _ hs' hA' _ f o) x y = 0 :=
  LinearMap.ext fun a => ((isNaturalMap_readMap hs hA _ hs' hA' _ hf).1.1 o x y a).1
    fun e => h (e.trans (add_zero _)).symm

/-- It keeps the degree of foams. -/
theorem component_readMap_mem_part (x y : BraidCorner) {k : ℤ} {v : PlacedSpace P N l o x}
    (hv : v ∈ StateSpace.part N ℤ _ k) :
    cornerComponent (readMap hs hA _ hs' hA' _ f o) x y v ∈ StateSpace.part N ℤ _ k := by
  by_cases h : switchedHeight (switchedSigns u s l) x = switchedHeight (switchedSigns u s l') y
  swap
  · rw [component_readMap_eq_zero hs hA hs' hA' hf o h]
    exact Submodule.zero_mem _
  have e := stateShift_placedState (N := N) P l l' o x y
  have ex := switchedShift_add_height (N := N) (switchedSigns u s l) x
  have ey := switchedShift_add_height (N := N) (switchedSigns u s l') y
  have ec : ∀ l u s, (∑ i, if switchedSigns u s l i then (N : ℤ) - 1 else 0) =
      (if u then 2 else 0) * ((N : ℤ) - 1) + if s then (N : ℤ) - 1 else 0 := by
    intro l u s
    rw [Fin.sum_univ_three]
    cases l <;> cases u <;> cases s <;> simp [switchedSigns] <;> ring
  rw [ec] at ex ey
  have key := ((isNaturalMap_readMap hs hA _ hs' hA' _ hf).1.1 o x y v).2
    (k - switchedShift N (switchedSigns u s l) x + P.E.stateShift N (placedState P l o x))
  change v ∈ StateSpace.part N ℤ _ (k - switchedShift N (switchedSigns u s l) x +
      P.E.stateShift N (placedState P l o x) + switchedShift N (switchedSigns u s l) x -
        P.E.stateShift N (placedState P l o x)) → _ ∈ StateSpace.part N ℤ _
    (k - switchedShift N (switchedSigns u s l) x + P.E.stateShift N (placedState P l o x) +
      switchedShift N (switchedSigns u s l') y - P.E.stateShift N (placedState P l' o y)) at key
  rw [show k - switchedShift N (switchedSigns u s l) x + P.E.stateShift N (placedState P l o x) +
      switchedShift N (switchedSigns u s l') y - P.E.stateShift N (placedState P l' o y) = k by
    linarith] at key
  exact key (by convert hv using 2; ring)

omit hf in
/-- It vanishes where the chain map does. -/
theorem component_readMap_of_component_eq_zero {v v' : Fin 3 → Fin 2}
    (h : f.component (switchedState hs hA _ o v) (switchedState hs' hA' _ o v') = 0) :
    cornerComponent (readMap hs hA _ hs' hA' _ f o) (maskCorner v) (maskCorner v') = 0 := by
  refine (component_readMap hs hA _ hs' hA' _ f o v v').trans (LinearMap.ext fun a => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

omit hf in
/-- A map of a third move does not lower the degree at the crossing passed. -/
theorem component_readMap_of_isFall (hN : 2 ≤ N) (hll : l' ≠ l) (hf : IsReidemeisterMap disc f)
    {x y : BraidCorner}
    (h : IsFall s (x.mask (standingCrossing true l)) (y.mask (standingCrossing true l'))) :
    cornerComponent (readMap hs hA _ hs' hA' _ f o) x y = 0 := by
  obtain ⟨v, rfl⟩ : ∃ v, maskCorner v = x := BraidCorner.maskEquiv.symm.surjective x
  obtain ⟨v', rfl⟩ : ∃ v, maskCorner v = y := BraidCorner.maskEquiv.symm.surjective y
  obtain ⟨t, -, hl, -, -, -, hfall, -⟩ := exists_entries_of_isReidemeisterMap hN hll hs hs' hf
  refine component_readMap_of_component_eq_zero hs hA hs' hA' o
    (component_eq_zero_of_nil hl fun _ => hfall _ _ ?_)
  rw [innerState_switchedState, innerState_switchedState]
  have val : ∀ (x : BraidCorner) (i : Fin 3), cornerChoices x i = x.mask i := fun x i =>
    dif_pos i.isLt
  rwa [val, val]

omit hf in
/-- Two maps of a third move agree between the corners without thick edges. -/
theorem component_readMap_none (hN : 2 ≤ N) (hf : IsReidemeisterMap disc f)
    {f' : GradedChainMap N (switchedSide E P.m (switchedSigns u s l))
      (switchedSide E' P.m (switchedSigns u s l')) 0} (hf' : IsReidemeisterMap disc f')
    {x y : BraidCorner} (hx : x = .none) (hy : y = .none) :
    cornerComponent (readMap hs hA _ hs' hA' _ f' o) x y =
      cornerComponent (readMap hs hA _ hs' hA' _ f o) x y := by
  obtain ⟨v, rfl⟩ : ∃ v, maskCorner v = x := BraidCorner.maskEquiv.symm.surjective x
  obtain ⟨v', rfl⟩ : ∃ v, maskCorner v = y := BraidCorner.maskEquiv.symm.surjective y
  exact (component_readMap_eq_iff hs hA _ hs' hA' _ o v v').2
    (component_eq_of_isThinPair (E := switchedSide E P.m (switchedSigns u s l))
      (E' := switchedSide E' P.m (switchedSigns u s l')) hN (numCrossings_side (E := E) hs)
      (numCrossings_side (E := E') hs') hf hf'
      ⟨(sameOuter_switchedState_iff hs hA _ hs' hA' _ o o v v').2 rfl,
        isThinFrom_switchedState hs hA _ o hx, isThinFrom_switchedState hs' hA' _ o hy⟩)

end Fields

section Difference

variable {X X' : Placed → DrawnDiagram} (hX : ∀ Q, SameInside (side l) (X Q) disc 0 Q.m)
  (hA : ∀ Q, AgreeOutside (X Q) Q.E disc Q.m) (hX' : ∀ Q, SameInside (side l') (X' Q) disc 0 Q.m)
  (hA' : ∀ Q, AgreeOutside (X' Q) Q.E disc Q.m)

/-- Maps with one list of pieces have terms. -/
theorem hasTerms_readMap {w w' : Fin 3 → Bool} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {F : ∀ Q, GradedChainMap N (switchedSide (X Q) Q.m w) (switchedSide (X' Q) Q.m w') 0}
    (hF : ∀ Q, IsLocalMapWith disc Q.m tf (F Q)) (x y : BraidCorner) :
    HasTerms fun Q o =>
      cornerComponent (readMap (hX Q) (hA Q) w (hX' Q) (hA' Q) w' (F Q) o) x y := by
  obtain ⟨L, hL⟩ := exists_readPieces l l' w w' tf x y
  exact ⟨isPlacedWeb_corner l x, isPlacedWeb_corner l' y, L,
    fun Q o => hL Q (hX Q) (hA Q) (hX' Q) (hA' Q) (F Q) (hF Q) o⟩

end Difference

/-- **The difference of two maps of a third move**, given in all placed diagrams by one list of
pieces each. -/
theorem isThirdDifference_readMap (hN : 2 ≤ N) {X X' : Placed → DrawnDiagram}
    (hX : ∀ Q, SameInside (side l) (X Q) disc 0 Q.m) (hA : ∀ Q, AgreeOutside (X Q) Q.E disc Q.m)
    (hX' : ∀ Q, SameInside (side !l) (X' Q) disc 0 Q.m)
    (hA' : ∀ Q, AgreeOutside (X' Q) Q.E disc Q.m)
    {F F' : ∀ Q, GradedChainMap N (switchedSide (X Q) Q.m (switchedSigns u s l))
      (switchedSide (X' Q) Q.m (switchedSigns u s !l)) 0}
    {tf tf' : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hF : ∀ Q, IsReidemeisterMap disc (F Q))
    (hF' : ∀ Q, IsReidemeisterMap disc (F' Q)) (hFl : ∀ Q, IsLocalMapWith disc Q.m tf (F Q))
    (hFl' : ∀ Q, IsLocalMapWith disc Q.m tf' (F' Q)) :
    IsThirdDifference l (switchedSigns u s l) (switchedSigns u s !l) (standingCrossing true l)
      (standingCrossing true !l) fun Q o x y =>
        cornerComponent (readMap (hX Q) (hA Q) _ (hX' Q) (hA' Q) _ (F' Q) o) x y -
          cornerComponent (readMap (hX Q) (hA Q) _ (hX' Q) (hA' Q) _ (F Q) o) x y where
  terms x y := (hasTerms_readMap hX hA hX' hA' hFl' x y).sub
    (hasTerms_readMap hX hA hX' hA' hFl x y)
  mem_part Q o x y k v hv := Submodule.sub_mem _
    (component_readMap_mem_part (hX Q) (hA Q) (hX' Q) (hA' Q) (fun r s => (hFl' Q r s).1) o x y hv)
    (component_readMap_mem_part (hX Q) (hA Q) (hX' Q) (hA' Q) (fun r s => (hFl Q r s).1) o x y hv)
  comm Q o v := by
    have c := (isNaturalMap_readMap (hX Q) (hA Q) _ (hX' Q) (hA' Q) _ fun r s => (hFl Q r s).1).2
    have c' := (isNaturalMap_readMap (hX Q) (hA Q) _ (hX' Q) (hA' Q) _ fun r s => (hFl' Q r s).1).2
    have e := crossMap_cornerComponent (readMap (hX Q) (hA Q) _ (hX' Q) (hA' Q) _ (F' Q) o -
      readMap (hX Q) (hA Q) _ (hX' Q) (hA' Q) _ (F Q) o)
    refine (LinearMap.congr_fun e _).trans (Eq.trans ?_ (congrArg _ (LinearMap.congr_fun e v).symm))
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
    exact congrArg₂ (· - ·) (c' o v) (c o v)
  none Q o := sub_eq_zero.2
    (component_readMap_none (hX Q) (hA Q) (hX' Q) (hA' Q) o hN (hF Q) (hF' Q) rfl rfl)
  filter Q o x y hx hy := by
    have e : ∀ u s l, switchedSigns u s l (standingCrossing true l) = s := by decide
    have h : IsFall s (x.mask (standingCrossing true l)) (y.mask (standingCrossing true !l)) := by
      rw [hx, hy, e, e]
      cases s
      exacts [.inl ⟨rfl, zero_lt_one⟩, .inr ⟨rfl, zero_lt_one⟩]
    exact sub_eq_zero.2 ((component_readMap_of_isFall (hX Q) (hA Q) (hX' Q) (hA' Q) o hN
      (by simp) (hF' Q) h).trans (component_readMap_of_isFall (hX Q) (hA Q) (hX' Q) (hA' Q) o hN
        (by simp) (hF Q) h).symm)
  height Q o x y h := sub_eq_zero.2 (Eq.trans
    (component_readMap_eq_zero (hX Q) (hA Q) (hX' Q) (hA' Q) (fun r s => (hFl' Q r s).1) o h)
    (component_readMap_eq_zero (hX Q) (hA Q) (hX' Q) (hA' Q) (fun r s => (hFl Q r s).1) o h).symm)

/-- **The difference of two maps of a third move**, whatever lies outside the disc: it has the
properties of such a difference in all placed diagrams, and the maps are equal if it vanishes. -/
theorem exists_isThirdDifference (hN : 2 ≤ N) (hs : SameInside (side l) E disc 0 P.m)
    (hA : AgreeOutside E P.E disc P.m) (hs' : SameInside (side !l) E' disc 0 P.m)
    (hA' : AgreeOutside E' P.E disc P.m)
    {f f' : GradedChainMap N (switchedSide E P.m (switchedSigns u s l))
      (switchedSide E' P.m (switchedSigns u s !l)) 0} (hf : IsReidemeisterMap disc f)
    (hf' : IsReidemeisterMap disc f') :
    ∃ d : ∀ (P : Placed) o x y, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N (!l) o y,
      IsThirdDifference l (switchedSigns u s l) (switchedSigns u s !l) (standingCrossing true l)
        (standingCrossing true !l) d ∧ ((∀ o x y, d P o x y = 0) → f' = f) := by
  obtain ⟨tf, hfl, hF⟩ := exists_placedMaps hs hs' hf
  obtain ⟨tf', hfl', hF'⟩ := exists_placedMaps hs hs' hf'
  choose X hX hAX using exists_side l
  choose X' hX' hAX' using exists_side !l
  choose F hF hFl using fun Q => hF Q (hX Q) (hX' Q) ((hAX Q).trans (hAX' Q).symm)
  choose F' hF' hFl' using fun Q => hF' Q (hX Q) (hX' Q) ((hAX Q).trans (hAX' Q).symm)
  refine ⟨_, isThirdDifference_readMap hN hX hAX hX' hAX' hF hF' hFl hFl', fun h => ?_⟩
  exact eq_of_component_readMap hs hA hs' hA' (hX P) (hAX P) (hX' P) (hAX' P) hfl (hFl P) hfl'
    (hFl' P) fun o x y => sub_eq_zero.1 (h o x y)

end KhovanovStudies.LasagnaBraid

end
