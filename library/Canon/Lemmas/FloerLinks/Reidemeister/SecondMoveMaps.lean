/-
The chain maps of a standard parallel second move as sums of pieces in the disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveCorners
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap

/-!
# The maps of a standard parallel second move made of pieces

Wherever a standard bigon replaces two standard strands, the chain maps of the second move are the
straight pieces between the strands and the smoothed bigon, and, into and out of both crossings
thick, stacks of membranes and pinches with signs that depend on the local choices alone.  So one
list of pieces each way gives maps inverse up to homotopy whatever lies outside the disc.

* `FoamCat.StandardBigon.forth`, `FoamCat.StandardBigon.back`: the pieces of the two maps.
* `FoamCat.StandardBigon.exists_isHomotopyInverse`: the two maps in any pair of such diagrams.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FloerLinks

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A map is made of pieces if it is zero between resolutions that differ outside and a sum of
the pieces between the others. -/
theorem isLocalMapWith_of_isPieceSum {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)}
    {m : ℕ} {terms : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
    (h0 : ∀ r r', ¬SameOuter D D' m r r' → f.component r r' = 0)
    (h1 : ∀ r r', SameOuter D D' m r r' →
      IsPieceSum U (terms (innerState D m r) (innerState D' m r')) (f.component r r')) :
    IsLocalMapWith U m terms f := fun r r' => ⟨h0 r r', fun h => (h1 r r' h).2⟩

namespace StandardBigon

variable {N : ℕ}

/-- The pieces from the strands to the bigon: into both crossings smoothed the straight piece,
into both thick the correction. -/
noncomputable def forth (N : ℕ) (pos : Bool) : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) := fun _ b =>
  if b 0 = 0 ∧ b 1 = 0 then [straightTerm N pos]
  else if b 0 = 1 ∧ b 1 = 1 then intoThick N pos else []

/-- The pieces from the bigon to the strands. -/
noncomputable def back (N : ℕ) (pos : Bool) : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) := fun a _ =>
  if a 0 = 0 ∧ a 1 = 0 then unstraightTerms N pos
  else if a 0 = 1 ∧ a 1 = 1 then fromThick N pos else []

/-- The pieces chosen by the two choices inside: both smoothed, both thick, or none. -/
theorem ite_choices {α : Type*} (l : Fin 2 → Fin 2) (x y : List α) :
    (if (l 0 : ℕ) = 0 ∧ (l 1 : ℕ) = 0 then x
      else if (l 0 : ℕ) = 1 ∧ (l 1 : ℕ) = 1 then y else []) =
        if l = (fun _ => 0) then x else if l = (fun _ => 1) then y else [] := by
  have key : ∀ l : Fin 2 → Fin 2, ((l 0 : ℕ) = 0 ∧ (l 1 : ℕ) = 0 ↔ l = fun _ => 0) ∧
      ((l 0 : ℕ) = 1 ∧ (l 1 : ℕ) = 1 ↔ l = fun _ => 1) := by decide
  simp only [(key l).1, (key l).2]

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool}

/-- The states at the strands and at the bigon agree outside just if their outer choices do. -/
theorem sameOuter_iff (hu : ∀ x, E.colour x = 1) (hu' : ∀ x, E'.colour x = 1)
    (eD : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings) (e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings)
    (hD : ∀ b, (eD (.inl b) : ℕ) = b) (he : ∀ b, (e (.inl b) : ℕ) = b) (o o' : Fin m → Fin 2)
    (l : Fin 2 → Fin 2) :
    SameOuter E E' m (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o', l)) ↔ o' = o := by
  constructor
  · intro h
    funext b
    have key := h (eD (.inl b)) (e (.inl b)) ((hD b).trans (he b).symm) (by rw [hD]; exact b.2)
    rw [val_splitState, val_splitState] at key
    exact Fin.ext key.symm
  · rintro rfl d d' hdd hd
    rw [show d = eD (.inl ⟨d, hd⟩) from Fin.ext (hD ⟨d, hd⟩).symm,
      show d' = e (.inl ⟨d, hd⟩) from Fin.ext (hdd.symm.trans (he ⟨d, hd⟩).symm),
      val_splitState, val_splitState]
    rfl

/-- Agreeing outside does not depend on the order of the two diagrams. -/
theorem sameOuter_comm {r : E.State} {r' : E'.State} :
    SameOuter E' E m r' r ↔ SameOuter E E' m r r' :=
  ⟨fun h d d' hdd hd => (h d' d hdd.symm (hdd ▸ hd)).symm,
    fun h d d' hdd hd => (h d' d hdd.symm (hdd ▸ hd)).symm⟩

variable (hs' : SameInside (bigon pos) E' disc 0 m)

include hs' in
/-- The choices inside are those at the two crossings of the bigon. -/
theorem innerState_splitState (hu' : ∀ x, E'.colour x = 1)
    (e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings) (hec : ∀ c, e (.inr c) = crossingIndex hs' c)
    (o : Fin m → Fin 2) (l : Fin 2 → Fin 2) :
    innerState E' m (splitState hu' e (o, l)) 0 = (l 0 : ℕ) ∧
      innerState E' m (splitState hu' e (o, l)) 1 = (l 1 : ℕ) := by
  have h := numCrossings_bigon hs'
  have key : ∀ c : Fin 2, innerState E' m (splitState hu' e (o, l)) c = (l c : ℕ) := fun c => by
    rw [innerState, dif_pos (by omega)]
    exact val_splitState_crossingIndex hs' hu' e hec o l c
  exact ⟨key 0, key 1⟩

variable (hA : AgreeOutside E E' disc m) (hs : SameInside strands E disc 0 m)
  (hu : ∀ x, E.colour x = 1) (hu' : ∀ x, E'.colour x = 1)
  (eD : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings) (e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings)
  (hD : ∀ x, (eD x : ℕ) = finSumFinEquiv x) (he : ∀ x, (e x : ℕ) = finSumFinEquiv x)

include hA hD he

omit hs' in
/-- The crossings outside have the same ladders and signs. -/
theorem node_outer (b : Fin m) : E'.node (e (.inl b)) = E.node (eD (.inl b)) ∧
    (E'.IsPositive (e (.inl b)) ↔ E.IsPositive (eD (.inl b))) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcross⟩ := hA
  obtain ⟨q₁, q₂, q₃, q₄⟩ := hcross (eD (.inl b)) (e (.inl b)) (by rw [hD, he]; rfl)
    (by rw [hD]; simp)
  exact ⟨(node_congr q₁ q₂ q₃ q₄).1.symm, (node_congr q₁ q₂ q₃ q₄).2.symm⟩

variable (hec : ∀ c, e (.inr c) = crossingIndex hs' c)

open Classical in
include hs' hec in
/-- The straight strands and the smoothed bigon have one shift. -/
theorem stateShift_smooth (o : Fin m → Fin 2) :
    E'.stateShift N (splitState hu' e (o, fun _ => 0)) =
      E.stateShift N (splitState hu eD (o, Fin.elim0)) := by
  have hp : E'.IsPositive (e (.inr (posIndex pos))) := by
    rw [hec, (exists_crossing hs' _).2]
    cases pos <;> simp [posIndex]
  have hq : ¬ E'.IsPositive (e (.inr (negIndex pos))) := by
    rw [hec, (exists_crossing hs' _).2]
    cases pos <;> simp [negIndex]
  have hsign := fun c => (node_outer hA eD e hD he c).2
  have hcs : ∀ c, E'.crossingSign (e (.inl c)) = E.crossingSign (eD (.inl c)) := fun c =>
    if_congr (hsign c) rfl rfl
  have hcp : E'.crossingSign (e (.inr (posIndex pos))) = 1 := if_pos hp
  have hcn : E'.crossingSign (e (.inr (negIndex pos))) = -1 := if_neg hq
  rw [stateShift, stateShift, ← e.sum_comp, ← eD.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_eq_add (posIndex pos) (negIndex pos) (posIndex_ne pos)
      (fun a ha => absurd ha (by revert a; cases pos <;> decide))]
  simp only [hcs, hcp, hcn, val_splitState, Sum.elim_inl, Sum.elim_inr,
    baseShift, leftColour, rightColour, hu _, hu' _,
    Finset.univ_eq_empty, Finset.sum_empty]
  ring

include hs hs' hec

/-- **Chain maps with named components** between straight strands and a standard bigon, the
components being pieces. -/
theorem exists_chainMaps :
    ∃ (F : GradedChainMap N E E' 0) (G : GradedChainMap N E' E 0), F.IsHomotopyInverse G ∧
      (∀ o o' l, ¬ (o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1)) →
        F.component (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o', l)) = 0 ∧
        G.component (splitState hu' e (o', l)) (splitState hu eD (o, Fin.elim0)) = 0) ∧
      ∀ o, IsPieceSum disc [straightTerm N pos]
          (F.component (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o, fun _ => 0))) ∧
        IsPieceSum disc (intoThick N pos)
          (F.component (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o, fun _ => 1))) ∧
        IsPieceSum disc (unstraightTerms N pos)
          (G.component (splitState hu' e (o, fun _ => 0)) (splitState hu eD (o, Fin.elim0))) ∧
        IsPieceSum disc (fromThick N pos)
          (G.component (splitState hu' e (o, fun _ => 1)) (splitState hu eD (o, Fin.elim0))) := by
  have hf' : FitsDisc E' disc m := hA.2.2.2.2.2.2.1
  have hD' : ∀ b, (eD (.inl b) : ℕ) = b := fun b => hD _
  have he' : ∀ b, (e (.inl b) : ℕ) = b := fun b => he _
  have hp : E'.IsPositive (e (.inr (posIndex pos))) := by
    rw [hec, (exists_crossing hs' _).2]
    cases pos <;> simp [posIndex]
  have hq : ¬ E'.IsPositive (e (.inr (negIndex pos))) := by
    rw [hec, (exists_crossing hs' _).2]
    cases pos <;> simp [negIndex]
  choose par hsub hends supp straight unstraight using fun o : Fin m → Fin 2 =>
    exists_straight hA hs hs' (N := N)
      ((sameOuter_iff hu hu' eD e hD' he' o o fun _ => 0).2 rfl)
      (fun c => (val_splitState_crossingIndex hs' hu' e hec o (fun _ => 0) c).trans rfl)
  obtain ⟨F, G, hFG, hzero, hFb, hGb, hFc, hGc⟩ := exists_isHomotopyInverse_bigon hu' e
    (isParallelBigon' hs' hf') (hec 0) (hec 1) hu eD (posIndex_ne pos) hp hq
    (fun c => (node_outer hA eD e hD he c).2) (fun o => (hsub o).stateSpaceEquiv (N := N) (k := ℤ))
    (fun o j x => by
      rw [stateShift_smooth hs' hA hu hu' eD e hD he hec o]
      exact ((hsub o).stateSpaceEquiv_mem_part_iff x _).symm)
    (fun o o' c u u' x => LinearMap.congr_fun (foamMap_stepFoam_comm hu N (hsub o) (hsub o')
      (node_outer hA eD e hD he c).1 (node_outer hA eD e hD he c).2 u u') x) hD he
  refine ⟨F, G, hFG, hzero, fun o => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hFb]
    exact straight o
  · have h := isPieceSum_intoThick hs' hf' hu' e hec he' hu eD o (supp o) (straight o)
    convert h using 1
    refine LinearMap.ext fun x => (hFc o (step_smooth (posIndex_ne pos)).1
      (step_smooth (posIndex_ne pos)).2.1 x).trans ?_
    rw [LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
    rfl
  · rw [hGb]
    exact unstraight o
  · have h := isPieceSum_fromThick hs' hf' hu' e hec he' hu eD o (unstraight o)
    convert h using 1
    refine LinearMap.ext fun x => (hGc o (step_smooth (posIndex_ne pos).symm).1
      (step_smooth (posIndex_ne pos).symm).2.1 x).trans ?_
    rw [LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
    rfl

omit hs hs' hA hD he hec

open Classical in
/-- **The maps of a standard parallel second move are made of the pieces**, whatever lies
outside. -/
theorem exists_isHomotopyInverse (hA : AgreeOutside E E' disc m)
    (hs : SameInside strands E disc 0 m) (hs' : SameInside (bigon pos) E' disc 0 m) :
    ∃ (F : GradedChainMap N E E' 0) (G : GradedChainMap N E' E 0),
      IsLocalMapWith disc m (forth N pos) F ∧ IsLocalMapWith disc m (back N pos) G ∧
        F.IsHomotopyInverse G := by
  have hu : ∀ x, E.colour x = 1 := hA.2.2.2.1
  have hu' : ∀ x, E'.colour x = 1 := hA.2.2.2.2.1
  have hm : m = E.numCrossings := by
    have h : (0 : ℕ) + m = E.numCrossings + 0 := hs.2.1
    omega
  have hm' := numCrossings_bigon hs'
  let eD : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings := finSumFinEquiv.trans (finCongr hm)
  let e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings := finSumFinEquiv.trans (finCongr hm'.symm)
  have hD : ∀ x, (eD x : ℕ) = finSumFinEquiv x := fun _ => rfl
  have he : ∀ x, (e x : ℕ) = finSumFinEquiv x := fun _ => rfl
  have hec : ∀ c, e (.inr c) = crossingIndex hs' c := fun _ => rfl
  obtain ⟨F, G, hFG, hzero, hpieces⟩ :=
    exists_chainMaps (N := N) hs' hA hs hu hu' eD e hD he hec
  have outer := sameOuter_iff hu hu' eD e (fun b => hD _) fun b => he _
  have inner := innerState_splitState hs' hu' e hec
  have split : ∀ r : E.State, ∃ o, splitState hu eD (o, Fin.elim0) = r := fun r => by
    obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hu eD).surjective r
    exact ⟨o, congrArg (fun l => splitState hu eD (o, l)) (funext fun b => b.elim0)⟩
  refine ⟨F, G, isLocalMapWith_of_isPieceSum (fun r R h => ?_) (fun r R h => ?_),
    isLocalMapWith_of_isPieceSum (fun R r h => ?_) (fun R r h => ?_), hFG⟩
  all_goals
    obtain ⟨o, rfl⟩ := split r
    obtain ⟨⟨o', l⟩, rfl⟩ := (splitState hu' e).surjective R
  · exact (hzero o o' l fun q => h ((outer o o' l).2 q.1)).1
  · obtain rfl := (outer o o' l).1 h
    rw [forth, (inner o' l).1, (inner o' l).2, ite_choices]
    split_ifs with h₀ h₁
    · subst h₀
      exact (hpieces o').1
    · subst h₁
      exact (hpieces o').2.1
    · rw [(hzero o' o' l fun q => q.2.elim h₀ h₁).1]
      exact IsPieceSum.nil
  · exact (hzero o o' l fun q => h (sameOuter_comm.2 ((outer o o' l).2 q.1))).2
  · obtain rfl := (outer o o' l).1 (sameOuter_comm.1 h)
    rw [back, (inner o' l).1, (inner o' l).2, ite_choices]
    split_ifs with h₀ h₁
    · subst h₀
      exact (hpieces o').2.2.1
    · subst h₁
      exact (hpieces o').2.2.2
    · rw [(hzero o' o' l fun q => q.2.elim h₀ h₁).2]
      exact IsPieceSum.nil

end StandardBigon

end FoamCat
