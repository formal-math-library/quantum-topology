/-
The tops of the two cubes of a third move pair through triple edges.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelTop

/-!
# The tops of the two cubes of a third move pair through triple edges

The ways through the triple edges are chains of steps of degree zero that go both ways, so they are
natural, and the steps from the two tops agree through them with the turns of the pairs.

* `GlFoam.DrawnDiagram.IsBraidWord.topPair`: the ways through the triple edges.
* `GlFoam.DrawnDiagram.IsBraidWord.stepsAgree_topPair`: the steps from the tops.
-/

namespace GlFoam

open BraidModel

set_option maxSynthPendingDepth 3

namespace BraidModel

/-- The weights at the corners are affine in the number of pigments. -/
theorem cornerWeight_affine (s : Step) (g : List ℕ) (N : ℕ) :
    s.cornerWeight g N =
      s.cornerWeight g 0 + N * (s.cornerWeight g 1 - s.cornerWeight g 0) := by
  simp only [Step.cornerWeight, pathSum]
  generalize (s.flows g ++ (s.flows g).take 1).zip (s.flows g ++ (s.flows g).take 1).tail = L
  induction L with
  | nil => simp
  | cons a L ih =>
    have e : legWeight N s.m a.1 a.2 =
        legWeight 0 s.m a.1 a.2 + N * (legWeight 1 s.m a.1 a.2 - legWeight 0 s.m a.1 a.2) := by
      simp only [legWeight, Nat.cast_one, Nat.cast_zero]
      ring
    simp only [List.map_cons, List.sum_cons]
    rw [ih, e]
    ring

/-- The steps of a chain from a packed web have degree zero. -/
def isFree : List Step → ℕ → Bool
  | [], _ => true
  | s :: P, w => decide (s.cornerWeight (unpack w) 0 = -2 * ((s.m : ℤ) * s.m)) &&
      decide (s.cornerWeight (unpack w) 1 = 2 * ((s.m : ℤ) * (1 - s.m))) && stepThen s w (isFree P)

/-- **The degree of a chain**, checked in packed numbers. -/
theorem hasDegree_of_isFree (N : ℕ) : ∀ {P : List Step} {w : ℕ} {g : List ℕ}, unpack w = g →
    isFree P w = true → HasDegree N P g 0
  | [], _, _, _, _ => rfl
  | s :: P, w, _, rfl, h => by
    rw [isFree, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h₀, h₁⟩, h⟩ := h
    obtain ⟨w', e, h, -⟩ := of_stepThen h
    refine ⟨0, ?_, by
      rw [sub_zero]
      exact hasDegree_of_isFree N e.symm h⟩
    rw [cornerWeight_affine, h₀, h₁]
    ring

end BraidModel

namespace DrawnDiagram

/-- The turned pair, read off the two turns. -/
theorem PairTurns.toLinearMap_ab {p : ℕ} {D : DrawnDiagram} {hD : ∀ x, D.colour x = 1}
    {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings} {N : ℕ} {k : Type} [CommRing k]
    (P : PairTurns g N k) (o : Fin p → Fin 2) :
    (P.ab (hD := hD) o).toLinearMap =
      P.lower.turn (P.step o 2 (l := ![1, 0, 1, 1, 0]) (l' := ![1, 0, 0, 1, 0]) (by decide))
        (P.step_prs o) (PairTurns.val_middle o).2.2.1 (PairTurns.val_middle o).2.2.2 ∘ₗ
      P.upper.turn (P.step_pqs o) (P.step o 1 (l' := ![1, 0, 0, 1, 0]) (by decide))
        (PairTurns.val_middle o).2.1.1 (PairTurns.val_middle o).2.1.2 :=
  rfl

/-- Identified states are identified webs. -/
theorem toLinearMap_stateCast {D : DrawnDiagram} {N : ℕ} {z z' : D.State} (hz : z = z') :
    (stateCast N ℤ hz).toLinearMap =
      (webEquiv (N := N) (congrArg D.resolution hz)).toLinearMap := by
  subst hz
  rfl

namespace IsBraidWord

variable {p : ℕ} {D : DrawnDiagram} {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings}
  (h : D.IsBraidWord fun i => g (.inr i.castSucc)) (hD : ∀ x, D.colour x = 1) (N : ℕ)

/-- An identification after the map of a chain. -/
theorem webEquiv_comp_modelMap {c : Fin 4 → Fin D.numCrossings} (h : D.IsBraidWord c)
    (hD : D.IsUncoloured) {N : ℕ} (r : D.State) (s : Step) (P : List Step) {g : List ℕ}
    (hP : chainFits (s :: P) g = true) {Γ Γ' Γ'' : PlaneWeb}
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = Γ') (f : Γ' = Γ'') :
    (webEquiv (N := N) f).toLinearMap ∘ₗ h.modelMap hD N r s P hP e e' =
      h.modelMap hD N r s P hP e (e'.trans f) := by
  subst f
  exact webEquiv_comp rfl _

include h hD

/-- Chains of degree zero that go both ways are natural between corners of one shift. -/
theorem isNaturalPart_modelMap (l l' : Bool) {x y : BraidCorner} (s : Step) (P : List Step)
    {w : List ℕ} (hP : chainFits (s :: P) w = true) (hw : ∀ t ∈ s :: P, t.GoesBothWays)
    (hδ : BraidModel.HasDegree N (s :: P) w 0)
    (e : ∀ o, h.modelWeb hD (outerState hD g o) (isWeb_of_chainFits hP) =
      D.resolution (localState hD g o (x.choice (braidThree l))))
    (e' : ∀ o, h.modelWeb hD (outerState hD g o) (isWeb_lastWeb hP) =
      D.resolution (localState hD g o (y.choice (braidThree l'))))
    (hshift : ∀ o, D.stateShift N (localState hD g o (y.choice (braidThree l'))) =
      D.stateShift N (localState hD g o (x.choice (braidThree l))))
    {F : ∀ o, CornerSpace hD g (braidThree l) N ℤ o x →ₗ[SymPoly N ℤ]
      CornerSpace hD g (braidThree l') N ℤ o y}
    (hF : ∀ o, F o = h.modelMap hD N (outerState hD g o) s P hP (e o) (e' o)) :
    BraidCorner.IsNaturalPart (cubeFamily hD g (braidThree l) N ℤ)
      (cubeFamily hD g (braidThree l') N ℤ) (cubeStep hD g (braidThree l) N ℤ)
      (cubeStep hD g (braidThree l') N ℤ) F := by
  obtain rfl : F = fun o => h.modelMap hD N (outerState hD g o) s P hP (e o) (e' o) := funext hF
  exact h.isNaturalPart_of_isNaturalModel hD g (fun _ => rfl) N
    (h.isNaturalModel_modelMap (hD := hD) (hc := fun _ => rfl) (N := N)
      (hg₁ := isWeb_of_chainFits hP) (hg₂ := isWeb_lastWeb hP) s P hP hw hδ rfl rfl)
    e e' fun o => (hshift o).trans (sub_zero _).symm

variable (hpos : ∀ l i, D.IsPositive (g (.inr (braidThree l i))))
include hpos

omit h in
/-- The shifts at the tops. -/
theorem stateShift_tops (o : Fin p → Fin 2) (l l' : Bool) :
    D.stateShift N (localState hD g o (BraidCorner.abc.choice (braidThree l'))) =
      D.stateShift N (localState hD g o (BraidCorner.abc.choice (braidThree l))) := by
  cases l <;> cases l'
  exacts [rfl, stateShift_abc N (hpos true) (hpos false) o,
    (stateShift_abc N (hpos true) (hpos false) o).symm, rfl]

omit h hD hpos in
/-- The ways through the triple edges from one top to a top fit and have degree zero. -/
theorem programs_top : (∀ l, chainFits [tripleStep l, (tripleStep l).back]
      (stateWeb (topState l)) = true) ∧
    chainFits [tripleStep true, edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back]
      (stateWeb (topState true)) = true ∧
    chainFits [tripleStep false, (edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back,
      edgeStep 0, edgeStep 1, edgeStep 2, (edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back,
      (tripleStep true).back] (stateWeb (topState false)) = true ∧
    (∀ l, lastWeb [tripleStep l, (tripleStep l).back] (stateWeb (topState l)) =
      stateWeb (cornerState l .abc)) ∧
    lastWeb [tripleStep true, edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back]
      (stateWeb (topState true)) = stateWeb (cornerState false .abc) ∧
    lastWeb [tripleStep false, (edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back,
      edgeStep 0, edgeStep 1, edgeStep 2, (edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back,
      (tripleStep true).back] (stateWeb (topState false)) = stateWeb (cornerState true .abc) := by
  have h : ∀ l, leadsTo [tripleStep l, (tripleStep l).back] (packedState (topState l))
      (packedState (cornerState l .abc)) = true := by
    decide +kernel
  have A := leads_top (P := [tripleStep true, edgeStep 0, edgeStep 1, edgeStep 2,
    (tripleStep false).back]) (l := true) (l' := false) (x := .abc) (by decide +kernel)
  have B := leads_top (P := [tripleStep false, (edgeStep 2).back, (edgeStep 1).back,
    (edgeStep 0).back, edgeStep 0, edgeStep 1, edgeStep 2, (edgeStep 2).back, (edgeStep 1).back,
    (edgeStep 0).back, (tripleStep true).back]) (l := false) (l' := true) (x := .abc)
    (by decide +kernel)
  exact ⟨fun l => (leads_top (h l)).1, A.1, B.1, fun l => (leads_top (h l)).2, A.2, B.2⟩

omit hpos in
/-- Down and up at a top is natural. -/
theorem isNaturalPart_trip (l : Bool) :
    BraidCorner.IsNaturalPart (cubeFamily hD g (braidThree l) N ℤ)
      (cubeFamily hD g (braidThree l) N ℤ) (cubeStep hD g (braidThree l) N ℤ)
      (cubeStep hD g (braidThree l) N ℤ)
      fun o => h.tripleUp hD N o l ∘ₗ h.tripleDown hD N o l := by
  obtain ⟨f, -, -, w, -, -⟩ := programs_top
  have k : ∀ o, h.tripleUp hD N o l ∘ₗ h.tripleDown hD N o l =
      h.modelMap hD N (outerState hD g o) _ _ (f l)
        (h.modelWeb_corner hD o l .abc (by cases l <;> rfl) _)
        (h.modelWeb_corner hD o l .abc (w l) _) := fun o =>
    h.modelMap_comp_of_eq hD _ (tripleStep l) [] (tripleStep l).back []
      (chainFits_programs.1 l).1 (chainFits_programs.1 l).2.1 (f l) rfl _ _ _ _ _
  refine h.isNaturalPart_modelMap hD N l l _ _ (f l)
    (by cases l <;> decide +kernel) (hasDegree_of_isFree N (unpack_packedState _ ?_) ?_) _ _
    (fun o => rfl) k <;> cases l <;> decide +kernel

omit hpos in
/-- The way across from the first top is a chain. -/
theorem tripleUp_edge_tripleDown (o : Fin p → Fin 2) :
    h.tripleUp hD N o false ∘ₗ (h.tripleEdge hD N o).toLinearMap ∘ₗ h.tripleDown hD N o true =
      h.modelMap hD N (outerState hD g o) _ _ programs_top.2.1
        (h.modelWeb_corner hD o true .abc rfl _)
        (h.modelWeb_corner hD o false .abc programs_top.2.2.2.2.1 _) := by
  obtain ⟨hT, hA, eA, hB, eB⟩ := chainFits_programs
  have f₁ := programs_top.2.1
  have e := h.modelWeb_corner hD o true .abc rfl (isWeb_of_chainFits f₁)
  have hR := (chainFits_append (P := [tripleStep true, edgeStep 0, edgeStep 1, edgeStep 2])
    (Q := [(tripleStep false).back]) f₁).1
  rw [show (h.tripleEdge hD N o).toLinearMap ∘ₗ h.tripleDown hD N o true =
    h.modelMap hD N (outerState hD g o) _ _ hR e
      (h.modelWeb_congr hD _ eA _ (isWeb_tripleWeb false)) from
    h.modelMap_comp_of_eq hD _ _ [] _ _ (hT true).1 hA hR rfl _ _ _ _ _]
  exact h.modelMap_comp_of_eq hD _ _ _ _ [] hR (hT false).2.1 f₁ eA _ _ _ _ _

omit hpos in
/-- The way across from the second top is a chain. -/
theorem tripleUp_edge_symm_tripleDown (o : Fin p → Fin 2) :
    h.tripleUp hD N o true ∘ₗ (h.tripleEdge hD N o).symm.toLinearMap ∘ₗ
        h.tripleDown hD N o false =
      h.modelMap hD N (outerState hD g o) _ _ programs_top.2.2.1
        (h.modelWeb_corner hD o false .abc rfl _)
        (h.modelWeb_corner hD o true .abc programs_top.2.2.2.2.2 _) := by
  obtain ⟨hT, hA, eA, hB, eB⟩ := chainFits_programs
  have f₂ := programs_top.2.2.1
  have e := h.modelWeb_corner hD o false .abc rfl (isWeb_of_chainFits f₂)
  let t := tripleStep false
  let B : List Step := [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back]
  let A : List Step := [edgeStep 0, edgeStep 1, edgeStep 2]
  have r₃ := (chainFits_append (P := t :: (B ++ A ++ B)) (Q := [(tripleStep true).back]) f₂).1
  have r₂ := (chainFits_append (P := t :: (B ++ A)) (Q := B) r₃).1
  have r₁ := (chainFits_append (P := t :: B) (Q := A) r₂).1
  have z₁ : lastWeb (t :: B) (stateWeb (topState false)) = tripleWeb true := eB
  have z₂ : lastWeb (t :: (B ++ A)) (stateWeb (topState false)) = tripleWeb false :=
    (lastWeb_append (t :: B) A _).trans ((congrArg _ z₁).trans eA)
  have z₃ : lastWeb (t :: (B ++ A ++ B)) (stateWeb (topState false)) = tripleWeb true :=
    (lastWeb_append (t :: (B ++ A)) B _).trans ((congrArg _ z₂).trans eB)
  have eS : (h.tripleEdge hD N o).symm.toLinearMap =
      h.edgeMapBack hD N o ∘ₗ h.edgeMap hD N o ∘ₗ h.edgeMapBack hD N o := rfl
  rw [eS, LinearMap.comp_assoc, LinearMap.comp_assoc,
    show h.edgeMapBack hD N o ∘ₗ h.tripleDown hD N o false =
      h.modelMap hD N (outerState hD g o) _ _ r₁ e
        (h.modelWeb_congr hD _ z₁ _ (isWeb_tripleWeb true)) from
      h.modelMap_comp_of_eq hD _ _ [] _ _ (hT false).1 hB r₁ rfl _ _ _ _ _,
    show h.edgeMap hD N o ∘ₗ h.modelMap hD N (outerState hD g o) _ _ r₁
        e
        (h.modelWeb_congr hD _ z₁ _ (isWeb_tripleWeb true)) =
      h.modelMap hD N (outerState hD g o) _ _ r₂ e
        (h.modelWeb_congr hD _ z₂ _ (isWeb_tripleWeb false)) from
      h.modelMap_comp_of_eq hD _ _ _ _ _ r₁ hA r₂ z₁ _ _ _ _ _,
    show h.edgeMapBack hD N o ∘ₗ h.modelMap hD N (outerState hD g o) _ _ r₂
        e
        (h.modelWeb_congr hD _ z₂ _ (isWeb_tripleWeb false)) =
      h.modelMap hD N (outerState hD g o) _ _ r₃ e
        (h.modelWeb_congr hD _ z₃ _ (isWeb_tripleWeb true)) from
      h.modelMap_comp_of_eq hD _ _ _ _ _ r₂ hB r₃ z₂ _ _ _ _ _]
  exact h.modelMap_comp_of_eq hD _ _ _ _ [] r₃ (hT true).2.1 f₂ z₃ _ _ _ _ _

/-- The ways across are natural. -/
theorem isNaturalPart_across :
    BraidCorner.IsNaturalPart (cubeFamily hD g (braidThree true) N ℤ)
        (cubeFamily hD g (braidThree false) N ℤ) (cubeStep hD g (braidThree true) N ℤ)
        (cubeStep hD g (braidThree false) N ℤ)
        (fun o => h.tripleUp hD N o false ∘ₗ (h.tripleEdge hD N o).toLinearMap ∘ₗ
          h.tripleDown hD N o true) ∧
      BraidCorner.IsNaturalPart (cubeFamily hD g (braidThree false) N ℤ)
        (cubeFamily hD g (braidThree true) N ℤ) (cubeStep hD g (braidThree false) N ℤ)
        (cubeStep hD g (braidThree true) N ℤ)
        fun o => h.tripleUp hD N o true ∘ₗ (h.tripleEdge hD N o).symm.toLinearMap ∘ₗ
          h.tripleDown hD N o false := by
  obtain ⟨-, f₁, f₂, -, -, -⟩ := programs_top
  exact ⟨h.isNaturalPart_modelMap hD N true false _ _ f₁ (by decide +kernel)
      (hasDegree_of_isFree N (unpack_packedState 7 (by decide)) (by decide +kernel)) _ _
      (fun o => stateShift_tops hD N hpos o true false) (h.tripleUp_edge_tripleDown hD N),
    h.isNaturalPart_modelMap hD N false true _ _ f₂ (by decide +kernel)
      (hasDegree_of_isFree N (unpack_packedState 14 (by decide)) (by decide +kernel)) _ _
      (fun o => stateShift_tops hD N hpos o false true)
      (h.tripleUp_edge_symm_tripleDown hD N)⟩

set_option maxRecDepth 4000 in
open BraidCorner in
/-- **The steps from the tops to the shared pair agree.** -/
theorem step_shared (o : Fin p → Fin 2) :
    cubeMap N ℤ (hpos false) (show IsDrop 2 abc ab by decide) ∘ₗ h.tripleUp hD N o false ∘ₗ
        h.edgeMap hD N o =
      (PairTurns.bc hD g N ℤ o).toLinearMap ∘ₗ
        cubeMap N ℤ (hpos true) (show IsDrop 0 abc bc by decide) ∘ₗ h.tripleUp hD N o true := by
  obtain ⟨⟨fL, hag⟩, -⟩ := edgeStep_spec
  obtain ⟨hT, hA, eA, -, -⟩ := chainFits_programs
  obtain ⟨hR, w₄⟩ := leads_triple (P := [(tripleStep true).back, dropStep 0]) (l := true)
    (l' := true) (x := .bc) (by decide +kernel)
  obtain ⟨w₁, w₂, w₃⟩ : lastWeb [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back]
        (tripleWeb true) = stateWeb (cornerState false abc) ∧
      lastWeb [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back, dropStep 3]
        (tripleWeb true) = stateWeb (cornerState false ab) ∧
      lastWeb [(tripleStep true).back] (tripleWeb true) = stateWeb (cornerState true abc) := by
    refine ⟨(leads_triple ?_).2, (leads_triple ?_).2, (leads_triple ?_).2⟩ <;> decide +kernel
  have hL := chainFits_append (P := [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back])
    (Q := [dropStep 3]) fL
  have hR' := chainFits_append (P := [(tripleStep true).back]) (Q := [dropStep 0]) hR
  have eT := h.modelWeb_corner hD o false abc w₁ (isWeb_lastWeb hL.1)
  have eB := h.modelWeb_corner hD o false ab w₂ (isWeb_lastWeb fL)
  have eT' := h.modelWeb_corner hD o true abc w₃ (isWeb_lastWeb hR'.1)
  have eB' := h.modelWeb_corner hD o true bc w₄ (isWeb_lastWeb hR)
  have k : cubeMap N ℤ (hpos false) (show IsDrop 2 abc ab by decide) ∘ₗ
      h.tripleUp hD N o false ∘ₗ h.edgeMap hD N o =
      h.modelMap hD N (outerState hD g o) _ _ fL rfl eB := by
    rw [show h.tripleUp hD N o false ∘ₗ h.edgeMap hD N o =
      h.modelMap hD N (outerState hD g o) _ _ hL.1 rfl eT from
        h.modelMap_comp_of_eq hD _ _ _ _ [] hA (hT false).2.1 hL.1 eA _ _ _ _ _,
      h.cubeMap_eq_modelMap hD N o false (hpos false) (j := 3) rfl
        (show IsDrop 2 abc ab by decide) hL.2 eT eB]
    exact h.modelMap_comp hD _ (edgeStep 0) [edgeStep 1, edgeStep 2, (tripleStep false).back]
      (dropStep 3) [] fL rfl eT eB
  have k' : cubeMap N ℤ (hpos true) (show IsDrop 0 abc bc by decide) ∘ₗ h.tripleUp hD N o true =
      h.modelMap hD N (outerState hD g o) _ _ hR rfl eB' := by
    rw [h.cubeMap_eq_modelMap hD N o true (hpos true) (j := 0) rfl
      (show IsDrop 0 abc bc by decide) hR'.2 eT' eB']
    exact h.modelMap_comp hD _ (tripleStep true).back [] (dropStep 0) [] hR rfl eT' eB'
  have hst := congrArg (localState hD g o) PairTurns.choice_eq.1
  have kb : (webEquiv (N := N) (congrArg D.resolution hst)).toLinearMap ∘ₗ
      cubeMap N ℤ (hpos true) (show IsDrop 0 abc bc by decide) ∘ₗ h.tripleUp hD N o true =
      h.modelMap hD N (outerState hD g o) _ _ hR rfl (eB'.trans (congrArg D.resolution hst)) := by
    rw [k']
    exact webEquiv_comp_modelMap h hD _ _ _ hR rfl eB' (congrArg D.resolution hst)
  rw [k, PairTurns.bc, toLinearMap_stateCast, kb]
  exact h.modelMap_eq_of_agree hD _ _ _ _ _ fL hR hag (w₄.trans w₂.symm)
    (exists_back_of_subset (by decide +kernel)) (exists_back_of_subset (by decide +kernel)) _ _ _

/-- A turn at a state where its section is used is a chain. -/
theorem turn_eq_modelMap (o : Fin p → Fin 2) (l : Bool) {s : ℕ} (hs : s ∈ sectionStates l)
    {l₁ : Fin 5 → Fin 2}
    (hl : ∀ A : Fin 5, (l₁ A : ℕ) = if hasBit (riseState l s) A.val then 1 else 0) (h4 : l₁ 4 = 0)
    {j : Fin 4} (hij : braidThree l 0 = j.castSucc) {z' z'' : D.State}
    (u : D.IsStepAt (g (.inr (braidThree l 2))) (localState hD g o l₁) z')
    (u' : D.IsStepAt (g (.inr (braidThree l 0))) (localState hD g o l₁) z'')
    (ha : (localState hD g o l₁ (g (.inr (braidThree l 0))) : ℕ) = 1)
    (hb : (localState hD g o l₁ (g (.inr (braidThree l 1))) : ℕ) = 0)
    {g' : List ℕ} (eg : g' = stateWeb s)
    (hP : chainFits [⟨riseWalk (lastCrossing l), 1, false⟩, digonStep l, (digonStep l).back,
      dropStep j] g' = true)
    (e : h.modelWeb hD (outerState hD g o) (isWeb_of_chainFits hP) = D.resolution z')
    (e' : h.modelWeb hD (outerState hD g o) (isWeb_lastWeb hP) = D.resolution z'') :
    ((h.triangle l).naturalSection N hD (hpos l 2)).turn u u' ha hb =
      h.modelMap hD N (outerState hD g o) _ _ hP e e' := by
  have hS := chainFits_append (P := sectionSteps l) (Q := [dropStep j]) hP
  have hlt : riseState l s < 16 := by cases l <;> fin_cases hs <;> decide
  have e₁ := h.modelWeb_localState (fun _ => rfl) hD o hlt
    ((congrArg (lastWeb (sectionSteps l)) eg).trans (sectionSteps_spec l s hs).2.2.1)
    (isWeb_lastWeb hS.1) hl h4
  have hp := hpos l 0
  have step : StateSpace.foamMap N ℤ (D.stepFoam u') =
      h.modelMap hD N (outerState hD g o) _ [] hS.2 e₁ e' := by
    revert u' hp
    rw [hij]
    exact fun u' hp => h.foamMap_eq_modelMap hD _ hp u' hS.2 e₁ e'
  rw [NaturalSection.turn, step,
    h.naturalSection_G_eq_modelMap hD N o l (hpos l 2) hs hl h4 u ha hb eg hS.1 e e₁]
  exact h.modelMap_comp hD _ _ _ (dropStep j) [] hP e e₁ e'

set_option maxRecDepth 4000 in
open BraidCorner in
/-- **The steps from the tops to the turned pair agree.** -/
theorem step_turned (o : Fin p → Fin 2) :
    cubeMap N ℤ (hpos false) (show IsDrop 0 abc bc by decide) ∘ₗ h.tripleUp hD N o false ∘ₗ
        h.edgeMap hD N o =
      ((pairTurns hD g N (hpos true) (hpos false) (h.triangle true) (h.triangle false)).ab
          o).toLinearMap ∘ₗ
        cubeMap N ℤ (hpos true) (show IsDrop 2 abc ab by decide) ∘ₗ h.tripleUp hD N o true := by
  obtain ⟨-, fL, fR, hag⟩ := edgeStep_spec
  obtain ⟨hT, hA, eA, -, -⟩ := chainFits_programs
  let b := (tripleStep true).back
  let rQ : Step := ⟨riseWalk 3, 1, false⟩
  let rP : Step := ⟨riseWalk 2, 1, false⟩
  let cQ := digonStep false
  let cP := digonStep true
  have hR : chainFits [b, dropStep 2, rQ, cQ, cQ.back, dropStep 1, rP, cP, cP.back, dropStep 0]
      (tripleWeb true) = true := fR
  have h₂ := chainFits_append (P := [b, dropStep 2, rQ, cQ, cQ.back, dropStep 1])
    (Q := [rP, cP, cP.back, dropStep 0]) hR
  have h₁ := chainFits_append (P := [b, dropStep 2]) (Q := [rQ, cQ, cQ.back, dropStep 1]) h₂.1
  have h₀ := chainFits_append (P := [b]) (Q := [dropStep 2]) h₁.1
  have hL := chainFits_append (P := [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back])
    (Q := [dropStep 1]) fL
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ : lastWeb [edgeStep 0, edgeStep 1, edgeStep 2,
        (tripleStep false).back] (tripleWeb true) = stateWeb (cornerState false abc) ∧
      lastWeb [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back, dropStep 1]
        (tripleWeb true) = stateWeb (cornerState false bc) ∧
      lastWeb [b] (tripleWeb true) = stateWeb (cornerState true abc) ∧
      lastWeb [b, dropStep 2] (tripleWeb true) = stateWeb (cornerState true ab) ∧
      lastWeb [b, dropStep 2, rQ, cQ, cQ.back, dropStep 1] (tripleWeb true) = stateWeb 9 ∧
      lastWeb [b, dropStep 2, rQ, cQ, cQ.back, dropStep 1, rP, cP, cP.back, dropStep 0]
        (tripleWeb true) = stateWeb (cornerState false bc) := by
    refine ⟨(leads_triple ?_).2, (leads_triple ?_).2, (leads_triple ?_).2, (leads_triple ?_).2,
      (leads_of_unpack (unpack_packedTriple true) (unpack_packedState 9 (by decide)) ?_).2,
      (leads_triple ?_).2⟩ <;> decide +kernel
  have eT := h.modelWeb_corner hD o false abc w₁ (isWeb_lastWeb hL.1)
  have eB := h.modelWeb_corner hD o false bc w₂ (isWeb_lastWeb fL)
  have eT' := h.modelWeb_corner hD o true abc w₃ (isWeb_lastWeb h₀.1)
  have e₃ := h.modelWeb_corner hD o true ab w₄ (isWeb_lastWeb h₁.1)
  have e₉ := h.modelWeb_localState (l := ![1, 0, 0, 1, 0]) (fun _ => rfl) hD o (by decide) w₅
    (isWeb_lastWeb h₂.1) (by decide) rfl
  have eR := h.modelWeb_corner hD o false bc w₆ (isWeb_lastWeb hR)
  have k : cubeMap N ℤ (hpos false) (show IsDrop 0 abc bc by decide) ∘ₗ
      h.tripleUp hD N o false ∘ₗ h.edgeMap hD N o =
      h.modelMap hD N (outerState hD g o) _ _ fL rfl eB := by
    rw [show h.tripleUp hD N o false ∘ₗ h.edgeMap hD N o =
      h.modelMap hD N (outerState hD g o) _ _ hL.1 rfl eT from
        h.modelMap_comp_of_eq hD _ _ _ _ [] hA (hT false).2.1 hL.1 eA _ _ _ _ _,
      h.cubeMap_eq_modelMap hD N o false (hpos false) (j := 1) rfl
        (show IsDrop 0 abc bc by decide) hL.2 eT eB]
    exact h.modelMap_comp hD _ (edgeStep 0) [edgeStep 1, edgeStep 2, (tripleStep false).back]
      (dropStep 1) [] fL rfl eT eB
  have k₀ : cubeMap N ℤ (hpos true) (show IsDrop 2 abc ab by decide) ∘ₗ h.tripleUp hD N o true =
      h.modelMap hD N (outerState hD g o) _ _ h₁.1 rfl e₃ := by
    rw [h.cubeMap_eq_modelMap hD N o true (hpos true) (j := 2) rfl
      (show IsDrop 2 abc ab by decide) h₀.2 eT' e₃]
    exact h.modelMap_comp hD _ b [] (dropStep 2) [] h₁.1 rfl eT' e₃
  set P := pairTurns hD g N (hpos true) (hpos false) (h.triangle true) (h.triangle false) with hP
  have u₁ := P.step (hD := hD) o 1 (l := ![1, 1, 0, 1, 0]) (l' := ![1, 0, 0, 1, 0]) (by decide)
  have u₂ := P.step (hD := hD) o 2 (l := ![1, 0, 1, 1, 0]) (l' := ![1, 0, 0, 1, 0]) (by decide)
  have k₁ : P.upper.turn (P.step_pqs o) u₁ (PairTurns.val_middle o).2.1.1
      (PairTurns.val_middle o).2.1.2 ∘ₗ h.modelMap hD N (outerState hD g o) _ _ h₁.1 rfl e₃ =
      h.modelMap hD N (outerState hD g o) _ _ h₂.1 rfl e₉ := by
    refine (congrArg (fun f => f ∘ₗ h.modelMap hD N (outerState hD g o) _ _ h₁.1 rfl e₃)
      (h.turn_eq_modelMap hD N hpos o false (s := 3) (by decide) (by decide) rfl
        (j := 1) rfl (P.step_pqs o) u₁ _ _ w₄ h₁.2 e₃
        (h.modelWeb_append hD _ (P := [b, dropStep 2]) h₂.1 e₉))).trans ?_
    exact h.modelMap_comp hD _ b [dropStep 2] rQ [cQ, cQ.back, dropStep 1] h₂.1 rfl e₃ e₉
  have k₂ : P.lower.turn u₂ (P.step_prs o) (PairTurns.val_middle o).2.2.1
      (PairTurns.val_middle o).2.2.2 ∘ₗ h.modelMap hD N (outerState hD g o) _ _ h₂.1 rfl e₉ =
      h.modelMap hD N (outerState hD g o) _ _ hR rfl eR := by
    refine (congrArg (fun f => f ∘ₗ h.modelMap hD N (outerState hD g o) _ _ h₂.1 rfl e₉)
      (h.turn_eq_modelMap hD N hpos o true (s := 9) (by decide) (by decide) rfl
        (j := 0) rfl u₂ (P.step_prs o) _ _ w₅ h₂.2 e₉
        (h.modelWeb_append hD _ (P := [b, dropStep 2, rQ, cQ, cQ.back, dropStep 1]) hR
          eR))).trans ?_
    exact h.modelMap_comp hD _ b [dropStep 2, rQ, cQ, cQ.back, dropStep 1] rP
      [cP, cP.back, dropStep 0] hR rfl e₉ eR
  rw [k, k₀, PairTurns.toLinearMap_ab, LinearMap.comp_assoc, k₁, k₂]
  exact h.modelMap_eq_of_agree hD _ _ _ _ _ fL hR hag (w₆.trans w₂.symm)
    (exists_back_of_subset (by decide +kernel)) (exists_back_of_subset (by decide +kernel)) _ _ _

set_option maxRecDepth 4000 in
/-- **The ways through the triple edges.** -/
noncomputable def topPair :
    BraidCube.TopPair (cubeFamily hD g (braidThree true) N ℤ)
      (cubeFamily hD g (braidThree false) N ℤ) (cubeStep hD g (braidThree true) N ℤ)
      (cubeStep hD g (braidThree false) N ℤ)
      (IsBraidTriangle.cubeSplitting N hD g (braidThree true) (hpos true) (h.triangle true)).cube
      (IsBraidTriangle.cubeSplitting N hD g (braidThree false) (hpos false) (h.triangle false)).cube
      (fun o => h.TripleSpace hD N o true) fun o => h.TripleSpace hD N o false where
  fst o := h.topTrip hD N hpos o true
  snd o := h.topTrip hD N hpos o false
  edge o := h.tripleEdge hD N o
  natural_fst := h.isNaturalPart_trip hD N true
  natural_snd := h.isNaturalPart_trip hD N false
  natural_across := (h.isNaturalPart_across hD N hpos).1
  natural_back := (h.isNaturalPart_across hD N hpos).2

set_option maxRecDepth 4000 in
/-- **The steps from the tops agree** with the turns. -/
theorem stepsAgree_topPair :
    (h.topPair hD N hpos).StepsAgree
      (pairTurns hD g N (hpos true) (hpos false) (h.triangle true) (h.triangle false)).ab
      (PairTurns.bc hD g N ℤ) :=
  ⟨h.step_turned hD N hpos, h.step_shared hD N hpos⟩

end IsBraidWord

end DrawnDiagram

end GlFoam
