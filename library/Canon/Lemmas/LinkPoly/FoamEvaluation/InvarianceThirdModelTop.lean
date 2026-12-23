/-
The ways through the triple edges of the two cubes of a third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelCorners
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelKernel
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelNatural
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelRelations
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPairTriangles
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdTop

/-!
# The tops of the cubes through the triple edges

Among five local crossings the first four form the braid word `1 2 1 2`.  A step of the model leads
from the top of each cube to the web with a triple edge and back, and three steps join the two such
webs.  What comes up lies in the kernel at the top and the step down tells the vectors of the kernel
apart.

* `GlFoam.DrawnDiagram.IsBraidWord.tripleDown`, `GlFoam.DrawnDiagram.IsBraidWord.tripleUp`,
  `GlFoam.DrawnDiagram.IsBraidWord.topTrip`: the ways down and up.
* `GlFoam.DrawnDiagram.IsBraidWord.tripleEdge`: the isomorphism of the triple edges.
-/

namespace GlFoam

open BraidModel

set_option maxSynthPendingDepth 3

/-- The crossings of the lower cube, or of the upper one. -/
abbrev braidThree (l : Bool) : Fin 3 ↪ Fin 5 :=
  if l then lowerThree else upperThree

/-- Two maps that compose to an involution, on a vector. -/
theorem apply_of_comp_comp_eq_id {R A B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] {f : A →ₗ[R] B} {g : B →ₗ[R] A}
    (h : (g ∘ₗ f) ∘ₗ g ∘ₗ f = LinearMap.id) (x : A) : g (f (g (f x))) = x :=
  LinearMap.congr_fun h x

namespace BraidModel

/-- The state of a corner of one of the cubes. -/
def cornerState (l : Bool) (x : BraidCorner) : ℕ :=
  ((x.mask 0).val + 2 * (x.mask 1).val + 4 * (x.mask 2).val) * if l then 1 else 2

/-- The packed web at a corner. -/
theorem unpack_corner (l : Bool) (x : BraidCorner) :
    unpack (packedState (cornerState l x)) = stateWeb (cornerState l x) :=
  unpack_packedState _ (by cases l <;> cases x <;> decide)

/-- A chain from a triple edge to a corner, checked in packed numbers. -/
theorem leads_triple {P : List Step} {l l' : Bool} {x : BraidCorner}
    (h : leadsTo P (packedTriple l) (packedState (cornerState l' x)) = true) :
    chainFits P (tripleWeb l) = true ∧ lastWeb P (tripleWeb l) = stateWeb (cornerState l' x) :=
  leads_of_unpack (unpack_packedTriple l) (unpack_corner l' x) h

/-- A chain from a top to a corner, checked in packed numbers. -/
theorem leads_top {P : List Step} {l l' : Bool} {x : BraidCorner}
    (h : leadsTo P (packedState (topState l)) (packedState (cornerState l' x)) = true) :
    chainFits P (stateWeb (topState l)) = true ∧
      lastWeb P (stateWeb (topState l)) = stateWeb (cornerState l' x) :=
  leads_of_unpack (unpack_packedState _ (by cases l <;> decide)) (unpack_corner l' x) h

end BraidModel

namespace DrawnDiagram

/-- The state of an outer choice with all local crossings smoothed. -/
noncomputable abbrev outerState {p q : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
    (g : Fin p ⊕ Fin q ≃ Fin D.numCrossings) (o : Fin p → Fin 2) : D.State :=
  splitState hD g (o, fun _ => 0)

open BraidCorner in
/-- A way down from the top of a cube and up again, read off the splitting. -/
def CubeSplitting.topTrip {p q : ℕ} {D : DrawnDiagram} {hD : ∀ x, D.colour x = 1}
    {e : Fin p ⊕ Fin q ≃ Fin D.numCrossings} {ι : Fin 3 ↪ Fin q} {N : ℕ} {k : Type} [CommRing k]
    {hpos : ∀ i, D.IsPositive (e (.inr (ι i)))} (S : CubeSplitting (hD := hD) N k hpos)
    (o : Fin p → Fin 2) {E : Type} [AddCommGroup E] [Module (SymPoly N k) E]
    (down : CornerSpace hD e ι N k o abc →ₗ[SymPoly N k] E)
    (up : E →ₗ[SymPoly N k] CornerSpace hD e ι N k o abc)
    (hup : ∀ v, S.H o (cubeMap N k hpos (show IsDrop 1 abc ac by decide) (up v)) = 0)
    (hsq : ∀ v, down (up (down (up v))) = v)
    (hzero : ∀ x, S.H o (cubeMap N k hpos (show IsDrop 1 abc ac by decide) x) = 0 →
      down x = 0 → x = 0) : BraidCube.TopTrip (S.cube o) E :=
  ⟨down, up, hup, hsq, hzero⟩

/-- The upper part of the splitting of a triangle. -/
theorem IsBraidTriangle.cubeSplitting_H {p q : ℕ} {D : DrawnDiagram} {hD : ∀ x, D.colour x = 1}
    {e : Fin p ⊕ Fin q ≃ Fin D.numCrossings} {ι : Fin 3 ↪ Fin q} {N : ℕ} {l : Bool}
    (hpos : ∀ i, D.IsPositive (e (.inr (ι i))))
    (ht : D.IsBraidTriangle l fun i => e (.inr (ι i))) (o : Fin p → Fin 2) :
    (IsBraidTriangle.cubeSplitting N hD e ι hpos ht).H o =
      (cubeMiddle (N := N) hD e ι hpos ht o).upper :=
  rfl

namespace IsBraidWord

/-- **Maps of chains compose**, the second chain from any list equal to the end of the first. -/
theorem modelMap_comp_of_eq {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings}
    (h : D.IsBraidWord c) (hD : D.IsUncoloured) {N : ℕ} (r : D.State) (s : Step) (P : List Step)
    (t : Step) (Q : List Step) {g g' : List ℕ} (hP : chainFits (s :: P) g = true)
    (hQ : chainFits (t :: Q) g' = true) (hR : chainFits (s :: (P ++ t :: Q)) g = true)
    (eg : lastWeb (s :: P) g = g') {Γ Γ' Γ'' : PlaneWeb}
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = Γ')
    (f' : h.modelWeb hD r (isWeb_of_chainFits hQ) = Γ')
    (f'' : h.modelWeb hD r (isWeb_lastWeb hQ) = Γ'')
    (e'' : h.modelWeb hD r (isWeb_lastWeb hR) = Γ'') :
    h.modelMap hD N r t Q hQ f' f'' ∘ₗ h.modelMap hD N r s P hP e e' =
      h.modelMap hD N r s (P ++ t :: Q) hR e e'' := by
  subst eg
  exact h.modelMap_comp hD r s P t Q hR e e' e''

variable {p : ℕ} {D : DrawnDiagram} {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings}
  (h : D.IsBraidWord fun i => g (.inr i.castSucc)) (hD : ∀ x, D.colour x = 1) (N : ℕ)

include h

/-- The two triangles of the word. -/
theorem triangle (l : Bool) : D.IsBraidTriangle l fun i => g (.inr (braidThree l i)) := by
  cases l
  · convert h.second using 1
    funext i
    fin_cases i <;> rfl
  · convert h.first using 1
    funext i
    fin_cases i <;> rfl

/-- The digons are those of the triangles. -/
theorem edgeWalk_triangle (l : Bool) :
    D.edgeWalk (fun i : Fin 4 => g (.inr i.castSucc)) (digonStep l).walk =
      D.localWalk (fun i => g (.inr (braidThree l i))) (digonWalk l) := by
  cases l
  · rw [h.edgeWalk_digonStep.2]
    congr 1
    funext i
    fin_cases i <;> rfl
  · rw [h.edgeWalk_digonStep.1]
    congr 1
    funext i
    fin_cases i <;> rfl

include hD

/-- **A corner of a cube** is a web of the model. -/
theorem modelWeb_corner (o : Fin p → Fin 2) (l : Bool) (x : BraidCorner) {g' : List ℕ}
    (e : g' = stateWeb (cornerState l x)) (hg : isWeb g' = true) :
    h.modelWeb hD (outerState hD g o) hg =
      D.resolution (localState hD g o (x.choice (braidThree l))) := by
  refine h.modelWeb_localState (fun _ => rfl) hD o ?_ e hg ?_ ?_
  · cases l <;> cases x <;> decide
  · cases l <;> cases x <;>
      simp only [Bool.false_eq_true, if_false, if_true, braidThree, BraidCorner.choice_lowerThree,
        BraidCorner.choice_upperThree] <;> decide
  · exact BraidCorner.choice_of_forall_ne _ x (by cases l <;> decide)

/-- The steps down of the cubes are chains. -/
theorem cubeMap_eq_modelMap (o : Fin p → Fin 2) (l : Bool)
    (hpos : ∀ i, D.IsPositive (g (.inr (braidThree l i)))) {i : Fin 3} {j : Fin 4}
    (hij : braidThree l i = j.castSucc) {x y : BraidCorner} (hxy : BraidCorner.IsDrop i x y)
    {g' : List ℕ} (hP : chainFits [dropStep j] g' = true)
    (e : h.modelWeb hD (outerState hD g o) (isWeb_of_chainFits hP) =
      D.resolution (localState hD g o (x.choice (braidThree l))))
    (e' : h.modelWeb hD (outerState hD g o) (isWeb_lastWeb hP) =
      D.resolution (localState hD g o (y.choice (braidThree l)))) :
    cubeMap N ℤ hpos (hD := hD) (o := o) hxy =
      h.modelMap hD N (outerState hD g o) _ [] hP e e' := by
  have u := isStepAt_drop (hD := hD) (o := o) hpos hxy
  have hp := hpos i
  show StateSpace.foamMap N ℤ (D.stepFoam u) = _
  revert u hp
  rw [hij]
  exact fun u hp => h.foamMap_eq_modelMap hD _ hp u hP e e'

/-- The natural sections at the states where they are used are chains. -/
theorem naturalSection_G_eq_modelMap (o : Fin p → Fin 2) (l : Bool)
    (hpos : D.IsPositive (g (.inr (braidThree l 2)))) {s : ℕ} (hs : s ∈ sectionStates l)
    {l₁ : Fin 5 → Fin 2}
    (hl : ∀ A : Fin 5, (l₁ A : ℕ) = if hasBit (riseState l s) A.val then 1 else 0) (h4 : l₁ 4 = 0)
    {z' : D.State} (u : D.IsStepAt (g (.inr (braidThree l 2))) (localState hD g o l₁) z')
    (ha : (localState hD g o l₁ (g (.inr (braidThree l 0))) : ℕ) = 1)
    (hb : (localState hD g o l₁ (g (.inr (braidThree l 1))) : ℕ) = 0)
    {g' : List ℕ} (eg : g' = stateWeb s) (hP : chainFits (sectionSteps l) g' = true)
    (e : h.modelWeb hD (outerState hD g o) (isWeb_of_chainFits hP) = D.resolution z')
    (e' : h.modelWeb hD (outerState hD g o) (isWeb_lastWeb hP) =
      D.resolution (localState hD g o l₁)) :
    ((h.triangle l).naturalSection N hD hpos).G u ha hb =
      h.modelMap hD N (outerState hD g o) _ _ hP e e' := by
  subst eg
  obtain ⟨-, h₁, -, h₂, h₃, h₄⟩ := sectionSteps_spec l s hs
  exact h.naturalSection_eq_modelMap hD _ (h.triangle l) (h.edgeWalk_triangle l)
    (by cases l <;> rfl) (by cases l <;> fin_cases hs <;> decide)
    (h.modelState_localState (fun _ => rfl) hD o hl h4) h₁ hP h₂ h₄ h₃ hpos u ha hb e e'

section Trip

omit hD

omit h in
/-- The web with the triple edge of a triangle. -/
theorem isWeb_tripleWeb (l : Bool) : isWeb (tripleWeb l) = true :=
  isWeb_lastWeb (chainFits_programs.1 l).1

include hD

/-- The state space at the triple edge. -/
abbrev TripleSpace (o : Fin p → Fin 2) (l : Bool) : Type :=
  StateSpace N ℤ (h.modelWeb hD (outerState hD g o) (isWeb_tripleWeb l))

/-- Down from the top to the triple edge. -/
noncomputable def tripleDown (o : Fin p → Fin 2) (l : Bool) :
    CornerSpace hD g (braidThree l) N ℤ o .abc →ₗ[SymPoly N ℤ] h.TripleSpace hD N o l :=
  h.modelMap hD N (outerState hD g o) _ [] (chainFits_programs.1 l).1
    (h.modelWeb_corner hD o l .abc (by cases l <;> rfl) _) rfl

/-- Up from the triple edge to the top. -/
noncomputable def tripleUp (o : Fin p → Fin 2) (l : Bool) :
    h.TripleSpace hD N o l →ₗ[SymPoly N ℤ] CornerSpace hD g (braidThree l) N ℤ o .abc :=
  h.modelMap hD N (outerState hD g o) _ [] (chainFits_programs.1 l).2.1 rfl
    (h.modelWeb_corner hD o l .abc ((chainFits_programs.1 l).2.2.1.trans (by cases l <;> rfl)) _)

/-- From the first triple edge to the second. -/
noncomputable def edgeMap (o : Fin p → Fin 2) :
    h.TripleSpace hD N o true →ₗ[SymPoly N ℤ] h.TripleSpace hD N o false :=
  h.modelMap hD N (outerState hD g o) _ _ chainFits_programs.2.1 rfl
    (h.modelWeb_congr hD _ chainFits_programs.2.2.1 _ _)

/-- From the second triple edge to the first. -/
noncomputable def edgeMapBack (o : Fin p → Fin 2) :
    h.TripleSpace hD N o false →ₗ[SymPoly N ℤ] h.TripleSpace hD N o true :=
  h.modelMap hD N (outerState hD g o) _ _ chainFits_programs.2.2.2.1 rfl
    (h.modelWeb_congr hD _ chainFits_programs.2.2.2.2 _ _)

omit h hD in
/-- The chains of the programs go against some edge. -/
theorem exists_back_of_subset {P : List Step}
    (hP : ∀ t ∈ P, t.walk.any fun x => !x.2) : ∀ t ∈ P, ∃ x ∈ t.walk, x.2 = false := fun t ht => by
  simpa using List.any_eq_true.1 (hP t ht)

/-- Down and up again. -/
theorem tripleDown_tripleUp (o : Fin p → Fin 2) (l : Bool) :
    h.tripleDown hD N o l ∘ₗ h.tripleUp hD N o l =
      h.modelMap hD N (outerState hD g o) _ _ (isRoundTrip_tripleStep l).1 rfl
        (h.modelWeb_congr hD _
          (congrArg (tripleStep l).web ((chainFits_programs.1 l).2.2.1)) _ _) :=
  h.modelMap_comp_of_eq hD _ (tripleStep l).back [] (tripleStep l) []
    (chainFits_programs.1 l).2.1 (chainFits_programs.1 l).1 (isRoundTrip_tripleStep l).1
    (chainFits_programs.1 l).2.2.1 _ _ _ _ _

/-- Down and up twice is the identity. -/
theorem tripleDown_tripleUp_sq (o : Fin p → Fin 2) (l : Bool) (v : h.TripleSpace hD N o l) :
    h.tripleDown hD N o l (h.tripleUp hD N o l (h.tripleDown hD N o l (h.tripleUp hD N o l v))) =
      v := by
  refine apply_of_comp_comp_eq_id ?_ v
  rw [h.tripleDown_tripleUp]
  exact h.modelMap_comp_self hD _ _ _ (isRoundTrip_tripleStep l).1 (isRoundTrip_tripleStep l).2
    (exists_back_of_subset (by cases l <;> decide +kernel)) _ _

/-- The way between the triple edges and the way back are inverse up to a sign. -/
theorem edgeMap_sq (o : Fin p → Fin 2) :
    (∀ x, h.edgeMapBack hD N o (h.edgeMap hD N o (h.edgeMapBack hD N o (h.edgeMap hD N o x))) = x) ∧
      ∀ y, h.edgeMap hD N o (h.edgeMapBack hD N o
        (h.edgeMap hD N o (h.edgeMapBack hD N o y))) = y := by
  obtain ⟨-, hA, eA, hB, eB⟩ := chainFits_programs
  obtain ⟨⟨f₁, r₁⟩, f₂, r₂⟩ := isRoundTrip_edgeStep
  have e₁ : lastWeb [edgeStep 0, edgeStep 1, edgeStep 2, (edgeStep 2).back, (edgeStep 1).back,
      (edgeStep 0).back] (tripleWeb true) = tripleWeb true :=
    (lastWeb_append [edgeStep 0, edgeStep 1, edgeStep 2] _ _).trans
      ((congrArg _ eA).trans eB)
  have e₂ : lastWeb [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back, edgeStep 0,
      edgeStep 1, edgeStep 2] (tripleWeb false) = tripleWeb false :=
    (lastWeb_append [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back] _ _).trans
      ((congrArg _ eB).trans eA)
  have b₁ := exists_back_of_subset (P := [edgeStep 0, edgeStep 1, edgeStep 2, (edgeStep 2).back,
    (edgeStep 1).back, (edgeStep 0).back]) (by decide +kernel)
  have b₂ := exists_back_of_subset (P := [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back,
    edgeStep 0, edgeStep 1, edgeStep 2]) (by decide +kernel)
  have k₁ : h.edgeMapBack hD N o ∘ₗ h.edgeMap hD N o =
      h.modelMap hD N (outerState hD g o) _ _ f₁ rfl
        (h.modelWeb_congr hD _ e₁ _ (isWeb_tripleWeb true)) :=
    h.modelMap_comp_of_eq hD _ _ _ _ _ hA hB f₁ eA _ _ _ _ _
  have k₂ : h.edgeMap hD N o ∘ₗ h.edgeMapBack hD N o =
      h.modelMap hD N (outerState hD g o) _ _ f₂ rfl
        (h.modelWeb_congr hD _ e₂ _ (isWeb_tripleWeb false)) :=
    h.modelMap_comp_of_eq hD _ _ _ _ _ hB hA f₂ eB _ _ _ _ _
  refine ⟨apply_of_comp_comp_eq_id ?_, apply_of_comp_comp_eq_id ?_⟩
  · rw [k₁]
    exact h.modelMap_comp_self hD _ _ _ f₁ r₁ b₁ _ _
  · rw [k₂]
    exact h.modelMap_comp_self hD _ _ _ f₂ r₂ b₂ _ _

/-- The isomorphism of the triple edges. -/
noncomputable def tripleEdge (o : Fin p → Fin 2) :
    h.TripleSpace hD N o true ≃ₗ[SymPoly N ℤ] h.TripleSpace hD N o false :=
  linearEquivOfInvolutions (h.edgeMap hD N o) (h.edgeMapBack hD N o) (h.edgeMap_sq hD N o).1
    (h.edgeMap_sq hD N o).2

variable (hpos : ∀ l i, D.IsPositive (g (.inr (braidThree l i))))
include hpos

open BraidCorner in
/-- **What comes up from a triple edge lies in the kernel.** -/
theorem H_tripleUp (o : Fin p → Fin 2) (l : Bool) (v : h.TripleSpace hD N o l) :
    (IsBraidTriangle.cubeSplitting N hD g (braidThree l) (hpos l) (h.triangle l)).H o
      (cubeMap N ℤ (hpos l) (show IsDrop 1 abc ac by decide) (h.tripleUp hD N o l v)) = 0 := by
  set S := IsBraidTriangle.cubeSplitting N hD g (braidThree l) (hpos l) (h.triangle l) with hS
  obtain ⟨hR, hag⟩ := tripleStep_spec l
  let b := (tripleStep l).back
  let dm := dropStep (if l then 1 else 2)
  let dl := dropStep (lastCrossing l)
  have h₂ : chainFits [b, dm] (tripleWeb l) = true :=
    (chainFits_append (P := [b, dm]) (Q := dl :: sectionSteps l) hR).1
  have h₃ : chainFits [b, dm, dl] (tripleWeb l) = true :=
    (chainFits_append (P := [b, dm, dl]) (Q := sectionSteps l) hR).1
  have w : ∀ l : Bool, lastWeb [(tripleStep l).back] (tripleWeb l) =
        stateWeb (cornerState l .abc) ∧
      lastWeb [(tripleStep l).back, dropStep (if l then 1 else 2)] (tripleWeb l) =
        stateWeb (cornerState l .ac) ∧
      lastWeb [(tripleStep l).back, dropStep (if l then 1 else 2), dropStep (lastCrossing l)]
        (tripleWeb l) = stateWeb (cornerState l .a) ∧
      lastWeb ([(tripleStep l).back, dropStep (if l then 1 else 2), dropStep (lastCrossing l)] ++
        sectionSteps l) (tripleWeb l) = stateWeb (cornerState l .ac) ∧
      cornerState l .a ∈ sectionStates l ∧
      riseState l (cornerState l .a) = cornerState l .ac := by
    refine fun l => ⟨(leads_triple ?_).2, (leads_triple ?_).2, (leads_triple ?_).2,
      (leads_triple ?_).2, ?_, ?_⟩ <;> revert l <;> decide +kernel
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ := w l
  have eT := h.modelWeb_corner hD o l .abc w₁ (isWeb_lastWeb
    (chainFits_append (P := [b]) (Q := [dm]) h₂).1)
  have eM := h.modelWeb_corner hD o l .ac w₂ (isWeb_lastWeb h₂)
  have eA := h.modelWeb_corner hD o l .a w₃ (isWeb_lastWeb h₃)
  have eF := h.modelWeb_corner hD o l .ac w₄ (isWeb_lastWeb hR)
  have a₁ : cubeMap N ℤ (hpos l) (show IsDrop 1 abc ac by decide) ∘ₗ h.tripleUp hD N o l =
      h.modelMap hD N (outerState hD g o) b [dm] h₂ rfl eM := by
    rw [h.cubeMap_eq_modelMap hD N o l (hpos l) (j := if l then 1 else 2) (by cases l <;> rfl)
      (show IsDrop 1 abc ac by decide) (chainFits_append (P := [b]) (Q := [dm]) h₂).2 eT eM]
    exact h.modelMap_comp hD _ b [] dm [] h₂ rfl eT eM
  have a₂ : cubeMap N ℤ (hpos l) (show IsDrop 2 ac .a by decide) ∘ₗ
      h.modelMap hD N (outerState hD g o) b [dm] h₂ rfl eM =
      h.modelMap hD N (outerState hD g o) b [dm, dl] h₃ rfl eA := by
    rw [h.cubeMap_eq_modelMap hD N o l (hpos l) (j := lastCrossing l) (by cases l <;> rfl)
      (show IsDrop 2 ac .a by decide) (chainFits_append (P := [b, dm]) (Q := [dl]) h₃).2 eM eA]
    exact h.modelMap_comp hD _ b [dm] dl [] h₃ rfl eM eA
  have u := isStepAt_drop (hD := hD) (o := o) (hpos l) (show IsDrop 2 ac .a by decide)
  have a₃ : S.G o ∘ₗ h.modelMap hD N (outerState hD g o) b [dm, dl] h₃ rfl eA =
      h.modelMap hD N (outerState hD g o) b ([dm, dl] ++ sectionSteps l) hR rfl eF := by
    rw [hS, cubeSplitting_G (hpos l) (h.triangle l) o u (isMiddleCorner_choice hD g _ o).first
        (isMiddleCorner_choice hD g _ o).second,
      h.naturalSection_G_eq_modelMap hD N o l (hpos l 2) w₅
        (by rw [w₆]; cases l <;>
          simp only [Bool.false_eq_true, if_false, if_true, braidThree, choice_lowerThree,
            choice_upperThree] <;> decide)
        (choice_of_forall_ne _ _ (by cases l <;> decide)) u _ _ w₃
        (chainFits_append (P := [b, dm, dl]) (Q := sectionSteps l) hR).2 eA eF]
    exact h.modelMap_comp hD _ b [dm, dl] _ _ hR rfl eA eF
  have a₄ := h.modelMap_eq_of_agree hD (N := N) (outerState hD g o) b [dm] b
    ([dm, dl] ++ sectionSteps l) h₂ hR hag (w₄.trans w₂.symm)
    (exists_back_of_subset (by cases l <;> decide +kernel))
    (exists_back_of_subset (by cases l <;> decide +kernel)) rfl eM eF
  rw [← a₃, ← a₂, ← a₁] at a₄
  have e := LinearMap.congr_fun a₄ v
  simp only [LinearMap.comp_apply] at e
  rw [e]
  generalize S = T
  exact T.H_G o _

open BraidCorner in
/-- **The step down to the triple edge tells the vectors of the kernel apart.** -/
theorem eq_zero_of_tripleDown (o : Fin p → Fin 2) (l : Bool)
    (x : CornerSpace hD g (braidThree l) N ℤ o .abc)
    (hH : (IsBraidTriangle.cubeSplitting N hD g (braidThree l) (hpos l) (h.triangle l)).H o
      (cubeMap N ℤ (hpos l) (show IsDrop 1 abc ac by decide) x) = 0)
    (hdown : h.tripleDown hD N o l x = 0) : x = 0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = cubeMiddle (N := N) hD g (braidThree l) (hpos l) (h.triangle l) o :=
    ⟨_, rfl⟩
  have hd : cubeMap N ℤ (hpos l) (show IsDrop 1 abc ac by decide) = M.d :=
    hM ▸ (cubeMap_cubeMiddle hD g _ (hpos l) (h.triangle l) o).2
  rw [IsBraidTriangle.cubeSplitting_H, ← hM, hd] at hH
  have hπ : M.π (M.d x) = 0 := M.π_d_eq_zero_of_upper hH
  obtain ⟨hT, -, -, hQ⟩ := chainFits_programs.1 l
  let dm := dropStep (if l then 1 else 2)
  have hm := (chainFits_append (P := [dm])
    (Q := [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]) hQ)
  have w : ∀ l : Bool, stateWeb (topState l) = stateWeb (cornerState l .abc) ∧
      lastWeb [dropStep (if l then 1 else 2)] (stateWeb (topState l)) =
        stateWeb (cornerState l .ac) ∧
      lastWeb [dropStep (if l then 1 else 2), digonStep l, (digonStep l).back]
        (stateWeb (topState l)) = stateWeb (cornerState l .ac) ∧
      lastWeb (retractSteps l) (stateWeb (topState l)) = stateWeb (cornerState l .a) := by
    refine fun l => ⟨congrArg stateWeb ?_, (leads_top ?_).2, (leads_top ?_).2,
      (leads_top ?_).2⟩ <;> revert l <;> decide +kernel
  obtain ⟨w₁, w₂, w₃, w₄⟩ := w l
  have eT := h.modelWeb_corner hD o l .abc w₁ (isWeb_of_chainFits hQ)
  have eM := h.modelWeb_corner hD o l .ac w₂ (isWeb_lastWeb hm.1)
  have eA := h.modelWeb_corner hD o l .a w₄ (isWeb_lastWeb hQ)
  have hp : h.modelMap hD N (outerState hD g o) _ _ hQ eT eA = M.π ∘ₗ M.d := by
    rw [← hd, h.cubeMap_eq_modelMap hD N o l (hpos l) (j := if l then 1 else 2)
      (by cases l <;> rfl) (show IsDrop 1 abc ac by decide) hm.1 eT eM]
    rw [show M.π = (h.triangle l).retractMap N (isMiddleCorner_choice hD g _ o) hD
      (fall_drop hD g _ (hpos l) o (show IsDrop 2 ac .a by decide)).1
      (fall_drop hD g _ (hpos l) o (show IsDrop 2 ac .a by decide)).2 from by rw [hM]; rfl,
      h.retractMap_eq_modelMap hD (outerState hD g o) (h.triangle l)
      (h.edgeWalk_triangle l) (i := lastCrossing l) (by cases l <;> rfl)
      (isMiddleCorner_choice hD g _ o) (s := cornerState l .ac) (by cases l <;> decide)
      (h.modelState_localState (fun _ => rfl) hD o (by cases l <;>
          simp only [Bool.false_eq_true, if_false, if_true, braidThree, choice_lowerThree,
            choice_upperThree] <;> decide)
        (choice_of_forall_ne _ _ (by cases l <;> decide))) _ _ w₂ (hpos l 2) hm.2 eM
      (h.modelWeb_corner hD o l .ac w₃ _) eA]
    exact (h.modelMap_comp hD _ dm [] _ _ hQ eT eM eA).symm
  exact h.eq_zero_of_top hD _ l rfl hT (s := dm) rfl hQ eT _ eA hdown
    ((LinearMap.congr_fun hp x).trans hπ)

set_option maxRecDepth 4000 in
/-- **The way down and up at the top of a cube.** -/
noncomputable def topTrip (o : Fin p → Fin 2) (l : Bool) :
    BraidCube.TopTrip
      ((IsBraidTriangle.cubeSplitting N hD g (braidThree l) (hpos l) (h.triangle l)).cube o)
      (h.TripleSpace hD N o l) :=
  CubeSplitting.topTrip _ o (h.tripleDown hD N o l) (h.tripleUp hD N o l)
    (h.H_tripleUp hD N hpos o l) (h.tripleDown_tripleUp_sq hD N o l)
    fun x hH hd => h.eq_zero_of_tripleDown hD N hpos o l x hH hd

end Trip

end IsBraidWord

end DrawnDiagram

end GlFoam
