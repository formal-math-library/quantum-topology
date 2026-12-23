/-
The sections of the middle corners in the local model.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepRotation
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddleMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelChain

/-!
# The middle corners in the model

Up at a crossing, round the digon of a triangle and round it back are steps of the model.  Their
composite is the section of the middle corner of the triangle.

* `GlFoam.BraidModel.riseWalk`, `GlFoam.BraidModel.digonStep`, `GlFoam.BraidModel.Step.back`: the
  steps.
* `GlFoam.DrawnDiagram.IsBraidWord.map_slab_webEquiv`: steps round cycles that turn alike have one
  map.
* `GlFoam.DrawnDiagram.IsBraidWord.webEquiv_chainMap_pinch`: the pinch.
* `GlFoam.DrawnDiagram.IsBraidWord.webEquiv_chainMap_section`: the section.
-/

namespace GlFoam

open BraidModel Triangulation

set_option maxSynthPendingDepth 3

namespace BraidModel

/-- The walk of the membrane up at a crossing. -/
def riseWalk (i : Fin 4) : List (ℕ × Bool) :=
  [(4 * i.val + 2, true), (4 * i.val, true), (4 * i.val + 3, true), (4 * i.val + 1, false)]

/-- The step that goes round a walk backwards. -/
def Step.back (s : Step) : Step :=
  ⟨s.walk.reverse.map fun e => (e.1, !e.2), s.m, !s.left⟩

/-- The collapse of the digon of the first triangle, or of the second. -/
def digonStep (l : Bool) : Step :=
  if l then ⟨[(17, true), (10, false), (18, false), (4, false), (16, false), (3, false)], 1, false⟩
  else ⟨[(7, true), (19, true), (14, true), (20, false), (9, false), (18, false)], 1, true⟩

end BraidModel

namespace DrawnDiagram

variable {D : DrawnDiagram}

/-- Walks that are equal have one flow. -/
theorem walkFlow_congr {w w' : List (D.Piece × Bool)} (e : w = w') :
    D.walkFlow w.get = D.walkFlow w'.get := by
  subst e
  rfl

/-- Walks that are equal turn alike. -/
theorem polygonTurns_congr {w w' : List (D.Piece × Bool)} (e : w = w') [NeZero w.length]
    [NeZero w'.length] (p q : ℝ × ℝ) :
    polygonTurns (fun j => D.stepStart (w.get j)) p q =
      polygonTurns (fun j => D.stepStart (w'.get j)) p q := by
  subst e
  rfl

/-- A closed walk backwards turns as its cycle does backwards. -/
theorem polygonTurns_reverse {w w' : List (D.Piece × Bool)}
    (e : w' = w.reverse.map fun u => (u.1, !u.2)) [NeZero w.length] [NeZero w'.length]
    (hcl : ∀ j, D.stepEnd (w.get j) = D.stepStart (w.get (j + 1))) (p q : ℝ × ℝ) :
    polygonTurns (fun j => D.stepStart (w'.get j)) p q =
      polygonTurns ((fun j => D.stepStart (w.get j)) ∘ Fin.rev) p q := by
  have key : ∀ {n : ℕ} [NeZero n] (hn : w.length = n) (P : Fin n → ℝ × ℝ),
      (∀ j : Fin n, P j = D.stepEnd (w.get (Fin.cast hn.symm j.rev))) →
      polygonTurns P p q = polygonTurns ((fun j => D.stepStart (w.get j)) ∘ Fin.rev) p q := by
    intro n _ hn P hP
    subst hn
    rw [show P = fun j => ((fun j => D.stepStart (w.get j)) ∘ Fin.rev) (j + -1) from
      funext fun j => by
        rw [hP, Function.comp_apply, Fin.cast_eq_self, hcl, ← sub_eq_add_neg, Fin.rev_sub]]
    exact polygonTurns_comp_add _ _ p q
  refine key (by simp [e]) _ fun j => ?_
  subst e
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_reverse, stepStart, stepEnd,
    Fin.val_cast, Fin.val_rev]
  simp only [List.length_map, List.length_reverse, Nat.sub_add_eq, Nat.sub_right_comm]
  exact Bool.cond_not _ _ _

/-- The pieces along a walk backwards. -/
theorem edgeWalk_back (c : Fin 4 → Fin D.numCrossings) (s : Step) :
    D.edgeWalk c s.back.walk = (D.edgeWalk c s.walk).reverse.map fun u => (u.1, !u.2) := by
  simp only [edgeWalk, Step.back, List.flatMap_def, List.reverse_flatten, List.map_flatten,
    List.map_map, List.map_reverse]
  refine congrArg List.flatten (congrArg List.reverse (List.map_congr_left fun e _ => ?_))
  obtain ⟨k, b⟩ := e
  cases b <;> simp [edgeSteps, Function.comp_def]

namespace IsBraidWord

variable {c : Fin 4 → Fin D.numCrossings} (h : D.IsBraidWord c) (hD : D.IsUncoloured)
  (r : D.State) {N : ℕ}

include h in
/-- The digons of the two triangles are walks of the model. -/
theorem edgeWalk_digonStep :
    D.edgeWalk c (digonStep true).walk = D.localWalk ![c 0, c 1, c 2] (digonWalk true) ∧
      D.edgeWalk c (digonStep false).walk =
        D.localWalk ![c 1, c 2, c 3] (digonWalk false) := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := h.arcs
  constructor <;>
    simp [digonStep, edgeWalk, edgeSteps, edgePath, slotTable, edgeArc, arcPath, digonWalk,
      digonHead, digonUp, digonDown, localWalk, localBlock, localRun, LocalStep.exitSide,
      exitPiece, entryPiece, a₀, a₁, a₂, a₃, a₄]

include h hD

/-- **Steps round cycles that turn alike have one map.** -/
theorem map_slab_webEquiv {s : Step} {g : List ℕ} (hg : isWeb g = true) (hs : s.fits g = true)
    (hg' : isWeb (s.web g) = true) [NeZero (D.edgeWalk c s.walk).length]
    (hup : ∃ e ∈ s.walk, e.2 = true) (hdown : ∃ e ∈ s.walk, e.2 = false) {n : ℕ} [NeZero n]
    {Q : Fin n → ℝ × ℝ} {left : Bool} {Γ Γ' : PlaneWeb} {m : ℕ} (hm : s.m = m)
    (k : IsCycleStep Γ Γ' m Q left)
    (e : h.modelWeb hD r hg = Γ) (e' : h.modelWeb hD r hg' = Γ')
    (hturn : ∀ p q, polygonTurns (fun j => D.stepStart ((D.edgeWalk c s.walk).get j)) p q =
      polygonTurns Q p q)
    (i : IsDualWeb N Γ) (i' : IsDualWeb N Γ') (x : StateSpace N ℤ (h.modelWeb hD r hg)) :
    (k.slab 1).map i i' (webEquiv (N := N) e x) =
      webEquiv (N := N) e' (h.stepMap hD r N hg hs hg' x) := by
  have ex : HasExits (h.modelWeb hD r hg) (h.modelWeb hD r hg')
      fun j => D.stepStart ((D.edgeWalk c s.walk).get j) := h.hasExits_edgeWalk hs hup hdown _ _
  subst e e' hm
  refine LinearMap.congr_fun (SlabFoam.map_congr i i' fun γ γ' _ _ => ?_) x
  rw [k.colourMatrix_eq_of_turns (h.isCycleStep hD r hg hs hg') hturn 1 ex]

/-- **The membrane up at a crossing is a step of the model.** -/
theorem riseMap_webEquiv {i : Fin 4} {b : Bool} {z z' : D.State}
    (hne : ∀ x, x ≠ c i → z' x = z x) (hc : (z' (c i) : ℕ) = z (c i) + 1) {g : List ℕ}
    (hg : isWeb g = true) (hfit : (⟨riseWalk i, 1, b⟩ : Step).fits g = true)
    (hg' : isWeb ((⟨riseWalk i, 1, b⟩ : Step).web g) = true)
    [NeZero (D.edgeWalk c (⟨riseWalk i, 1, b⟩ : Step).walk).length]
    (e : h.modelWeb hD r hg = D.resolution z) (e' : h.modelWeb hD r hg' = D.resolution z')
    (x : StateSpace N ℤ (h.modelWeb hD r hg)) :
    riseMap N hne hc (webEquiv (N := N) e x) =
      webEquiv (N := N) e' (h.stepMap hD r N hg hfit hg' x) := by
  have ex : HasExits (h.modelWeb hD r hg) (h.modelWeb hD r hg')
      fun j => D.stepStart ((D.edgeWalk c (⟨riseWalk i, 1, b⟩ : Step).walk).get j) :=
    h.hasExits_edgeWalk hfit ⟨(4 * i.val + 2, true), by simp [riseWalk], rfl⟩
      ⟨(4 * i.val + 1, false), by simp [riseWalk], rfl⟩ _ _
  obtain ⟨k, i₁, i₂, ek⟩ := exists_map_webEquiv e e' (h.isCycleStep hD r hg hfit hg')
    (h.isDualWeb_modelWeb hD r hg N) (h.isDualWeb_modelWeb hD r hg' N)
  refine Eq.trans ?_ (ek x)
  rw [riseMap, ← SlabFoam.map_toSlab i₁ i₂]
  refine LinearMap.congr_fun (SlabFoam.map_congr i₁ i₂ fun γ γ' _ _ => ?_) _
  rw [k.colourMatrix_membrane (D.isSquareStep_resolution hne hc) (fun p q => ?_) (e ▸ e' ▸ ex)]
  fin_cases i <;>
    exact congrArg (fun P : Fin 4 → ℝ × ℝ => polygonTurns P p q)
      (funext fun j => by fin_cases j <;> rfl)

/-- **The pinch of a middle corner is a chain of the model.** -/
theorem webEquiv_chainMap_pinch {l : Bool} {t : Fin 3 → Fin D.numCrossings}
    (ht : D.IsBraidTriangle l t)
    (hw : D.edgeWalk c (digonStep l).walk = D.localWalk t (digonWalk l)) {g : List ℕ} {s : ℕ}
    (hs : s < 16) (eg : g = stateWeb s) {z : D.State}
    (hP : chainFits [digonStep l, (digonStep l).back] g = true) (hz : D.modelState c r s = z)
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = D.resolution z)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = D.resolution z) (hr : IsMiddleCorner t z)
    (x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP))) :
    webEquiv (N := N) e' (h.chainMap hD r N _ _ hP x) =
      ht.pinchMap N hr hD (webEquiv (N := N) e x) := by
  have hP₁ := chainFits_tail hP
  have := h.neZero_edgeWalk (fits_of_chainFits hP)
  have := h.neZero_edgeWalk (fits_of_chainFits hP₁)
  have hdigon : h.modelWeb hD r (isWeb_of_chainFits hP₁) =
      D.pieceWeb (ht.isThinning_digon hr hD) := by
    refine pieceWeb_congr _ _ (funext fun y => ?_)
    have hy := h.modelThickness_web r (isWeb_of_chainFits hP) (fits_of_chainFits hP) y
    rw [digonThickness, shiftThickness, ← hz, h.pieceThickness_modelState hD r s hs, ← eg,
      ← walkFlow_congr hw]
    have h1 : ((digonStep l).m : ℤ) = 1 := by cases l <;> rfl
    rw [h1] at hy
    omega
  have hm : (digonStep l).m = 1 := by cases l <;> rfl
  have hd := ht.isCycleStep_digon hr hD
  have co := h.map_slab_webEquiv hD r (N := N) (isWeb_of_chainFits hP) (fits_of_chainFits hP)
    (isWeb_of_chainFits hP₁) (by cases l <;> decide) (by cases l <;> decide) hm hd e hdigon
    (polygonTurns_congr hw) (D.isDualWeb_resolution N z) (isDualWeb_pieceWeb _ N)
  have op := h.map_slab_webEquiv hD r (N := N) (isWeb_of_chainFits hP₁) (fits_of_chainFits hP₁)
    (isWeb_lastWeb hP₁) (by cases l <;> decide) (by cases l <;> decide)
    (show (digonStep l).back.m = 1 from hm) hd.symm hdigon e'
    (fun p q => polygonTurns_reverse (w := D.localWalk t (digonWalk l))
      ((edgeWalk_back c _).trans (congrArg (fun L => L.reverse.map fun u => (u.1, !u.2)) hw))
      (fun j => (ht.digon_side hr hD j).2.2.2) p q)
    (isDualWeb_pieceWeb _ N) (D.isDualWeb_resolution N z)
  rw [IsBraidTriangle.pinchMap, IsBraidTriangle.pinchSlab,
    SlabFoam.map_stack _ (isDualWeb_pieceWeb _ N), LinearMap.comp_apply, chainMap_cons_apply,
    chainMap_singleton]
  symm
  refine (congrArg _ ?_).trans (op _)
  exact co _

/-- **The section of a middle corner is a chain of the model.** -/
theorem webEquiv_chainMap_section {l : Bool} {t : Fin 3 → Fin D.numCrossings}
    (ht : D.IsBraidTriangle l t) {i : Fin 4}
    (hw : D.edgeWalk c (digonStep l).walk = D.localWalk t (digonWalk l)) (hi : t 2 = c i)
    {g : List ℕ} {s' : ℕ} (hs' : s' < 16) {z z' : D.State}
    (hP : chainFits [⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back] g = true)
    (hz' : D.modelState c r s' = z')
    (hg₁ : (⟨riseWalk i, 1, false⟩ : Step).web g = stateWeb s')
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = D.resolution z)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = D.resolution z')
    (hr : IsMiddleCorner t z') (hne : ∀ x, x ≠ t 2 → z' x = z x)
    (hc : (z' (t 2) : ℕ) = z (t 2) + 1)
    (x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP))) :
    webEquiv (N := N) e' (h.chainMap hD r N _ _ hP x) =
      ht.sectionMap N hr hD hne hc (webEquiv (N := N) e x) := by
  have := h.neZero_edgeWalk (fits_of_chainFits hP)
  have hweb : h.modelWeb hD r (isWeb_of_chainFits (chainFits_tail hP)) = D.resolution z' := by
    subst hz'
    exact h.modelWeb_stateWeb hD r hs' hg₁ _
  have key : ∀ {d : Fin D.numCrossings} (_ : d = c i) (hne : ∀ x, x ≠ d → z' x = z x)
      (hc : (z' d : ℕ) = z d + 1), riseMap N hne hc (webEquiv (N := N) e x) =
        webEquiv (N := N) hweb (h.stepMap hD r N (isWeb_of_chainFits hP) (fits_of_chainFits hP)
          (isWeb_of_chainFits (chainFits_tail hP)) x) := by
    rintro d rfl hne hc
    exact h.riseMap_webEquiv hD r hne hc _ _ _ _ _ x
  rw [IsBraidTriangle.sectionMap, LinearMap.comp_apply, key hi hne hc, chainMap_cons_apply]
  exact h.webEquiv_chainMap_pinch hD r ht hw hs' hg₁ (chainFits_tail hP) hz' hweb e' hr _

end IsBraidWord

end DrawnDiagram

end GlFoam
