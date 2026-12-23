/-
The kernels at the tops of the third move in the local model.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelCorners
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelPrograms

/-!
# The kernels at the tops

A class at a top is zero when it goes to zero down to the triple edge and down through the pinch.
The latter holds for the kernel of the part of a middle corner under the top.

* `GlFoam.MiddleSplit.π_d_eq_zero_of_upper`: the kernel under the top.
* `GlFoam.DrawnDiagram.IsBraidWord.eq_zero_of_modelMap`: chains that tell classes apart.
* `GlFoam.DrawnDiagram.IsBraidWord.eq_zero_of_top`: **the tops.**
-/

namespace GlFoam

open BraidModel

set_option maxSynthPendingDepth 3

/-- What the part under the top kills goes down to zero by the second map. -/
theorem MiddleSplit.π_d_eq_zero_of_upper {R A M T : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T]
    (S : MiddleSplit R A M T) {x : T} (hx : S.upper (S.d x) = 0) : S.π (S.d x) = 0 := by
  simpa [hx] using ((congrArg (fun y => S.π (S.d y)) hx).symm.trans (S.sq (S.π (S.d x)))).symm

namespace DrawnDiagram

namespace IsBraidWord

variable {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings} (h : D.IsBraidWord c)
  (hD : D.IsUncoloured) {N : ℕ} (r : D.State) {Γ Γ₁ Γ₂ : PlaneWeb}

/-- **Maps of chains that tell classes apart.** -/
theorem eq_zero_of_modelMap {s s' : Step} {P Q : List Step} {g : List ℕ}
    (hP : chainFits (s :: P) g = true) (hQ : chainFits (s' :: Q) g = true)
    (hb : ∀ t ∈ s :: P, ∃ x ∈ t.walk, x.2 = false)
    (hb' : ∀ t ∈ s' :: Q, ∃ x ∈ t.walk, x.2 = false)
    (hj : isJointlyInjective g (s :: P) (s' :: Q) = true)
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e₁ : h.modelWeb hD r (isWeb_lastWeb hP) = Γ₁) (e₂ : h.modelWeb hD r (isWeb_lastWeb hQ) = Γ₂)
    {x : StateSpace N ℤ Γ} (h₁ : h.modelMap hD N r s P hP e e₁ x = 0)
    (h₂ : h.modelMap hD N r s' Q hQ e e₂ x = 0) : x = 0 := by
  subst e e₁ e₂
  exact h.eq_zero_of_chainMap hD r hP hQ hb hb' hj h₁ h₂

/-- **The tops**: down to the triple edge and down through the pinch tell classes apart. -/
theorem eq_zero_of_top (l : Bool) {g : List ℕ} (eg : g = stateWeb (topState l))
    (hP : chainFits [tripleStep l] g = true) {s : Step} {Q : List Step}
    (hs : s :: Q = retractSteps l) (hQ : chainFits (s :: Q) g = true)
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e₁ : h.modelWeb hD r (isWeb_lastWeb hP) = Γ₁) (e₂ : h.modelWeb hD r (isWeb_lastWeb hQ) = Γ₂)
    {x : StateSpace N ℤ Γ} (h₁ : h.modelMap hD N r (tripleStep l) [] hP e e₁ x = 0)
    (h₂ : h.modelMap hD N r s Q hQ e e₂ x = 0) : x = 0 := by
  subst eg
  refine h.eq_zero_of_modelMap hD r hP hQ
    (fun t ht => (goesBothWays_programs.1 l t (List.mem_append_left _ ?_)).2)
    (fun t ht => (goesBothWays_programs.1 l t (List.mem_append_right _ (hs ▸ ht))).2)
    (hs ▸ isJointlyInjective_top l) e e₁ e₂ h₁ h₂
  rw [List.mem_singleton.1 ht]
  exact List.mem_cons_self

end IsBraidWord

end DrawnDiagram

end GlFoam
