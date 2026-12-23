/-
Natural maps of the local model between the corners of the cubes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelCorners

/-!
# Natural maps of the model at the corners

Over the outer choices a family of maps between two webs of the model is natural of some degree
when it shifts the parts by it and commutes with the steps at the outer crossings.  Chains whose
steps go both ways give such families, and between corners of the two cubes whose shifts differ by
the degree they give natural maps of the cubes.  The tops of the two cubes have one shift.

* `GlFoam.DrawnDiagram.IsBraidWord.IsNaturalModel`: the families, with
  `GlFoam.DrawnDiagram.IsBraidWord.isNaturalModel_modelMap`.
* `GlFoam.DrawnDiagram.IsBraidWord.isNaturalPart_of_isNaturalModel`: the maps of the cubes.
* `GlFoam.DrawnDiagram.stateShift_abc`: the shift at the tops.
-/

namespace GlFoam

open BraidModel

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {p : ℕ} {D : DrawnDiagram}

namespace IsBraidWord

variable {c : Fin 4 → Fin D.numCrossings} (h : D.IsBraidWord c) (hD : ∀ x, D.colour x = 1)
  (g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings) (hc : ∀ i : Fin 4, c i = g (.inr i.castSucc))
  (N : ℕ) {g₁ g₂ g₃ : List ℕ} (hg₁ : isWeb g₁ = true) (hg₂ : isWeb g₂ = true)
  (hg₃ : isWeb g₃ = true)

include hc in
/-- An outer crossing is none of the four. -/
theorem ne_outer (b : Fin p) (i : Fin 4) : c i ≠ g (.inl b) := fun e =>
  Sum.inr_ne_inl (g.injective ((hc i).symm.trans e))

/-- A natural family of maps of degree `δ` between two webs of the model over the outer choices. -/
structure IsNaturalModel (δ : ℤ)
    (F : ∀ o : Fin p → Fin 2,
      StateSpace N ℤ (h.modelWeb hD (localState hD g o fun _ => 0) hg₁) →ₗ[SymPoly N ℤ]
        StateSpace N ℤ (h.modelWeb hD (localState hD g o fun _ => 0) hg₂)) : Prop where
  /-- It shifts the parts by the degree. -/
  mem_part : ∀ o j x,
    x ∈ StateSpace.part N ℤ (h.modelWeb hD (localState hD g o fun _ => 0) hg₁) j →
      F o x ∈ StateSpace.part N ℤ (h.modelWeb hD (localState hD g o fun _ => 0) hg₂) (j + δ)
  /-- It commutes with the steps at the outer crossings. -/
  comm : ∀ (b : Fin p) (o o' : Fin p → Fin 2)
    (u : D.IsStepAt (g (.inl b)) (localState hD g o fun _ => 0)
      (localState hD g o' fun _ => 0)) x,
    h.outerMap hD (localState hD g o fun _ => 0) N (ne_outer g hc b) u hg₂ (F o x) =
      F o' (h.outerMap hD (localState hD g o fun _ => 0) N (ne_outer g hc b) u hg₁ x)

variable {h hD g hc N hg₁ hg₂ hg₃}

/-- **Chains whose steps go both ways are natural.** -/
theorem isNaturalModel_modelMap (s : Step) (P : List Step) {w : List ℕ}
    (hP : chainFits (s :: P) w = true) (hw : ∀ t ∈ s :: P, t.GoesBothWays) {δ : ℤ}
    (hδ : BraidModel.HasDegree N (s :: P) w δ) (e₁ : w = g₁) (e₂ : lastWeb (s :: P) w = g₂) :
    h.IsNaturalModel hD g hc N hg₁ hg₂ δ fun o =>
      h.modelMap hD N (localState hD g o fun _ => 0) s P hP (h.modelWeb_congr hD _ e₁ _ hg₁)
        (h.modelWeb_congr hD _ e₂ _ hg₂) where
  mem_part o j x hx := by
    subst e₁ e₂
    exact h.chainMap_mem_part hD _ s P hP hδ hx
  comm b o o' u x := h.outerMap_modelMap hD (ne_outer g hc b) u s P hP hw hg₁ hg₂ e₁ e₂ x

variable (h hD g hc N) in
/-- **Natural families give natural maps between the corners of the cubes** whose shifts differ
by the degree. -/
theorem isNaturalPart_of_isNaturalModel {ι ι' : Fin 3 ↪ Fin 5} {x y : BraidCorner} {δ : ℤ}
    {F : ∀ o : Fin p → Fin 2,
      StateSpace N ℤ (h.modelWeb hD (localState hD g o fun _ => 0) hg₁) →ₗ[SymPoly N ℤ]
        StateSpace N ℤ (h.modelWeb hD (localState hD g o fun _ => 0) hg₂)}
    (hF : h.IsNaturalModel hD g hc N hg₁ hg₂ δ F)
    (e : ∀ o, h.modelWeb hD (localState hD g o fun _ => 0) hg₁ =
      D.resolution (localState hD g o (x.choice ι)))
    (e' : ∀ o, h.modelWeb hD (localState hD g o fun _ => 0) hg₂ =
      D.resolution (localState hD g o (y.choice ι')))
    (hshift : ∀ o, D.stateShift N (localState hD g o (y.choice ι')) =
      D.stateShift N (localState hD g o (x.choice ι)) - δ) :
    BraidCorner.IsNaturalPart (cubeFamily hD g ι N ℤ) (cubeFamily hD g ι' N ℤ)
      (cubeStep hD g ι N ℤ) (cubeStep hD g ι' N ℤ)
      fun o => (webEquiv (N := N) (e' o)).toLinearMap ∘ₗ F o ∘ₗ
        (webEquiv (N := N) (e o)).symm.toLinearMap := by
  refine isNaturalPart_of_steps hD g ι N ℤ _ (fun o j a ha => ?_) fun b o o' u u' a => ?_
  · obtain ⟨v, rfl⟩ := (webEquiv (N := N) (e o)).surjective a
    show webEquiv (N := N) (e' o) (F o ((webEquiv (N := N) (e o)).symm (webEquiv (N := N) (e o) v)))
      ∈ StateSpace.part N ℤ _ (j - D.stateShift N (localState hD g o (y.choice ι')))
    rw [LinearEquiv.symm_apply_apply, webEquiv_mem_part_iff, hshift o,
      show j - (D.stateShift N (localState hD g o (x.choice ι)) - δ) =
        j - D.stateShift N (localState hD g o (x.choice ι)) + δ by ring]
    exact hF.mem_part o _ v ((webEquiv_mem_part_iff (e o)).1 ha)
  · obtain ⟨v, rfl⟩ := (webEquiv (N := N) (e o)).surjective a
    have w := PairTurns.step_outer u (fun _ => (0 : Fin 2))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_apply,
      ← h.webEquiv_outerMap hD _ (ne_outer g hc b) w hg₁ (e o) (e o') u,
      LinearEquiv.symm_apply_apply, ← hF.comm b o o' w,
      h.webEquiv_outerMap hD _ (ne_outer g hc b) w hg₂ (e' o) (e' o') u']

end IsBraidWord

variable {hD : ∀ x, D.colour x = 1} {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings}

open BraidCorner in
/-- **The tops of the two cubes have one shift**: they are a step at the last and at the first of
four positive crossings above one state. -/
theorem stateShift_abc (N : ℕ) (hlo : ∀ i, D.IsPositive (g (.inr (lowerThree i))))
    (hup : ∀ i, D.IsPositive (g (.inr (upperThree i)))) (o : Fin p → Fin 2) :
    D.stateShift N (localState hD g o (BraidCorner.abc.choice lowerThree)) =
      D.stateShift N (localState hD g o (BraidCorner.abc.choice upperThree)) := by
  have h₁ := D.stateShift_step N (isStepAt_drop (hD := hD) (o := o) hlo
    (show IsDrop 0 BraidCorner.abc BraidCorner.bc by decide))
  have h₂ := D.stateShift_step N (isStepAt_drop (hD := hD) (o := o) hup
    (show IsDrop 2 BraidCorner.abc BraidCorner.ab by decide))
  simp only [localState] at h₁ h₂ ⊢
  rw [PairTurns.choice_eq.1, h₂] at h₁
  omega

end DrawnDiagram

end GlFoam
